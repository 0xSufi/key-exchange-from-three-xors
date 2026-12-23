#!/bin/bash
# Builds the three prototypes and runs every client against every server, then the eavesdropper.
# Needs a C and a C++ compiler, OpenSSL 3 with headers, and Node 24 or later.
set -u
cd "$(dirname "$0")"
make -s -C c && make -s -C cpp || exit 1

declare -A run=([c]="c/kex" [cpp]="cpp/kex" [ts]="node ts/kex.ts")
port=${PORT:-47200}
log=$(mktemp -d)
trap 'rm -rf "$log"; kill $(jobs -p) 2>/dev/null' EXIT
failed=0

# Starts "$@" in the background and waits until it says that it listens.
start() {
  "$@" >"$log/out" 2>"$log/err" &
  for _ in $(seq 100); do
    grep -q listening "$log/err" && return 0
    sleep 0.05
  done
  echo "FAIL  $* did not start"
  return 1
}

report() {
  if [ "$1" = "$2" ]; then echo "ok    $3"; else echo "FAIL  $3: got '$1'"; failed=1; fi
}

for lang in c cpp ts; do
  report "$(${run[$lang]} selftest | cut -d, -f1)" "selftest: 128 of 128 key bits agree" "selftest $lang"
done

for server in c cpp ts; do
  for client in c cpp ts; do
    port=$((port + 1))
    message="from $client to $server"
    start ${run[$server]} server $port --once || { failed=1; continue; }
    reply=$(${run[$client]} client 127.0.0.1 $port "$message" 2>/dev/null)
    wait $!
    report "$reply / $(cat "$log/out")" "received ${#message} bytes / message: $message" "client $client, server $server"
  done
done

# A server must refuse a public key with a position out of range.
port=$((port + 1))
start c/kex server $port --once || failed=1
(printf 3XK1; head -c 4460 /dev/zero | tr '\0' '\377') | (exec 3<>/dev/tcp/127.0.0.1/$port; cat >&3; cat <&3 >/dev/null)
wait $!
report "$? $(cat "$log/err" | tail -1)" "1 error: not a 3XK1 public key" "server refuses a malformed public key"

# The eavesdropper relays one session and then reads it.
port=$((port + 2))
start c/kex server $((port - 1)) --once || failed=1
server=$!
node ts/eve.ts $port $((port - 1)) --once >"$log/eve" 2>"$log/eve-err" &
eve=$!
for _ in $(seq 100); do grep -q listening "$log/eve-err" && break; sleep 0.05; done
reply=$(cpp/kex client 127.0.0.1 $port "the code is 4471" 2>/dev/null)
wait $server $eve
report "$reply" "received 16 bytes" "session through the eavesdropper"
report "$(grep -c -e 'client said: the code is 4471' -e 'server said: received 16 bytes' "$log/eve")" "2" \
  "eavesdropper reads both records"
sed 's/^/      /' "$log/eve"

[ $failed = 0 ] && echo "all passed" || echo "some failed"
exit $failed
