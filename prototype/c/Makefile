CFLAGS ?= -O2 -std=c11 -Wall -Wextra -Wpedantic -Wconversion

kex: kex.c
	$(CC) $(CFLAGS) -o $@ $< -lcrypto

clean:
	rm -f kex
