CXXFLAGS ?= -O2 -std=c++20 -Wall -Wextra -Wpedantic -Wconversion

kex: kex.cpp
	$(CXX) $(CXXFLAGS) -o $@ $< -lcrypto

clean:
	rm -f kex
