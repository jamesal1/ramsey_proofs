CXX ?= c++
.PHONY: all hints
all: hints
	lake build

hints: host_hints.cpp
	mkdir -p .lake
	$(CXX) -std=c++17 -O3 host_hints.cpp -o .lake/host_hints
	.lake/host_hints
