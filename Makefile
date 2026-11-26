CXX      := g++
CXXFLAGS := -O3 -march=native -fopenmp -std=c++20 -Wall -Wextra

.PHONY: all build test benchmark figures pdf lean clean

all: build test figures pdf lean

build: run_benchmarks test_suite

run_benchmarks: src/run_benchmarks.cpp src/strategies.hpp src/snake_core.hpp
	$(CXX) $(CXXFLAGS) src/run_benchmarks.cpp -o run_benchmarks

test_suite: src/test_suite.cpp src/strategies.hpp src/snake_core.hpp
	$(CXX) $(CXXFLAGS) src/test_suite.cpp -o test_suite

test: test_suite
	./test_suite

benchmark: run_benchmarks
	mkdir -p results
	./run_benchmarks results/benchmarks_run.csv all

figures:
	python3 scripts/generate_figures.py results/benchmarks.csv paper/figures

pdf: figures
	cd paper && latexmk -pdf -interaction=nonstopmode main.tex

lean:
	export PATH="$$HOME/.elan/bin:$$PATH" && cd lean && lake build

clean:
	rm -f run_benchmarks test_suite
	cd paper && latexmk -c || true
