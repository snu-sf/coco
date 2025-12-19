all: build

build: Makefile.coq
	+$(MAKE) -f Makefile.coq all

%.vo: %.v
	$(MAKE) -f Makefile.coq $@

clean: Makefile.coq
	+$(MAKE) -f Makefile.coq clean
	rm -f Makefile.coq Makefile.coq.conf src/*/.*.cache src/*/*/.*.cache
	find . -type f -name '*.aux' -delete
	find . -type f -name '*.glob' -delete
	find . -type f -name '*.vo' -delete
	find . -type f -name '*.vok' -delete
	find . -type f -name '*.vos' -delete

Makefile.coq: _CoqProject
	$(COQBIN)coq_makefile -f _CoqProject -o Makefile.coq src/*/*.v src/*/*/*.v

%: Makefile.coq
	+$(MAKE) -f Makefile.coq $@

.PHONY: all clean _CoqProject Makefile
