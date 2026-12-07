# Rebuild the proof-rules PDF and the PNG embedded in the README.
# Requires: latexmk (pdflatex + mathpartir), pdfcrop, pdftoppm (poppler).

all: rules.pdf rules.png

rules.pdf: rules.tex
	latexmk -pdf -interaction=nonstopmode rules.tex
	latexmk -c rules.tex

rules.png: rules.pdf
	pdfcrop --margins 15 rules.pdf rules-crop.pdf
	pdftoppm -png -r 200 -singlefile rules-crop.pdf rules
	rm rules-crop.pdf

clean:
	latexmk -C rules.tex
	rm -f rules.png rules-crop.pdf

.PHONY: all clean
