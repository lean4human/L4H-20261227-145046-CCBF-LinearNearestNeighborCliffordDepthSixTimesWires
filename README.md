# Clifford synthesis on a line at six times the wire count

## Original statement

Every $n$-qubit Clifford operator on a line has a fixed-output implementation with CNOT depth at most $6n$.

## Source or original work

The authors analyze exact synthesis of Clifford operators and preparation of stabilizer states on a line in their December 2026 preprint.

## Definitions and assumptions

Use $n\ge1$ qubits on a line, with adjacent CNOT gates in either direction. Each CNOT layer may contain only gates with disjoint supports. Count the number of CNOT layers and allow single-qubit Clifford gates at zero CNOT depth. The circuit uses exactly those wires and preserves the assigned output labels.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Section 5. Conclusions on depth on a line

https://arxiv.org/pdf/2612.39560v1

Paper 6b310dbc952872d42b6604c2 / 5 / line-depth

SHA-256: 61b9a29ed80e8409827569b27eb6ad33b484d5f03d4d7de2ae2d7e8e9965100c

Section 5, paragraph 1, fixed-output Clifford bound, page 33

Although our CNOT construction has depth 6n, compared with the best known depth-5n construction, it absorbs the CZ layers without additional depth, giving a better bound for the complete Clifford circuit.
