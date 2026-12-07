# slotted-lean

A slotted e-graphs implementation in Lean, with a machine-checked proof that it decides equality modulo renaming and binders.
You can find the main theorem, [here](SlottedLean/Theorem.lean).
The underlying proof rules are written out in [`doc/rules.pdf`](doc/rules.pdf):

[![Proof rules](doc/rules.png)](doc/rules.pdf)

The soundness theorem returns a Proof object that lives in `Type`. It can therefore be used as an explanation like in egg/egglog.
We think this is a cool approach of doing proof production, as we are doing proof production *after the fact* without needing to adapt our datastructure to keep track of all of the intermediate proofs.


While the slotted e-graph definition, its operations and the main theorem were mostly written by a human, the proofs are entirely written by claude.
