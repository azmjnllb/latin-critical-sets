# Lean verification guide

Start with [Main.lean](Main.lean) and the four fields of Square in [Standard.lean](Standard.lean). The three coordinates are row, column and symbol, numbered from zero. The square axioms require bounds and exactly one third coordinate given any two. The proof neither assumes a solver verdict nor imports a Python search result as an axiom.

| Modules | Role |
|---|---|
| Cover | Proves that the candidate enumeration covers every feasible triangle and that the branching checker is sound. Running out of fuel returns failure. |
| Parts, Unique | Check the possible central boundaries and exclude changes within outside blocks. |
| Lift, Global | Peel off the highest-index block by induction to prove uniqueness for the full set of holes. |
| Product, BaseGrid | Expand an order-288 square by order-32 templates. Prove Latin validity and count the 84,051,968 entries meeting three distinct batches. |
| Inside, Sparse | Check placement of the holes and absence of duplicate triples. |
| Moves, Change | Verify the local changes and lift them to the full construction. |
| Critical, Result | Preserve the essential entries during finite minimization. |
| Standard, Main | Connect triangle decompositions to ternary relations and state the theorem with ordinary Latin-square axioms. |

Run python Formal/recheck.py from Latin-Phase-III. The script needs a writable directory, Python 3 and Lean 4.36.0. It uses a clean temporary build directory. No project object files are required. The reference [dependency report](../logs/lean.log) includes 24 native_decide dependencies. These computations trust Lean's compiler and runtime.
