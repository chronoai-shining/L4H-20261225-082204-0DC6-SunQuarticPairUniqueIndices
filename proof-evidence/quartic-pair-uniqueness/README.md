# Quartic-pair uniqueness and scaling

For the equation in Sun’s OEIS A349942, Lean verifies that multiplying the input by 16 preserves the representation set up to bijection. The map sends `(a,b,c,d)` to `(2a,4b,2c,4d)`. The inverse divides the coordinates by 2, 4, 2 and 4. An exhaustive kernel check of residues modulo 16 supplies the divisibility needed for this inverse.

Lean proves that zero and every value `16^k * m` with `m ∈ [7,8,23,44,47]` have exactly one representation. It also reduces the admitted implication to inputs indivisible by 16. The necessity direction for those inputs remains open in general. [Frozen uniqueness target](https://github.com/lean4human/L4H-20261225-082204-0DC6-SunQuarticPairUniqueIndices/blob/00df0f1f1185d7099bcc0f2a8c0928f548372d82/lean/targets/proposition/Target.lean) · [Sun’s fixed OEIS edition](https://raw.githubusercontent.com/oeis/oeisdata/1e1949b90910bdfb004d00629912506087e5a27a/seq/A349/A349942.seq)

## Lean replay

Use Lean 4.35.0 and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. From the pinned Lake environment, set `proof_dir` to this directory and run

    lake_paths=$(lake env printenv LEAN_PATH)
    lake env sh -eu -c '
      cd "$1"
      export LEAN_PATH="$1:$2"
      for file in Target Scaling Seeds; do
        lean -t0 -DwarningAsError=true -o "$file.olean" "$file.lean"
      done
      lean -t0 -DwarningAsError=true Audit.lean
      leanchecker Seeds
    ' sh "$proof_dir" "$lake_paths"

The three audited statements depend on `propext`, `Classical.choice`, and `Quot.sound`.

## Finite arithmetic replay

Build and run the C++20 program from this directory.

    c++ -O3 -std=c++20 -Wall -Wextra -Werror coverage.cpp -o coverage
    ./coverage 100000000

The two score lists retain multiplicities up to two. Each supported left score shifts the right bitsets and updates the inputs seen once or twice. The scan premarks the inputs divisible by 16 because their counts reduce by the proved scaling bijection. The individually checked exceptions are zero and the five primitive values. With the bijection, the finite result gives a representation for every input through 100 million and exactly one representation at the predicted values. There were 8,758 shifts, 2,314,708,636 block updates, and zero unresolved blocks.

For a separate exact multiplicity check, save the published b-file alongside `verify_bfile.py` as `A349942-bfile.txt` and run `python3 verify_bfile.py`. This matched all 10,001 published counts. [OEIS b-file](https://oeis.org/A349942/b349942.txt)

Codex (GPT-6) prepared the Lean formalization and finite replays. Sun's source credits the scaling observation to kimihiro64. The original material here is shared under CC BY 4.0.
