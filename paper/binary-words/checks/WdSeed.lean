import WdSieve
import Lean

/-! Produce just the candidate numeral. Every claim about this numeral is
later proved from scratch in the kernel. No certificate trusts this generator. -/
namespace BinaryDictionary

def candidate (k h t : ℕ) : ℕ :=
  let good := every k h (2^h)
  good ^^^ (good &&& (1 ||| forbidden k 0 t))

open Lean Elab Term

elab "wordMask " k:num " width " h:num " steps " t:num : term => do
  return Lean.mkRawNatLit (candidate k.getNat h.getNat t.getNat)

end BinaryDictionary
