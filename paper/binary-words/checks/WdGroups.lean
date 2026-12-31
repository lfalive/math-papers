import WdCover
import WdSeed

/-! Fixed-size certificates keep kernel reduction of large masks local.
The elaborator only suggests a numeral. groupPiece checks the definition. -/
namespace BinaryDictionary

theorem listed_parts {k h m : ℕ} (base : m &&& ones (2^k) == m)
    (low : m &&& 1 == 0)
    (each : ∀ w < 2^h, (m &&& occurs k h w (k-h) == m) = true) :
    listed k h m = true := by
  have step : ∀ n ≤ 2^h, m &&& every k h n = m := by
    intro n
    induction n with
    | zero => exact fun _ => beq_iff_eq.mp base
    | succ n ih =>
      intro hn
      rw [every,←Nat.and_assoc, ih (by omega),beq_iff_eq.mp (each n hn)]
  simp only [listed, Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨step _ le_rfl,beq_iff_eq.mp base⟩,beq_iff_eq.mp low⟩

def Group (k m x : ℕ) : Prop := ∃ is, sumMask k m is = x

theorem groupPiece {k m x : ℕ} (is : List ℕ)
    (h : (sumMask k m is == x) = true) : Group k m x :=
  ⟨is, beq_iff_eq.mp h⟩

theorem groupJoin {k m x y : ℕ} (hx : Group k m x) (hy : Group k m y) :
    Group k m (x ||| y) := by
  obtain ⟨is,rfl⟩ := hx
  obtain ⟨js,rfl⟩ := hy
  refine ⟨is ++ js,?_⟩
  induction is with
  | nil => simp [sumMask]
  | cons i is ih => rw [List.cons_append,sumMask,sumMask,ih,Nat.or_assoc]

theorem groupDone {k m x : ℕ} (hx : Group k m x)
    (h : ((x >>> (2^k/2-1)) &&& ones (2^k/2) == ones (2^k/2)) = true) :
    ∃ is, covered k m is = true := by
  obtain ⟨is,rfl⟩ := hx
  exact ⟨is,h⟩

open Lean Elab Term Meta

elab "zoneMask " k:num m:ident ls:ident a:num n:num : term => do
  let .defnInfo mc ← getConstInfo (← resolveGlobalConstNoOverload m)
    | throwError "expected a mask definition"
  let some mask := mc.value.rawNatLit?
    | throwError "expected a literal mask"
  let .defnInfo lc ← getConstInfo (← resolveGlobalConstNoOverload ls)
    | throwError "expected a list definition"
  let mut xs := lc.value
  let mut v := 0
  for j in [:a.getNat+n.getNat] do
    xs ← whnf xs
    if !xs.isAppOfArity ``List.cons 3 then break
    if a.getNat ≤ j then
      let some i := (← whnf xs.getAppArgs[1]!).rawNatLit?
        | throwError "expected numeral index"
      v := v ||| bandShift k.getNat mask i
    xs := xs.getAppArgs[2]!
  return mkRawNatLit v

end BinaryDictionary

#print axioms BinaryDictionary.listed_parts
#print axioms BinaryDictionary.groupPiece
#print axioms BinaryDictionary.groupJoin
#print axioms BinaryDictionary.groupDone
