import SparseApply
import Mathlib.Data.ZMod.Basic

namespace SparseTransfer
open Finset
abbrev Window (n J : ℕ) := ZMod (2*radius n J + 1)
def inject (n J : ℕ) : ℕ →+ Window n J := Nat.castAddMonoidHom _

theorem unwrap (n J : ℕ) : embeds (inject n J) n J := by
  intro x y hx hy hh
  change (x:ZMod (2*radius n J + 1)) = (y:ZMod (2*radius n J + 1)) at hh
  rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at hh
  exact hh

def witness (n J : ℕ) (ok : ℕ → ℝ → ℝ → Prop) :=
  ∃ (m : Window n J → ℝ) (k : ℕ) (D : ℝ) (S : Finset ℕ),
    J^2 ≤ 2^k ∧ 0 ≤ D ∧ smallError (inject n J) m n J k D ∧
    S ⊆ Icc 1 J ∧ 3*J ≤ 4*S.card ∧
    ∀ j ∈ S, ok j D (estimate (inject n J) m n J j)

def positive (n J : ℕ) := witness n J (fun _ D y => Nat.sqrt n + 2*D ≤ 2*y)
def limited (n J c : ℕ) := witness n J (fun _ D y => y+D ≤ (c:ℝ)*rep n)

theorem abundant {n J : ℕ} (h : positive n J) :
    J < 2*((Icc 1 J).filter fun j => Nat.sqrt n ≤ 2*rep (n+j^2)).card := by
  obtain ⟨m,k,D,S,hk,hd,hb,hs,hm,hg⟩ := h
  exact many_large (unwrap n J) hk hd hb S hs hm hg

theorem bounded {n J c : ℕ} (h : limited n J c) :
    J < 2*((Icc 1 J).filter fun j => rep (n+j^2) ≤ c*rep n).card := by
  obtain ⟨m,k,D,S,hk,hd,hb,hs,hm,hg⟩ := h
  exact many_small (unwrap n J) hk hd hb S hs hm hg

#print axioms unwrap
#print axioms abundant
#print axioms bounded
end SparseTransfer
