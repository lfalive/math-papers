import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
An elementary periodic-orbit reduction for the high-altitude game of
Clément Chardine, "Recamán's sequence at high altitude", arXiv:2612.03291,
Definition 3.1. We use a zero-based clock and count the endpoint t in
the zero-area form of the witness condition.
-/

namespace RecamanSky
open Finset

abbrev Path := ℕ → ℤ

def Walk (u : Path) (N : ℕ) : Prop :=
  ∀ t < N, u (t+1) = u t + 1 ∨ u (t+1) = u t - 1

def Window (u : Path) (s t : ℕ) : Prop :=
  s < t ∧ u t = u s + 1 ∧
    ∑ i ∈ range (t-s+1), (u (s+i) - u s) = 0

def Witness (u : Path) (t : ℕ) : Prop := ∃ s, Window u s t

def Forced (u : Path) (t : ℕ) : Prop :=
  u (t+1) = u t + 1 ↔ Witness u t

structure Play (u : Path) (N : ℕ) : Prop where
  start : u 0 ≤ 0
  walk : Walk u N
  rule : ∀ t < N, 2 ≤ u t → Forced u t

variable {u v : Path} {s t k n N : ℕ}

theorem Play.prefix (P : Play u N) (hk : k ≤ N) : Play u k :=
  ⟨P.start, fun i hi => P.walk i (by omega), fun i hi => P.rule i (by omega)⟩

theorem Walk.bound (P : Walk u N) (hst : s ≤ t) (ht : t ≤ N) :
    u t ≤ u s + (t-s : ℕ) := by
  induction t with
  | zero => obtain rfl : s = 0 := by omega
            simp
  | succ t ih =>
    by_cases hs : s ≤ t
    · specialize ih hs (by omega)
      have := P t ht
      omega
    · obtain rfl : s = t+1 := by omega
      simp

theorem Play.bound (P : Play u N) (ht : t ≤ N) : (u t).toNat ≤ t := by
  have := P.walk.bound (Nat.zero_le _) ht
  have := P.start
  omega

theorem window_shift {d e r a : ℕ} {h : ℤ}
    (ha : a ≤ r) (H : ∀ i ≤ r, v (e+i) = u (d+i) + h) :
    Window v (e+a) (e+r) ↔ Window u (d+a) (d+r) := by
  unfold Window
  rw [H a ha, H r le_rfl, Nat.add_sub_add_left, Nat.add_sub_add_left]
  have hs : ∑ i ∈ range (r-a+1), (v (e+a+i) - (u (d+a) + h)) =
      ∑ i ∈ range (r-a+1), (u (d+a+i) - u (d+a)) := by
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [Nat.add_assoc e a i, H (a+i) (by omega), Nat.add_assoc d a i]
    omega
  rw [hs]
  simp
  omega

theorem witness_shift {d e r : ℕ} {h : ℤ}
    (H : ∀ i ≤ r, v (e+i) = u (d+i) + h)
    (Hu : ∀ i < d, u i + 1 < u (d+r))
    (Hv : ∀ i < e, v i + 1 < v (e+r)) :
    Witness v (e+r) ↔ Witness u (d+r) := by
  constructor
  · rintro ⟨i,hi⟩
    have he : e ≤ i := by
      by_contra! hf
      have := Hv i hf
      have := hi.2.1
      omega
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le he
    exact ⟨d+a,(window_shift (by have := hi.1; omega) H).mp hi⟩
  · rintro ⟨i,hi⟩
    have hd : d ≤ i := by
      by_contra! hf
      have := Hu i hf
      have := hi.2.1
      omega
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hd
    exact ⟨e+a,(window_shift (by have := hi.1; omega) H).mpr hi⟩

theorem Play.shift (P : Play u N) (hk : k ≤ N) (c : ℤ) (hc0 : 0 ≤ c) (hc : ∀ i ≤ k, u i ≤ c) :
    Play (fun i => u (k+i) - c) (N-k) := by
  refine ⟨by simpa using hc k le_rfl, ?_, ?_⟩
  · intro i hi
    have := P.walk (k+i) (by omega)
    simp only [← Nat.add_assoc]
    omega
  · intro i hi h
    change 2 ≤ u (k+i) - c at h
    have hw := witness_shift (u := u) (v := fun l => u (k+l) - c)
      (d := k) (e := 0) (r := i) (h := -c)
      (by intros; simp [sub_eq_add_neg])
      (by intro j hj; have := hc j hj.le; omega) (by intros; omega)
    simp only [zero_add] at hw
    unfold Forced
    have hr := P.rule (k+i) (by omega) (by omega)
    unfold Forced at hr
    rw [hw, ← hr]
    simp only [← Nat.add_assoc]
    omega

def top (u : Path) (n : ℕ) : ℕ := (range (n+1)).sup fun i => (u i).toNat

theorem top_le {a : ℕ} : top u n ≤ a ↔ ∀ i ≤ n, u i ≤ (a : ℤ) := by
  simp [top, Nat.lt_succ_iff, Int.toNat_le]

theorem le_top (hi : t ≤ n) : u t ≤ (top u n : ℤ) := top_le.mp le_rfl _ hi

theorem top_mono (h : t ≤ n) : top u t ≤ top u n :=
  top_le.mpr fun _ hi => le_top (hi.trans h)

theorem Play.top_bound (P : Play u N) (hn : n ≤ N) : top u n ≤ n := by
  exact top_le.mpr fun i hi => by have := P.bound (hi.trans hn); omega

def reachable (N m : ℕ) : Prop :=
  ∃ (u : Path) (t : ℕ), t ≤ N ∧ Play u t ∧ m ≤ u t

noncomputable def R (N : ℕ) : ℕ := sSup {m | reachable N m}

theorem reach_bound {m : ℕ} (h : reachable N m) : m ≤ N := by
  obtain ⟨u,t,ht,P,h⟩ := h
  have := P.bound le_rfl
  omega

theorem reachable_zero (N : ℕ) : reachable N 0 :=
  ⟨fun _ => 0, 0, Nat.zero_le N, ⟨le_rfl, by intro t ht; omega, by intro t ht; omega⟩,
    by simp⟩

theorem R_isReachable (N : ℕ) : reachable N (R N) :=
  Nat.sSup_mem (s := {m | reachable N m}) ⟨_,reachable_zero N⟩
    ⟨N,fun _ h => reach_bound h⟩

theorem R_le_self (N : ℕ) : R N ≤ N := reach_bound (R_isReachable N)

theorem le_R {m : ℕ} (h : reachable N m) : m ≤ R N :=
  le_csSup (s := {m | reachable N m}) ⟨N,fun _ h => reach_bound h⟩ h

theorem Play.le_R (P : Play u t) (ht : t ≤ N) : u t ≤ (R N : ℤ) := by
  by_cases h : 0 ≤ u t
  · have := RecamanSky.le_R (m := (u t).toNat) (N := N) ⟨u,t,ht,P,by omega⟩
    omega
  · omega

theorem Play.increment (P : Play u N) (ht : t ≤ N) (hkn : n ≤ t+k) (hn : n ≤ N) :
    top u n ≤ top u t + R k := by
  refine top_le.mpr fun i hi => ?_
  by_cases h : i ≤ t
  · have := le_top (u := u) h
    omega
  · have Q := P.shift ht (top u t) (by omega) (fun _ hj => le_top hj)
    have := (Q.prefix (k := i-t) (by omega)).le_R (N := k) (by omega)
    simp only [Nat.add_sub_of_le (show t ≤ i by omega)] at this
    omega

#print axioms Play.shift
#print axioms Play.increment
#print axioms R_isReachable

end RecamanSky
