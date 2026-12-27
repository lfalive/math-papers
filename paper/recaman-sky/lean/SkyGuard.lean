import SkyOrbit

namespace RecamanSky

/-- A cut after which the play never goes lower, and at which all
    possible old witnesses are in the last M positions. -/
structure Guard (u : Path) (N M a : ℕ) : Prop where
  left : M ≤ a
  right : a ≤ N
  high : 2 ≤ u a
  past : ∀ i < a-M, u i + 1 < u a
  future : ∀ i, a ≤ i → i ≤ N → u a ≤ u i

variable {u : Path} {N M a b p h : ℕ}

theorem Walk.lower (P : Walk u N) {s t : ℕ} (hst : s ≤ t) (ht : t ≤ N) :
    u s ≤ u t + (t-s : ℕ) := by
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

abbrev Signature (M : ℕ) := Fin (M+1) → Fin (2*M+1)

def signature (u : Path) (M a : ℕ) : Signature M := fun i =>
  ⟨(u (a-M+i.val) - u a + M).toNat % (2*M+1), Nat.mod_lt _ (by omega)⟩

theorem Guard.read (P : Play u N) (A : Guard u N M a) (i : Fin (M+1)) :
    ((signature u M a i).val : ℤ) = u (a-M+i.val) - u a + M := by
  have ha := A.left
  have h₁ := P.walk.bound (s := a-M+i.val) (by omega) A.right
  have h₂ := P.walk.lower (s := a-M+i.val) (by omega) A.right
  unfold signature
  simp only
  rw [Nat.mod_eq_of_lt (by omega), Int.toNat_of_nonneg (by omega)]

theorem signature_eq (P : Play u N) (A : Guard u N M a) (B : Guard u N M b)
    (hs : signature u M a = signature u M b) (i : ℕ) (hi : i ≤ M) :
    u (b-M+i) = u (a-M+i) + (u b - u a) := by
  let j : Fin (M+1) := ⟨i,by omega⟩
  have ha := A.read P j
  rw [hs,B.read P j] at ha
  change u (b-M+i) - u b + M = u (a-M+i) - u a + M at ha
  omega

/-- From equal signatures, both suffixes must coincide until the end of
    the shorter one. Forced descents matter here as much as forced rises. -/
theorem same_suffix (P : Play u N) (A : Guard u N M a) (B : Guard u N M b)
    (hab : a ≤ b) (hs : signature u M a = signature u M b)
    (k : ℕ) (hk : b+k ≤ N) :
    u (b+k) = u (a+k) + (u b-u a) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp
    | succ k =>
      have ha := A.left
      have hb := B.left
      have hua := A.future (a+k) (by omega) (by omega)
      have hub := B.future (b+k) (by omega) (by omega)
      have hr := witness_shift (u := u) (v := u) (h := u b-u a)
        (d := a-M) (e := b-M) (r := M+k)
        (by
          intro i hi
          by_cases h : i ≤ M
          · exact signature_eq P A B hs i h
          · rw [show b-M+i=b+(i-M) by omega,show a-M+i=a+(i-M) by omega]
            exact ih _ (by omega) (by omega))
        (by intro i hi; rw [← Nat.add_assoc,Nat.sub_add_cancel ha]
            have := A.past i hi; omega)
        (by intro i hi; rw [← Nat.add_assoc,Nat.sub_add_cancel hb]
            have := B.past i hi; omega)
      rw [← Nat.add_assoc, Nat.sub_add_cancel hb,
        ← Nat.add_assoc, Nat.sub_add_cancel ha] at hr
      have hfa := P.rule (a+k) (by omega) (A.high.trans hua)
      have hfb := P.rule (b+k) (by omega) (B.high.trans hub)
      unfold Forced at hfa hfb
      rw [← hfa, ← hfb] at hr
      have hk' := ih k (by omega) (by omega)
      have hwa := P.walk (a+k) (by omega)
      have hwb := P.walk (b+k) (by omega)
      simp only [← Nat.add_assoc]
      omega

/-- Extend the interval starting at d by repeatedly adding height h per period. -/
def repeatBlock (u : Path) (d p h : ℕ) (i : ℤ) : ℤ :=
  u (d + (i % p).toNat) + (i / p) * h

theorem rb_move {d : ℕ} (hp : 0 < p) (i k : ℤ) :
    repeatBlock u d p h (i+k*p) = repeatBlock u d p h i + k*h := by
  unfold repeatBlock
  rw [Int.add_mul_emod_self_right,Int.add_mul_ediv_right _ _ (by omega)]
  ring

theorem rb_read {d t : ℕ} (ht : t < p) : repeatBlock u d p h t = u (d+t) := by
  unfold repeatBlock
  rw [Int.emod_eq_of_lt (by omega) (by omega),Int.ediv_eq_zero_of_lt (by omega) (by omega)]
  simp

theorem rb_guard (P : Play u N) (A : Guard u N M a) (B : Guard u N M b)
    (hs : signature u M a = signature u M b) (hp : 0 < p) (hm : M ≤ p)
    (hab : b = a+p) (hh : u b = u a + h) (t : ℕ) (ht : t ≤ p+M) :
    repeatBlock u (a-M) p h t = u (a-M+t) := by
  by_cases hk : t < p
  · exact rb_read hk
  · have ha := A.left
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show p ≤ t by omega)
    have hb := signature_eq P A B hs i (by omega)
    rw [show a-M+(p+i)=b-M+i by omega,hb]
    by_cases hi : i < p
    · rw [show ((p+i : ℕ) : ℤ) = (i:ℤ)+1*p by omega,rb_move hp,
          rb_read hi]
      omega
    · have h₀ := signature_eq P A B hs 0 (Nat.zero_le _)
      have e : i = p := by omega
      subst i
      rw [show ((p+p : ℕ) : ℤ) = ((0:ℕ):ℤ)+2*p by omega,rb_move hp,rb_read hp,
        show a-M+p=b-M+0 by omega,h₀]
      omega

theorem cycle_of_guards (P : Play u N) (A : Guard u N M a) (B : Guard u N M b)
    (hs : signature u M a = signature u M b) (hp : 0 < p) (hm : M ≤ p)
    (hab : b = a+p) (hh : u b = u a + h) (hg : 0 < h) : Cycle p h := by
  let z := repeatBlock u (a-M) p h
  have ha := A.left
  have hb := B.right
  have hpos : (0:ℤ) < p := by omega
  have hz : ∀ i < (0:ℤ), z i + 1 < u a := by
    intro i hi
    have hi' := Int.emod_lt_of_pos i hpos
    have he := B.past (a-M+(i%p).toNat) (by omega)
    have hq : i / (p:ℤ) ≤ -1 := by have := Int.ediv_neg_of_neg_of_pos hi hpos; omega
    have hx := mul_le_mul_of_nonneg_right hq (show (0:ℤ) ≤ h by omega)
    unfold z repeatBlock
    omega
  have H : ∀ i : ℕ, i ≤ p+M → z i = u (a-M+i) :=
    rb_guard P A B hs hp hm hab hh
  have hr : ∀ t : ℕ, M ≤ t → t < M+p → IRule z t := by
    intro t ht htp
    have hu := A.future (a-M+t) (by omega) (by omega)
    have hw := iw_finite (z := z) (u := u) (d := a-M) (a := 0) (c := 0) (t := t)
      (by intro i hi; simp [H i (by omega)])
      (by intro i hi; have := A.past i hi; omega)
      (by intro i hi; rw [zero_add,H t (by omega)]; have := hz _ hi; omega)
    rw [zero_add] at hw
    have hf := P.rule (a-M+t) (by omega) (A.high.trans hu)
    have hp' := P.walk (a-M+t) (by omega)
    unfold IRule
    rw [← Nat.cast_succ,H (t+1) (by omega),H t (by omega),hw,← Nat.add_assoc]
    exact ⟨hp',hf⟩
  refine ⟨z,hp,hg,rb_move hp,?_⟩
  intro i
  let r := (i-M) % p
  let k := (i-M) / p
  have h₁ : 0 ≤ r := Int.emod_nonneg _ hpos.ne'
  have h₂ : r < p := Int.emod_lt_of_pos _ hpos
  have he : i = ((M + r.toNat : ℕ) : ℤ) + k*p := by
    have h₃ : r + p*k = i-M := Int.emod_add_mul_ediv _ _
    rw [mul_comm k (p:ℤ)]
    omega
  rw [he]
  exact (irule_move (z := z) (a := k*p) (b := k*h)
    (fun i => rb_move hp i k) _).mpr (hr _ (by omega) (by omega))

#print axioms same_suffix
#print axioms cycle_of_guards

end RecamanSky
