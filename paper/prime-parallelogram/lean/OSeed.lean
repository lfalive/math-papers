import OStart

namespace PrimeLaw.OddPairs

variable {f g : ℕ → ℂ}

lemma atSum (F : Law f) (G : Law g) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hodd : 2 < q) (hlt : q < p) (ep : f p = g p) (eq : f q = g q) (ed : f (p-q) = g (p-q)) :
    f (p+q) = g (p+q) := by
  have h := F.pair p q hp hq hodd hlt
  rw [ep, eq, ed, ← G.pair p q hp hq hodd hlt] at h
  exact add_right_cancel h

lemma atDiff (F : Law f) (G : Law g) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hodd : 2 < q) (hlt : q < p) (ep : f p = g p) (eq : f q = g q) (es : f (p+q) = g (p+q)) :
    f (p-q) = g (p-q) := by
  have h := F.pair p q hp hq hodd hlt
  rw [ep, eq, es, ← G.pair p q hp hq hodd hlt] at h
  exact add_left_cancel h

lemma atLeft (F : Law f) (G : Law g) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hodd : 2 < q) (hlt : q < p) (eq : f q = g q) (es : f (p+q) = g (p+q)) (ed : f (p-q) = g (p-q)) :
    f p = g p := by
  have h := F.pair p q hp hq hodd hlt
  rw [eq, es, ed, G.pair p q hp hq hodd hlt] at h
  exact (mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) (add_right_cancel h)).symm

lemma atMul (F : Law f) (G : Law g) {a b : ℕ} (hab : a.Coprime b)
    (ea : f a = g a) (eb : f b = g b) : f (a*b) = g (a*b) := by
  rw [F.mult a b hab, G.mult a b hab, ea, eb]

lemma remove (F : Law f) (G : Law g) {a b : ℕ} (hab : a.Coprime b)
    (ea : f a = g a) (ena : g a ≠ 0) (eab : f (a*b) = g (a*b)) : f b = g b := by
  rw [F.mult a b hab, G.mult a b hab, ea] at eab
  exact mul_left_cancel₀ ena eab


theorem seed (F : Law f) (G : Law g)
    (e2 : f 2 = g 2) (e3 : f 3 = g 3) (nz : g 2 ≠ 0 ∨ g 4 ≠ 0) :
    ∀ n : ℕ, 0 < n → n ≤ 17 → f n = g n := by
  have e1 : f 1 = g 1 := F.unit.trans G.unit.symm
  obtain ⟨s,t,u,_⟩ := initial F
  obtain ⟨s',t',u',_⟩ := initial G
  rw [e2,e3] at s t u
  have e5 : f 5 = g 5 := by linear_combination (s-s')/2
  rw [e5] at t u
  have e4 : f 4 = g 4 := by linear_combination (t-t')/2
  rw [e4] at u
  have e7 : f 7 = g 7 := by linear_combination (u-u')/2
  have e8 : f 8 = g 8 := atSum F G (p:=5) (q:=3) (by decide) (by decide) (by decide) (by decide) e5 e3 e2
  have e10 : f 10 = g 10 := atMul F G (by decide : Nat.Coprime 2 5) e2 e5
  have e14 : f 14 = g 14 := atMul F G (by decide : Nat.Coprime 2 7) e2 e7
  have e11 : f 11 = g 11 := atLeft F G (p:=11) (q:=3) (by decide) (by decide) (by decide) (by decide) e3 e14 e8
  have e6 : f 6 = g 6 := atMul F G (by decide : Nat.Coprime 2 3) e2 e3
  have e16 : f 16 = g 16 := atSum F G (p:=11) (q:=5) (by decide) (by decide) (by decide) (by decide) e11 e5 e6
  have e20 : f 20 = g 20 := atMul F G (by decide : Nat.Coprime 4 5) e4 e5
  have e17 : f 17 = g 17 := atLeft F G (p:=17) (q:=3) (by decide) (by decide) (by decide) (by decide) e3 e20 e14
  have e12 : f 12 = g 12 := atMul F G (by decide : Nat.Coprime 3 4) e3 e4
  have e15 : f 15 = g 15 := atMul F G (by decide : Nat.Coprime 3 5) e3 e5
  have e13 : f 13 = g 13 := atLeft F G (p:=13) (q:=3) (by decide) (by decide) (by decide) (by decide) e3 e16 e10
  have e9 : f 9 = g 9 := by
    rcases nz with h|h
    · have e18 : f 18 = g 18 := atSum F G (p:=11) (q:=7) (by decide) (by decide) (by decide) (by decide) e11 e7 e4
      exact remove F G (by decide : Nat.Coprime 2 9) e2 h e18
    · have e22 : f 22 = g 22 := atMul F G (by decide : Nat.Coprime 2 11) e2 e11
      have e19 : f 19 = g 19 := atLeft F G (p:=19) (q:=3) (by decide) (by decide) (by decide) (by decide) e3 e22 e16
      have e36 : f 36 = g 36 := atSum F G (p:=19) (q:=17) (by decide) (by decide) (by decide) (by decide) e19 e17 e2
      exact remove F G (by decide : Nat.Coprime 4 9) e4 h e36
  intro n hn ht
  interval_cases n <;> assumption

theorem agreeOnFactors (F : Law f) (G : Law g) {m : ℕ} (hm : 0 < m)
    (h : ∀ p e : ℕ, p.Prime → 0 < e → p^e ∣ m → f (p^e) = g (p^e)) :
    f m = g m := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p e hp =>
    by_cases he : e = 0
    · simp [he,F.unit,G.unit]
    exact h p e hp (by omega) dvd_rfl
  | coprime a b ha hb hab l r =>
    exact atMul F G hab (l (by omega) (fun p i hp hi hpi =>
        h p i hp hi (dvd_mul_of_dvd_left hpi b)))
      (r (by omega) (fun p i hp hi hpi => h p i hp hi (dvd_mul_of_dvd_right hpi a)))

end PrimeLaw.OddPairs
