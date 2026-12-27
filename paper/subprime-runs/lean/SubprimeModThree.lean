import SubprimeSegments
namespace SubprimeIndependent

lemma prime_big_not_three (n : ℕ) (hp : n.Prime) (h : 3<n) : n%3≠0 := by
  intro h0
  have hd : 3∣n := Nat.dvd_iff_mod_eq_zero.mpr h0
  rcases (Nat.dvd_prime hp).mp hd with E|E <;> omega

theorem double_prime_mod3 (s t : ℕ) (hs : 3<s+t) (h1 : (s+t).Prime) (h2 : (s+2*t).Prime) :
    (s%3=0 ∧ t%3≠0) ∨ (t%3=0 ∧ s%3≠0) := by
  have hA := prime_big_not_three _ h1 hs
  have hB := prime_big_not_three _ h2 (by omega)
  rw [Nat.add_mod s t 3] at hA
  rw [Nat.add_mod s (2*t) 3,Nat.mul_mod 2 t 3] at hB
  have Hs : s%3=0 ∨ s%3=1 ∨ s%3=2 := by omega
  have Ht : t%3=0 ∨ t%3=1 ∨ t%3=2 := by omega
  rcases Hs with Es|Es|Es <;> rcases Ht with Et|Et|Et <;> simp_all

lemma avg_mod3_same (x : ℕ × ℕ) (he : (x.1+x.2)%2=0) (hmod : x.1%3=x.2%3) :
    (avg x).1%3=x.1%3 ∧ (avg x).2%3=x.2%3 := by
  obtain ⟨s,t⟩ := x
  simp only [avg] at *
  omega

theorem avg_run_mod3_same (x : ℕ × ℕ) (k : ℕ) (hmod : x.1%3=x.2%3)
    (he : ∀ j,j<k → (((avg^[j]) x).1+((avg^[j]) x).2)%2=0) :
    ((avg^[k]) x).1%3=x.1%3 ∧ ((avg^[k]) x).2%3=x.2%3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have H := ih (fun j hj=>he j (by omega))
    have Hmod : ((avg^[k]) x).1%3=((avg^[k]) x).2%3 := by rw [H.1,H.2,hmod]
    have E := avg_mod3_same _ (he k (by omega)) Hmod
    rw [Function.iterate_succ_apply']
    exact ⟨E.1.trans H.1,E.2.trans H.2⟩

theorem pp_following_t_div_three_no_pp (s t k : ℕ) (hs : 3<s+t) (hp : (s+t).Prime) (_hq : (s+2*t).Prime)
    (ht : t%3=0)
    (he : ∀ j,j<k → (((avg^[j]) (s+t,s+2*t)).1+((avg^[j]) (s+t,s+2*t)).2)%2=0)
    (hbig : 3<((avg^[k]) (s+t,s+2*t)).1+((avg^[k]) (s+t,s+2*t)).2) :
    mixedCount ((avg^[k]) (s+t,s+2*t))≤1 := by
  have hm : (s+t)%3=(s+2*t)%3 := by omega
  have hnon := prime_big_not_three (s+t) hp hs
  have hR := avg_run_mod3_same _ k hm he
  let x := (avg^[k]) (s+t,s+2*t)
  have H1 : x.1%3≠0 := by dsimp [x];rw [hR.1];exact hnon
  have H2 : x.2%3≠0 := by dsimp [x];rw [hR.2,← hm];exact hnon
  by_contra! h
  change 1 < mixedCount x at h
  unfold mixedCount at h
  by_cases ha : (x.1+x.2).Prime <;> by_cases hb : ((step x).1+(step x).2).Prime <;> simp [ha,hb] at h
  have hb' : (x.1+2*x.2).Prime := by simpa [step,subprimeValue,ha,add_assoc,add_left_comm,add_comm,two_mul] using hb
  rcases double_prime_mod3 x.1 x.2 hbig ha hb' with E|E
  · exact H1 E.1
  · exact H2 E.1
#print axioms double_prime_mod3
#print axioms pp_following_t_div_three_no_pp
lemma avg_mod3_next (x : ℕ × ℕ) (he : (x.1+x.2)%2=0) :
    (avg x).2%3 = (2*((x.1%3+x.2%3)%3))%3 := by
  obtain ⟨s,t⟩ := x
  simp only [avg] at *
  have H : 2*((s+t)/2)=s+t := by omega
  have Hs : s%3=0 ∨ s%3=1 ∨ s%3=2 := by omega
  have Ht : t%3=0 ∨ t%3=1 ∨ t%3=2 := by omega
  rcases Hs with Es|Es|Es <;> rcases Ht with Et|Et|Et <;> simp only [Es,Et] <;> omega

theorem avg_run_opposite_cycle (x : ℕ × ℕ) (k a : ℕ) (ha : a=1 ∨ a=2)
    (hx : x.1%3=a ∧ x.2%3=3-a)
    (he : ∀ j,j<k → (((avg^[j]) x).1+((avg^[j]) x).2)%2=0) :
    ((avg^[k]) x).1%3=(if k%3=0 then a else if k%3=1 then 3-a else 0) ∧
    ((avg^[k]) x).2%3=(if k%3=0 then 3-a else if k%3=1 then 0 else a) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    have h := ih (fun j hj=>he j (by omega))
    have H := avg_mod3_next _ (he k (by omega))
    rw [Function.iterate_succ_apply']
    change ((avg^[k]) x).2%3 = _ ∧ (avg ((avg^[k]) x)).2%3 = _
    rw [h.1,h.2] at H
    rw [h.2,H]
    have hk : k%3=0 ∨ k%3=1 ∨ k%3=2 := by omega
    have E : (k+1)%3=(k%3+1)%3 := by omega
    rcases ha with rfl|rfl <;> rcases hk with hk|hk|hk <;> simp [E,hk]

theorem pp_following_s_div_three_restriction (s t k : ℕ) (hs : 3<s+t) (hp : (s+t).Prime) (hq : (s+2*t).Prime)
    (hs0 : s%3=0)
    (he : ∀ j,j<k → (((avg^[j]) (s+t,s+2*t)).1+((avg^[j]) (s+t,s+2*t)).2)%2=0)
    (hbig : 3<((avg^[k]) (s+t,s+2*t)).1+((avg^[k]) (s+t,s+2*t)).2)
    (hpp : mixedCount ((avg^[k]) (s+t,s+2*t))=2) : k%3≠0 := by
  have H := double_prime_mod3 s t hs hp hq
  have ht : t%3≠0 := by omega
  have ha : t%3=1 ∨ t%3=2 := by omega
  have hx : (s+t)%3=t%3 ∧ (s+2*t)%3=3-t%3 := by omega
  have C := avg_run_opposite_cycle (s+t,s+2*t) k (t%3) ha hx he
  intro hk
  rw [ite_eq_left hk,ite_eq_left hk] at C
  let x := (avg^[k]) (s+t,s+2*t)
  change mixedCount x=2 at hpp
  unfold mixedCount at hpp
  by_cases hp' : (x.1+x.2).Prime <;> by_cases hq' : ((step x).1+(step x).2).Prime <;> simp [hp',hq'] at hpp
  have hq'' : (x.1+2*x.2).Prime := by simpa [step,subprimeValue,hp',add_assoc,add_left_comm,add_comm,two_mul] using hq'
  have HH := double_prime_mod3 x.1 x.2 hbig hp' hq''
  change x.1%3=t%3 ∧ x.2%3=3-t%3 at C
  omega
#print axioms avg_run_opposite_cycle
#print axioms pp_following_s_div_three_restriction
end SubprimeIndependent
