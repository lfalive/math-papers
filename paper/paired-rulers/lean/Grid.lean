import Direction
namespace JointGrid
open MvPolynomial Finset
noncomputable section

def expo (i j : ℕ) : Bool →₀ ℕ :=
  Finsupp.single false i + Finsupp.single true j

lemma deg_expo (i j : ℕ) : (expo i j).degree = i+j := by
  rw [expo,map_add,Finsupp.degree_single,Finsupp.degree_single]

lemma left_succ (i j : ℕ) : expo (i+1) j = Finsupp.single false 1 + expo i j := by
  ext b
  cases b <;> simp [expo,add_comm]

lemma right_succ (i j : ℕ) : expo i (j+1) = Finsupp.single true 1 + expo i j := by
  ext b
  cases b <;> simp [expo,add_comm]

abbrev Plane := MvPolynomial Bool ℝ
def line (m b : ℝ) : Plane := X false - C m * X true - C b

lemma degree_line (m b : ℝ) : (line m b).totalDegree ≤ 1 := by
  apply (totalDegree_sub_C_le _ _).trans
  apply (totalDegree_sub _ _).trans
  exact max_le (by simp) ((totalDegree_mul _ _).trans (by simp))

lemma main_coeff (f : Plane) (p : Polynomial ℝ) (n : ℕ)
    (hd : f.totalDegree ≤ n) (hn : p.natDegree = n)
    (ht : ∀ i j, i+j=n → f.coeff (expo i j) = p.coeff i)
    (m b : ℝ) (i j : ℕ) (h : i+j=n+1) :
    (line m b * f).coeff (expo i j) =
      ((Polynomial.X - Polynomial.C m)*p).coeff i := by
  have hdeg : f.coeff (expo i j) = 0 := by
    apply coeff_eq_zero_of_totalDegree_lt
    change f.totalDegree < (expo i j).degree
    rw [deg_expo]
    omega
  have hy : (X true * f).coeff (expo i j) = p.coeff i := by
    cases j with
    | zero =>
      rw [coeff_X_mul',Polynomial.coeff_eq_zero_of_natDegree_lt (show p.natDegree < i by omega)]
      simp [expo,Finsupp.mem_support_iff]
    | succ j =>
      rw [right_succ,coeff_X_mul]
      exact ht i j (by omega)
  rw [line,sub_mul,sub_mul,mul_assoc,coeff_sub,coeff_sub,coeff_C_mul,coeff_C_mul,
      hdeg,mul_zero,sub_zero,hy]
  cases i with
  | zero =>
    rw [coeff_X_mul',Polynomial.mul_coeff_zero]
    simp [expo,Finsupp.mem_support_iff]
  | succ i =>
    rw [left_succ,coeff_X_mul,ht i j (by omega),Polynomial.coeff_X_sub_C_mul]

variable {I : Type*}

theorem grid_poly (s : Finset I) (m b : I → ℝ) (hm : ∀ i ∈ s, m i ≠ 0) :
    let f := ∏ i ∈ s, line (m i) (b i)
    f.totalDegree ≤ s.card ∧
    ∀ x y : ℕ, x+y=s.card → f.coeff (expo x y) = (direction s m).coeff x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty,card_empty]
    refine ⟨by simp,?_⟩
    intro i j h
    have h1 : i=0 := by omega
    have h2 : j=0 := by omega
    simp [h1,h2,expo,direction]
  | @insert i s hi ih =>
    have hm' := fun j hj => hm j (mem_insert_of_mem hj : j ∈ insert i s)
    obtain ⟨hd,ht⟩ := ih hm'
    have hn := (properties s m hm').2.2.2.1
    rw [card_insert_of_notMem hi,prod_insert hi]
    refine ⟨(totalDegree_mul _ _).trans ?_,?_⟩
    · have := degree_line (m i) (b i)
      omega
    · rw [show direction (insert i s) m =
        (Polynomial.X-Polynomial.C (m i))*direction s m from prod_insert hi]
      exact main_coeff _ _ _ hd hn ht _ _

theorem avoid_of_coeff (A B : Finset ℝ) (s : Finset I) (m b : I → ℝ)
    (hm : ∀ i ∈ s, m i ≠ 0)
    (h : ∃ x y : ℕ, x+y=s.card ∧ x<A.card ∧ y<B.card ∧ (direction s m).coeff x ≠ 0) :
    ∃ a ∈ A, ∃ z ∈ B, ∀ i ∈ s, a ≠ m i*z+b i := by
  classical
  obtain ⟨x,y,hxy,hx,hy,hc⟩ := h
  let f := ∏ i ∈ s, line (m i) (b i)
  obtain ⟨hd,ht⟩ := grid_poly s m b hm
  have hne : f.coeff (expo x y) ≠ 0 := (ht x y hxy).symm ▸ hc
  have hde : f.totalDegree = (expo x y).degree := by
    refine le_antisymm (by rw [deg_expo,hxy];exact hd) ?_
    exact le_totalDegree (mem_support_iff.mpr hne)
  let T : Bool → Finset ℝ := fun j => if j then B else A
  obtain ⟨p,hp,hpn⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero f _ hne hde T (by
    intro j;cases j <;> simp [T,expo,hx,hy])
  refine ⟨p false,hp false,p true,hp true,?_⟩
  intro i hi he
  apply hpn
  unfold f
  rw [map_prod]
  apply prod_eq_zero hi
  simp [line,he]

theorem avoid_lines (A B : Finset ℝ) (s : Finset I) (m b : I → ℝ)
    (hm : ∀ i ∈ s, m i ≠ 0) (ha : A.Nonempty) (hb : B.Nonempty)
    (hc : s.card+3 ≤ A.card+B.card) :
    ∃ a ∈ A, ∃ z ∈ B, ∀ i ∈ s, a ≠ m i*z+b i :=
  avoid_of_coeff _ _ s m b hm (fits s m hm _ _ (card_pos.mpr ha) (card_pos.mpr hb) hc)

#print axioms avoid_of_coeff
#print axioms avoid_lines
end
end JointGrid
