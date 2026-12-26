import ReverseBox
namespace JointGrid.Multi
open Finset MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {ι : Type*}

structure Lead (d : ℕ) (f p : Pol ι) : Prop where
  lower : f.totalDegree ≤ d
  main : p.totalDegree ≤ d
  match_at : ∀ a : Index ι, a.degree=d → f.coeff a = p.coeff a

variable {d e : ℕ} {f g p q : Pol ι}

lemma Lead.self (h : p.totalDegree ≤ d) : Lead d p p := ⟨h,h,fun _ _ => rfl⟩

lemma Lead.unit : Lead 0 (1 : Pol ι) 1 := Lead.self (by simp)

theorem Lead.affine (h : p.totalDegree ≤ 1) (a : ℝ) : Lead 1 (p+C a) p := by
  refine ⟨(totalDegree_add _ _).trans (max_le h (by simp)),h,?_⟩
  intro u hu
  have hc : (C a : Pol ι).coeff u = 0 := by
    apply coeff_eq_zero_of_totalDegree_lt
    change (C a : Pol ι).totalDegree < u.degree
    rw [hu,totalDegree_C]
    decide
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hc,add_zero]

theorem Lead.mul (h : Lead d f p) (k : Lead e g q) : Lead (d+e) (f*g) (p*q) := by
  refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add h.lower k.lower),
    (totalDegree_mul _ _).trans (Nat.add_le_add h.main k.main),?_⟩
  intro a ha
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  rintro ⟨u,v⟩ ht
  have he : u+v=a := mem_antidiagonal.mp ht
  rw [←he,map_add] at ha
  change f.coeff u * g.coeff v = p.coeff u * q.coeff v
  by_cases hl : d < u.degree
  · have hf : f.coeff u=0 := coeff_eq_zero_of_totalDegree_lt (h.lower.trans_lt hl)
    have hp : p.coeff u=0 := coeff_eq_zero_of_totalDegree_lt (h.main.trans_lt hl)
    rw [hf,hp,zero_mul,zero_mul]
  by_cases hr : e < v.degree
  · have hg : g.coeff v=0 := coeff_eq_zero_of_totalDegree_lt (k.lower.trans_lt hr)
    have hq : q.coeff v=0 := coeff_eq_zero_of_totalDegree_lt (k.main.trans_lt hr)
    rw [hg,hq,mul_zero,mul_zero]
  rw [h.match_at _ (by omega),k.match_at _ (by omega)]

#print axioms Lead.affine
#print axioms Lead.mul
end
end JointGrid.Multi
