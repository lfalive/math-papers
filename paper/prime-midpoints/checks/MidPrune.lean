import MidMixing

namespace GoldbachTransfer
open Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G]

def restrictWeight {α : Type} (u : α → ℝ) (A : Finset α) (x : α) := if x ∈ A then u x else 0
def mass {α : Type} (u : α → ℝ) (A : Finset α) := ∑ x ∈ A,u x

omit [AddCommGroup G] in
lemma mass_eq (u : G → ℝ) (A : Finset G) : (∑ x,restrictWeight u A x) = mass u A := by
  rw [mass,← sum_filter_of_ne (p:=fun x => x ∈ A) (fun x _ hx => by
    by_contra hn
    exact hx (by simp [restrictWeight,hn]))]
  simp [restrictWeight]

lemma triple_eq (u v h : G → ℝ) (A B : Finset G) :
    triple (restrictWeight u A) (restrictWeight v B) h =
      ∑ x ∈ A,u x*(∑ y ∈ B,v y*h (x+y)) := by
  simp only [triple,restrictWeight,ite_mul,mul_ite,zero_mul,mul_zero,←sum_filter]
  simp [mul_sum,mul_assoc]
  rw [←sum_filter_of_ne (p:=fun x => x ∈ A) (fun x _ hx => by
    by_contra hn
    exact hx (by simp [hn]))]
  simp only [filter_mem_eq_inter,univ_inter]
  exact sum_congr rfl fun x hx => by rw [ite_eq_left hx]

lemma cut (u v h I : G → ℝ) (A B : Finset G)
    {H η : ℝ} {d : ℕ} (hH : 0 ≤ H) (he : 0 ≤ η)
    (hu : ∀ x ∈ A,0 ≤ u x) (hv : ∀ y ∈ B,0 ≤ v y ∧ v y ≤ H) (hh : ∀ t,h t ≤ H)
    (hi : ∀ x ∈ A,∀ y ∈ B,I (x+y)=1)
    (hsmall : ∀ χ, ‖hat (h-I) χ‖ ≤ η^2)
    (hgap : mass u A*((d:ℝ)*H^2) <
      mass u A*mass v B - (Fintype.card G:ℝ)^2 *
        (η*(spectrum (restrictWeight u A)+spectrum (restrictWeight v B)+spectrum (h-I)))) :
    ∃ x ∈ A,d ≤ (B.filter (fun y => h (x+y) ≠ 0)).card := by
  have ht := mix (restrictWeight u A) (restrictWeight v B) h I he hsmall (by
    intro x y hx hy
    exact hi x (by by_contra hn;exact hx (by simp [restrictWeight,hn]))
      y (by by_contra hn;exact hy (by simp [restrictWeight,hn])))
  rw [mass_eq,mass_eq,triple_eq] at ht
  by_contra! hn
  apply (not_le.mpr (hgap.trans_le ht))
  rw [mass,sum_mul]
  refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (hu x hx)
  rw [← sum_filter_of_ne (p:=fun y => h (x+y) ≠ 0) (fun y _ he' => by
    intro hz
    exact he' (by rw [hz,mul_zero]))]
  have hd : ((B.filter (fun y => h (x+y) ≠ 0)).card:ℝ) ≤ d := by exact_mod_cast (hn x hx).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hd (sq_nonneg H))
  rw [←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun y hy => ?_
  obtain ⟨hv₁,hv₂⟩ := hv _ (mem_filter.mp hy).1
  rw [sq]
  exact (mul_le_mul_of_nonneg_left (hh _) hv₁).trans (mul_le_mul_of_nonneg_right hv₂ hH)

variable {α : Type}

def many (E : α → α → Prop) (d : ℕ) (B : Finset α) (x : α) := d ≤ (B.filter (E x)).card

def richCuts (w : ℕ → α → ℝ) (V : ℕ → Finset α) (μ : ℕ → ℝ)
    (E : ℕ → α → α → Prop) (d : ℕ → ℕ) (n k : ℕ) :=
  ∀ A ⊆ V n,∀ B ⊆ V (n+k), μ n ≤ mass (w n) A → μ (n+k) ≤ mass (w (n+k)) B →
    ∃ x ∈ A,many (E n) (d n) B x

lemma discard (w : α → ℝ) (V : Finset α) (P : α → Prop) {μ : ℝ}
    (hv : 4*μ ≤ mass w V)
    (h : ∀ A ⊆ V,μ ≤ mass w A → ∃ x ∈ A,P x) :
    3*μ ≤ mass w (V.filter P) := by
  have hsmall : mass w (V.filter (fun x => ¬ P x)) < μ := by
    by_contra! hn
    obtain ⟨x,hx,hp⟩ := h _ (filter_subset _ _) hn
    exact (mem_filter.mp hx).2 hp
  have he : mass w (V.filter P) + mass w (V.filter (fun x => ¬ P x)) = mass w V := by
    exact sum_filter_add_sum_filter_not V P w
  linarith

theorem trim (w : ℕ → α → ℝ) (V : ℕ → Finset α) (μ : ℕ → ℝ)
    (E : ℕ → α → α → Prop) (d : ℕ → ℕ) (s : Finset ℕ) {k : ℕ} (hk : 0 < k)
    (hμ : ∀ n ∈ s,0 ≤ μ n)
    (hv : ∀ n ∈ s,4*μ n ≤ mass (w n) (V n))
    (hc : ∀ n ∈ s,n+k ∈ s → richCuts w V μ E d n k) :
    ∃ T : ℕ → Finset α,∀ n ∈ s,
      T n ⊆ V n ∧ 3*μ n ≤ mass (w n) (T n) ∧
      (n+k ∈ s → ∀ x ∈ T n,many (E n) (d n) (T (n+k)) x) := by
  induction s using Finset.induction_on_min with
  | empty => exact ⟨V,by simp⟩
  | insert n s hn ih =>
    have hi : n ∈ insert n s := mem_insert_self ..
    have hs : s ⊆ insert n s := subset_insert ..
    obtain ⟨T,hT⟩ := ih (fun i hi => hμ i (hs hi)) (fun i hi => hv i (hs hi))
      (fun i hi hj => hc i (hs hi) (hs hj))
    obtain ⟨U,hU,hu,hstep⟩ : ∃ U ⊆ V n,3*μ n ≤ mass (w n) U ∧
        (n+k ∈ insert n s → ∀ x ∈ U,many (E n) (d n) (T (n+k)) x) := by
      by_cases h : n+k ∈ insert n s
      · have h' : n+k ∈ s := (mem_insert.mp h).resolve_left (by omega)
        obtain ⟨h₁,h₂,_⟩ := hT _ h'
        have h₃ : μ (n+k) ≤ mass (w (n+k)) (T (n+k)) := by linarith [hμ _ h]
        refine ⟨(V n).filter (many (E n) (d n) (T (n+k))),filter_subset _ _,
          discard _ _ _ (hv _ hi) ?_,fun _ _ hx => (mem_filter.mp hx).2⟩
        exact fun A hA ha => hc n hi h A hA _ h₁ ha h₃
      exact ⟨V n,Subset.refl _,by linarith [hv _ hi,hμ _ hi],fun he => False.elim (h he)⟩
    refine ⟨Function.update T n U,?_⟩
    intro i hi'
    rcases mem_insert.mp hi' with rfl|h'
    · rw [Function.update_self,Function.update_of_ne (by omega : i+k ≠ i)]
      exact ⟨hU,hu,hstep⟩
    have h₁ := hn i h'
    rw [Function.update_of_ne h₁.ne',Function.update_of_ne (by omega : i+k ≠ n)]
    exact ⟨(hT i h').1,(hT i h').2.1,fun hj =>
      (hT i h').2.2 ((mem_insert.mp hj).resolve_left (by omega))⟩

end
end GoldbachTransfer

#print axioms GoldbachTransfer.cut
#print axioms GoldbachTransfer.trim
