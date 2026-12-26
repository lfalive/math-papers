import Spanning
namespace StackPencil
open Finset Module
open scoped Classical RealInnerProductSpace
noncomputable section
variable {F : Type*} [Field F] [Algebra F ℝ]
set_option maxHeartbeats 1800000

abbrev Three := EuclideanSpace ℝ (Fin 3)
def atom (p : Point × ℝ) : Three := !₂[p.1.1,p.1.2,p.2]
def coord (a b : ℝ) (p : Point) := a*p.1+b*p.2
def flatten (a b : ℝ) (p : Three) : Point := (a*p 0+b*p 1,p 2)
def OddSpatial (S : Set Three) :=
  ∃ u : Three, u ≠ 0 ∧ Odd ((Set.image (fun p => inner ℝ p u) S).ncard)

lemma lift_to_space (S : Finset Three) {a b : ℝ} (hne : a ≠ 0 ∨ b ≠ 0)
    (h : HasOdd (S.image (flatten a b))) : OddSpatial (↑S) := by
  obtain ⟨r,hr⟩ := h
  let u : Three := !₂[a,b,r]
  have hu : u ≠ 0 := by
    intro hh
    have ha := congrArg (fun z : Three => z 0) hh
    have hb := congrArg (fun z : Three => z 1) hh
    simp [u] at ha hb
    exact hne.elim (· ha) (· hb)
  refine ⟨u,hu,?_⟩
  have he (p : Three) : inner ℝ p u = (flatten a b p).1+r*(flatten a b p).2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [flatten,u,dotProduct,Fin.sum_univ_three]
  rw [←coe_image,Set.ncard_coe_finset]
  rw [image_image] at hr
  have hh : (fun p : Three => inner ℝ p u) =
      (fun z : Point => z.1+r*z.2) ∘ flatten a b := funext he
  rw [hh];exact hr

theorem spatial_rows (S : Set Three) (hs : S.Finite) {a b k l t o : ℝ}
    (hne : a ≠ 0 ∨ b ≠ 0) (U : Finset Point) (hu : U=hs.toFinset.image (flatten a b))
    (h : Gap F t (U.image Prod.snd) k l)
    (hl : (row U l).Nonempty) (hk : (row U k).Nonempty) (ho : o ∈ row U l ∪ row U k)
    (hw : space F (U.image Prod.fst) o ≤ space F (row U l ∪ row U k) o)
    {n : ℕ} (hi : Enough F t n) (hn : finrank F (space F (U.image Prod.fst) o) < n) :
    ∃ u : Three, u ≠ 0 ∧ Odd ((Set.image (fun p => inner ℝ p u) S).ncard) := by
  have hh := spanning_rows h hl hk ho hw hi hn
  rw [hu] at hh
  have ht := lift_to_space _ hne hh
  rw [hs.coe_toFinset] at ht
  exact ht

def prism (P : Finset Point) (K : Finset ℝ) : Set Three :=
  atom '' (↑(P.product K))

lemma flat_prism (P : Finset Point) (K : Finset ℝ) (a b : ℝ) :
    ((P.product K).image atom).image (flatten a b) = (P.image (coord a b)).product K := by
  rw [image_image]
  have h : flatten a b ∘ atom = (fun z : Point × ℝ => (coord a b z.1,z.2)) := by
    ext z <;> simp [flatten,atom,coord]
  rw [h]
  ext z
  rw [mem_image]
  constructor
  · rintro ⟨⟨p,k⟩,hp,rfl⟩
    exact mem_product.mpr ⟨mem_image.mpr ⟨p,(mem_product.mp hp).1,rfl⟩,(mem_product.mp hp).2⟩
  intro hmem
  obtain ⟨hv,hk⟩ := mem_product.mp hmem
  obtain ⟨p,hp,he⟩ := mem_image.mp hv
  exact ⟨(p,z.2),mem_product.mpr ⟨hp,hk⟩,Prod.ext he rfl⟩

theorem pencil_stack (P : Finset Point) (K : Finset ℝ) (hp : P.Nonempty)
    {a b t : ℝ} (hne : a ≠ 0 ∨ b ≠ 0) (hk : Isolated F t K)
    (hi : Enough F t (P.image (coord a b)).card) : OddSpatial (prism P K) := by
  rw [prism,←coe_image]
  apply lift_to_space _ hne
  rw [flat_prism]
  exact full_grid (hp.image _) hk hi

theorem transcendental_stack (P : Finset Point) (K : Finset ℝ) (hp : P.Nonempty)
    {t : ℝ} (hk : Isolated F t K) (ht : Transcendental F t) :
    ∃ u : Three, u ≠ 0 ∧ Odd ((Set.image (fun p => inner ℝ p u) (prism P K)).ncard) :=
  pencil_stack P K hp (a:=1) (b:=0) (Or.inl one_ne_zero) hk (of_transcendental ht _)

theorem degree_stack (P : Finset Point) (K : Finset ℝ) (hp : P.Nonempty)
    {a b t : ℝ} (hne : a ≠ 0 ∨ b ≠ 0) (hk : Isolated F t K)
    (ht : (P.image (coord a b)).card ≤ (minpoly F t).natDegree) :
    ∃ u : Three, u ≠ 0 ∧ Odd ((Set.image (fun p => inner ℝ p u) (prism P K)).ncard) :=
  pencil_stack P K hp hne hk (of_degree ht)

#print axioms spatial_rows
#print axioms pencil_stack
#print axioms transcendental_stack
#print axioms degree_stack
end
end StackPencil
