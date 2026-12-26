import BetweenRows
namespace StackPencil
open Finset Module
open scoped Classical RealInnerProductSpace
noncomputable section
variable {F : Type*} [Field F] [Algebra F ℝ]
set_option maxHeartbeats 1800000

-- FinitePlanarProjection.lean
/-- Any finite planar point set admits a linear coordinate x+t*y that
is injective on the set. -/
theorem finite_planar_linear_injective (P:Finset (ℝ×ℝ)) :
    ∃ t:ℝ,Set.InjOn (fun p:ℝ×ℝ=>p.1+t*p.2) (P:Set (ℝ×ℝ)) := by
  classical
  let bad:=(P.product P).image (fun z=>(z.2.1-z.1.1)/(z.1.2-z.2.2))
  let B:=insert (0:ℝ) bad
  have hB:B.Nonempty:=⟨0,mem_insert_self _ _⟩
  let t:=B.max' hB+1
  refine ⟨t,?_⟩
  intro x hx y hy he
  change x.1+t*x.2=y.1+t*y.2 at he
  by_cases hxy:x.2=y.2
  · exact Prod.ext (by rw [hxy] at he;linarith) hxy
  · exfalso
    have hb:(y.1-x.1)/(x.2-y.2)∈B:=mem_insert_of_mem (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩)
    have heq:t=(y.1-x.1)/(x.2-y.2):=by apply (eq_div_iff (sub_ne_zero.mpr hxy)).mpr;nlinarith only [he]
    have H:=le_max' B _ hb
    dsimp [t] at heq
    linarith


def HasOdd (S : Finset Point) :=
  ∃ r : ℝ, Odd (S.image fun p => p.1+r*p.2).card

theorem distinct_odd {S : Finset Point} (hs : Odd S.card) : HasOdd S := by
  obtain ⟨r,hr⟩ := finite_planar_linear_injective S
  exact ⟨r,by rwa [card_image_of_injOn hr]⟩

lemma sufficient {S : Finset Point}
    (h : Even S.card → ∃ r : ℝ, r ≠ 0 ∧ (S.image fun p => p.1+r*p.2).card+1=S.card) :
    HasOdd S := by
  rcases Nat.even_or_odd S.card with he|ho
  · obtain ⟨r,_,hr⟩ := h he
    refine ⟨r,?_⟩
    rw [←hr] at he
    exact Nat.not_even_iff_odd.mp (by simp only [Nat.even_iff] at *;omega)
  exact distinct_odd ho

variable {k l t o : ℝ} {S : Finset Point}

/-- Without any product hypothesis, failure sends the entire
difference space of the two rows into the rescaled ambient space. -/
theorem row_obstruction (h : Gap F t (S.image Prod.snd) k l)
    (hl : (row S l).Nonempty) (hk : (row S k).Nonempty) (ho : o ∈ row S l ∪ row S k)
    (hn : ¬ HasOdd S) :
    space F (row S l ∪ row S k) o ≤ (space F (S.image Prod.fst) o).map (LinearMap.mulLeft F t) := by
  let Y := (space F (S.image Prod.fst) o).map (LinearMap.mulLeft F t)
  have cross (a : ℝ) (ha : a ∈ row S l) (b : ℝ) (hb : b ∈ row S k) : b-a ∈ Y := by
    by_contra he
    exact hn (sufficient fun _ => row_collision h ha hb he)
  obtain ⟨a,ha⟩ := hl
  obtain ⟨b,hb⟩ := hk
  have aux (x : ℝ) (hx : x ∈ row S l ∪ row S k) : x-a ∈ Y := by
    rcases mem_union.mp hx with hx|hx
    · rw [show x-a=b-a-(b-x) by ring]
      exact Y.sub_mem (cross a ha b hb) (cross x hx b hb)
    exact cross _ ha x hx
  apply Submodule.span_le.mpr
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  rw [show i-o=i-a-(o-a) by ring]
  exact Y.sub_mem (aux i (mem_erase.mp hi).2) (aux o ho)
theorem spanning_rows (h : Gap F t (S.image Prod.snd) k l)
    (hl : (row S l).Nonempty) (hk : (row S k).Nonempty) (ho : o ∈ row S l ∪ row S k)
    (hs : space F (S.image Prod.fst) o ≤ space F (row S l ∪ row S k) o)
    {n : ℕ} (hi : Enough F t n) (hn : finrank F (space F (S.image Prod.fst) o) < n) :
    HasOdd S := by
  by_cases he : 1 < (S.image Prod.fst).card
  · obtain ⟨v,hv,hv'⟩ := exists_mem_ne he o
    by_contra hh
    exact escape (mem_space F hv o) (sub_ne_zero.mpr hv') hi hn
      (hs.trans (row_obstruction h hl hk ho hh))
  have hle : (S.image Prod.fst).card ≤ 1 := by omega
  obtain ⟨a,ha⟩ := hl
  have hall (x : Point) (hx : x ∈ S) : x.1 = a :=
    card_le_one.mp hle _ (mem_image_of_mem Prod.fst hx) _ (mem_filter.mp ha).1
  refine ⟨0,?_⟩
  have hh : (S.image fun x => x.1+(0:ℝ)*x.2) = {a} := by
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨mem_image.mpr ⟨(a,l),row_iff.mp ha,by simp⟩,?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    simp [hall y hy]
  rw [hh,card_singleton];decide

theorem full_grid {A K : Finset ℝ} (ha : A.Nonempty) (hk : Isolated F t K)
    (hi : Enough F t A.card) : HasOdd (A.product K) := by
  obtain ⟨k,hk,l,hl,hne,h⟩ := hk
  have he : (A.product K).image Prod.snd = K := by ext; simp;exact fun _ => ha
  have hf : (A.product K).image Prod.fst = A := by
    have hn : K.Nonempty := ⟨_,hl⟩
    ext; simp;exact fun _ => hn
  have eg (i : ℝ) (h : i ∈ K) : row (A.product K) i = A := by
    ext; rw [row_iff];simp [h]
  obtain ⟨o,ho⟩ := ha
  refine spanning_rows (F:=F) (t:=t) (k:=k) (l:=l) (o:=o) ?_ ?_ ?_ ?_ ?_ hi ?_
  · rw [he];exact ⟨hne,h⟩
  · rw [eg l hl];exact ⟨_,ho⟩
  · rw [eg k hk];exact ⟨_,ho⟩
  · rw [eg l hl];exact mem_union_left _ ho
  · rw [eg l hl,eg k hk,union_idempotent,hf]
  rw [hf];exact space_rank F A ho

#print axioms row_obstruction
#print axioms spanning_rows
#print axioms full_grid
end
end StackPencil
