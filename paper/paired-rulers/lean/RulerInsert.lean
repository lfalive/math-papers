import RulerCross
open Finset
open scoped Classical
noncomputable section
namespace JointGrid.Rulers

structure Pass (V : Finset ℕ) (x : ℕ) : Prop where
  out : x ∉ V
  slant : ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, x+c ≠ a+b
  mid : ∀ a ∈ V, ∀ b ∈ V, x+x ≠ a+b

variable {S V W : Finset ℕ} {f : ℕ → ℕ} {x y a b : ℕ}

lemma sufficient (h : x ∉ forbidden V) : Pass V x := by
  refine ⟨fun ht => h (mem_union_right _ ht),?_,?_⟩
  · intro i hi j hj k hk he
    exact h (mem_union_left _ (mem_union_left _ (mem_image.mpr
      ⟨((i,j),k),mem_product.mpr ⟨mem_product.mpr ⟨hi,hj⟩,hk⟩,by change i+j-k=x;omega⟩)))
  intro i hi j hj he
  exact h (mem_union_left _ (mem_union_right _ (mem_image.mpr
    ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,by change (i+j)/2=x;omega⟩)))

lemma pass_sidon (h : Sidon ↑V) (hx : Pass V x) : Sidon (↑(insert x V) : Set ℕ) := by
  have h1 := hx.slant
  have h2 := hx.mid
  intro a ha b hb c hc d hd he
  simp only [mem_coe,mem_insert] at ha hb hc hd
  rcases ha with rfl|ha <;> rcases hb with rfl|hb <;>
    rcases hc with rfl|hc <;> rcases hd with rfl|hd <;> try omega
  · exact (h2 _ hc _ hd he).elim
  · exact (h1 _ hc _ hd _ hb he).elim
  · have := h1 _ hc _ hd _ ha;omega
  · exact (h2 _ ha _ hb he.symm).elim
  · exact (h1 _ ha _ hb _ hd he.symm).elim
  · have := h1 _ ha _ hb _ hc;omega
  exact h _ ha _ hb _ hc _ hd he

lemma pass_axis (h : Axis f S) (hp : Pass (S.image f) (f a)) :
    Axis f (insert a S) := by
  have hv : ∀ i ∈ S, f a ≠ f i := fun i hi he => hp.out (mem_image.mpr ⟨i,hi,he.symm⟩)
  refine ⟨?_,by rw [image_insert];exact pass_sidon h.2 hp⟩
  intro i hi j hj he
  simp only [mem_coe,mem_insert] at hi hj
  rcases hi with rfl|hi <;> rcases hj with rfl|hj
  · rfl
  · exact (hv _ hj he).elim
  · exact (hv _ hi he.symm).elim
  exact h.1 hi hj he

lemma axis_pass (h : Axis f (insert a S)) (ha : a ∉ S) : Pass (S.image f) (f a) := by
  have h0 : f a ∉ S.image f := by
    intro he
    obtain ⟨i,hi,he⟩ := mem_image.mp he
    exact ha ((h.1 (mem_insert_of_mem hi) (mem_insert_self _ _) he) ▸ hi)
  have hx := h.2
  rw [image_insert] at hx
  have aux (i) (hi : i ∈ S.image f) (j) (hj : j ∈ S.image f) (k)
      (hk : k ∈ insert (f a) (S.image f)) (he : f a + k = i+j) : False := by
    rcases hx _ (mem_insert_self _ _) _ hk _ (mem_insert_of_mem hi) _
      (mem_insert_of_mem hj) he with he|he
    · exact h0 (he.symm ▸ hi)
    exact h0 (he.symm ▸ hj)
  exact ⟨h0,fun i hi j hj k hk => aux i hi j hj k (mem_insert_of_mem hk),
    fun i hi j hj => aux i hi j hj _ (mem_insert_self _ _)⟩

lemma pass_joint (hx : Pass V x)
    (h : Unblocked W x y) (hs : V ⊆ W) : Pass (insert y V) x := by
  have hv (i : ℕ) (hi : i ∈ V) : x ≠ i := fun e => hx.out (e.symm ▸ hi)
  refine ⟨by simp [h.ne,hx.out],?_,?_⟩
  · intro i hi j hj k hk
    simp only [mem_insert] at hi hj hk
    rcases hi with rfl|hi <;> rcases hj with rfl|hj <;> rcases hk with rfl|hk
    · have := h.ne; omega
    · have := h.right _ (hs hk); omega
    · have := hv _ hj; omega
    · exact h.diff _ (hs hj) _ (hs hk)
    · have := hv _ hi; omega
    · have := h.diff _ (hs hi) _ (hs hk); omega
    · exact h.sum _ (hs hi) _ (hs hj)
    exact hx.slant _ hi _ hj _ hk
  intro i hi j hj
  simp only [mem_insert] at hi hj
  rcases hi with rfl|hi <;> rcases hj with rfl|hj
  · have := h.ne; omega
  · exact h.left _ (hs hj)
  · have := h.left _ (hs hi); omega
  exact hx.mid _ hi _ hj

lemma double_axis (h : Axis f S)
    (hx : Pass (S.image f) (f a)) (hy : Pass (S.image f) (f b))
    (hm : miss (cross W) (f a) (f b)) (hs : S.image f ⊆ W) :
    Axis f (insert a (insert b S)) := by
  apply pass_axis (pass_axis h hy)
  rw [image_insert]
  exact pass_joint hx (unblocked hm) hs

#print axioms double_axis
#print axioms axis_pass
end JointGrid.Rulers
