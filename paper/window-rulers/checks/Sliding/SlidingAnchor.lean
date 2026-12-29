import SlidingRows

/-! A sum collision is tested at its least endpoint index. -/
namespace PrimePairSieve.Sparse.Sliding

def twins : List ℕ → List ℕ
  | [] => []
  | x::l => (x::l).map (x+·) ++ twins l

theorem mem_twins (l : List ℕ) {x y : ℕ} (hx : x ∈ l) (hy : y ∈ l) :
    x+y ∈ twins l := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [twins,List.mem_append]
    rcases List.mem_cons.mp hx with rfl|hx
    · exact Or.inl (List.mem_map.mpr ⟨y,hy,rfl⟩)
    rcases List.mem_cons.mp hy with rfl|hy
    · exact Or.inl (List.mem_map.mpr ⟨x,hx,add_comm _ _⟩)
    · exact Or.inr (ih hx hy)

def distinguish (mask marker x y : ℕ) : Bool :=
  (((x ^^^ y)+mask) &&& marker) == marker

def shifted (z j : ℕ) : ℕ := z >>> (22*j)

def anchorCheck (n z : ℕ) : Bool :=
  let l := (List.range 47).map (fun j => shifted z (j+1))
  let prior := twins l
  let marker := tile 22 (2*n) (2^21)
  let mask := tile 22 (2*n) (2^21-1)
  (z::l).all (fun x => prior.all (distinguish mask marker (z+x)))

def anchored (f : ℕ → ℕ) (i : ℕ) : Prop :=
  ∀ a b c : ℕ, i ≤ a → i < b → i < c → a < i+48 → b < i+48 → c < i+48 →
    f i + f a ≠ f b + f c

variable {lo n z i d x y : ℕ}

theorem distinguish_sound (hx : Fits 22 n (2^21) x) (hy : Fits 22 n (2^21) y)
    (h : distinguish (tile 22 n (2^21-1)) (tile 22 n (2^21)) x y = true)
    (hi : i < n) : digit 22 x i ≠ digit 22 y i := by
  have tag := digit_tag (by decide : 0 < 22) (by decide : 2^21 < base 22)
    (eq_of_beq h) hi
  have he (j : ℕ) (hj : j ≤ i) :
      digit 22 (x ^^^ y) j + digit 22 (tile 22 n (2^21-1)) j < base 22 := by
    rw [digit_xor,digit_tile (by decide : 0 < 22)
      (by decide : 2^21-1 < base 22) (by omega : j < n)]
    have hh := Nat.xor_lt_two_pow (hx j (by omega)) (hy j (by omega))
    unfold base
    omega
  rw [digit_add he,digit_xor,digit_tile (by decide : 0 < 22)
      (by decide : 2^21-1 < base 22) hi] at tag
  intro hxy
  rw [hxy,Nat.xor_self] at tag
  omega

theorem shift_mem (z : ℕ) (hd : 0 < d) (hu : d < 48) :
    shifted z d ∈ (List.range 47).map (fun j => shifted z (j+1)) := by
  refine List.mem_map.mpr ⟨d-1,List.mem_range.mpr (by omega),?_⟩
  rw [Nat.sub_add_cancel hd]

theorem anchorCheck_sound (hr : rowCheck lo (n+24) z = true)
    (hc : anchorCheck n z = true) (hi : i < 2*n) :
    anchored (digit 22 z) i := by
  let t := (List.range 47).map (fun j => shifted z (j+1))
  have same (y : ℕ) (h : i ≤ y) (_hy : y < i+48) :
      digit 22 (shifted z (y-i)) i = digit 22 z y := by
    rw [shifted,digit_drop,Nat.sub_add_cancel h]
  have fit (j : ℕ) (hj : j < 48) : Fits 22 (2*n) small (shifted z j) := by
    intro k hk
    rw [shifted,digit_drop]
    exact row_fits hr (by omega)
  have add (u v : ℕ) (hu : Fits 22 (2*n) small u) (hv : Fits 22 (2*n) small v)
      (k : ℕ) (hk : k < 2*n) :
      digit 22 (u+v) k = digit 22 u k + digit 22 v k := by
    apply digit_add
    intro j hj
    exact lt_of_le_of_lt (Nat.add_le_add (hu j (by omega)).le (hv j (by omega)).le)
      (by decide)
  have fits (u v : ℕ) (hu : Fits 22 (2*n) small u) (hv : Fits 22 (2*n) small v) :
      Fits 22 (2*n) (2^21) (u+v) := by
    intro k hk
    rw [add u v hu hv k hk]
    exact Nat.add_lt_add (hu k hk) (hv k hk)
  intro a b c ha hb hd ha' hb' hd'
  have inA : shifted z (a-i) ∈ z::t := by
    by_cases h0 : i = a
    · simp [h0,shifted]
    · exact List.mem_cons_of_mem _ (shift_mem z (by omega) (by omega))
  have inB : shifted z (b-i) ∈ t := shift_mem z (by omega) (by omega)
  have inC : shifted z (c-i) ∈ t := shift_mem z (by omega) (by omega)
  unfold anchorCheck at hc
  have hh := List.all_eq_true.mp (List.all_eq_true.mp hc _ inA) _ (mem_twins _ inB inC)
  have f0 : Fits 22 (2*n) small z := by simpa [shifted] using fit 0 (by decide)
  have f1 := fit (a-i) (by omega)
  have f2 := fit (b-i) (by omega)
  have f3 := fit (c-i) (by omega)
  have hn := distinguish_sound (fits _ _ f0 f1) (fits _ _ f2 f3) hh hi
  rw [add _ _ f0 f1 i hi,add _ _ f2 f3 i hi,same a ha ha',same b hb.le hb',
    same c hd.le hd'] at hn
  exact hn

end PrimePairSieve.Sparse.Sliding
