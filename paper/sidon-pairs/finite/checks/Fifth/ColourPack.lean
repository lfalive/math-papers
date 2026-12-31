import ColourChoose

namespace FiveColours
open Finset

def SidSet (U : Finset ℕ) :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U,
    a+b=c+d → ((a=c ∧ b=d) ∨ (a=d ∧ b=c))

def Packed (k : ℕ) (F U : List ℕ) :=
  ∃ f g : ℕ → ℕ, (∀ n ∈ F, ValidPair k n (f n) (g n)) ∧
    let V := F.toFinset.image f ∪ F.toFinset.image g ∪ U.toFinset
    V.card = 2*F.length + U.length ∧ SidSet V

def put (n x : ℕ) (f : ℕ → ℕ) := fun m => if m=n then x else f m

lemma image_put {n : ℕ} {F : List ℕ} (hn : n∉F) (x : ℕ) (f : ℕ → ℕ) :
    (n::F).toFinset.image (put n x f) = insert x (F.toFinset.image f) := by
  have h : F.toFinset.image (put n x f) = F.toFinset.image f := by
    apply image_congr
    intro m hm
    have hne : m≠n := fun h => hn (h ▸ List.mem_toFinset.mp hm)
    simp [put,hne]
  rw [List.toFinset_cons,image_insert,h]
  simp [put]

lemma prepend {k n x y p q : ℕ} {F U : List ℕ} (hn : n ∉ F)
    (hp : ValidPair k n p q) (he : (p=x ∧ q=y) ∨ (p=y ∧ q=x))
    (h : Packed k F (x::y::U)) : Packed k (n::F) U := by
  obtain ⟨f,g,hfg,hV⟩ := h
  refine ⟨put n p f,put n q g,?_,?_⟩
  · intro m hm
    rcases List.mem_cons.mp hm with rfl|ha
    · simpa [put] using hp
    have hne : m≠n := fun h => hn (h ▸ ha)
    simpa [put,hne] using hfg m ha
  dsimp only at hV ⊢
  have heq : (n::F).toFinset.image (put n p f) ∪ (n::F).toFinset.image (put n q g) ∪
      U.toFinset = F.toFinset.image f ∪ F.toFinset.image g ∪ (x::y::U).toFinset := by
    rw [image_put hn,image_put hn]
    ext a
    simp only [mem_union,mem_insert,List.mem_toFinset,List.mem_cons]
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto
  rw [heq]
  refine ⟨?_,hV.2⟩
  rw [hV.1]
  simp only [List.length_cons]
  omega

theorem pack {k : ℕ} (hk : 16 ≤ k) (hu : k < 20)
    {F U : List ℕ} {P : Plan} {b : Bool}
    (hall : ∀ n ∈ F, Row k n) (hnd : F.Nodup)
    (hinit : Consistent U F) (hc : colors F = targets P)
    (hv : valid k b (colors U) P) (hb : EndOk b F) : Packed k F U := by
  induction P generalizing F U with
  | nil =>
    have hf : F = [] := by simpa [colors,targets] using hc
    subst F
    refine ⟨fun _ => 0,fun _ => 0,by simp,?_⟩
    simp only [List.toFinset_nil,image_empty,empty_union,List.length_nil,
      Nat.mul_zero,Nat.zero_add,List.toFinset_card_of_nodup hinit.1,true_and]
    simpa [SidSet,Sid] using hinit.2.1
  | cons pair P ih =>
    obtain ⟨i,j⟩ := pair
    cases F with
    | nil => simp [colors,targets] at hc
    | cons n F =>
      change n%5 :: colors F = (i+j)%5 :: targets P at hc
      obtain ⟨hr,ht⟩ := List.cons.inj hc
      rw [valid,Bool.and_eq_true,Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq] at hv
      obtain ⟨⟨hij,hcost⟩,hP⟩ := hv
      have hm : (b && P.isEmpty)=true → n∉misses := by
        intro h
        rw [Bool.and_eq_true,List.isEmpty_iff] at h
        have he := h.2
        subst P
        have hf : F = [] := by simpa [colors,targets] using ht
        exact hb h.1 n (by simp [hf])
      have hf : fee i j n F U < gain k i j (b && P.isEmpty) := by
        rw [fee_mod,fee_eq_cost,hr,ht]
        exact hcost
      obtain ⟨x,y,hx,hy,hne,hs,ax,ay,hpq⟩ :=
        choose_row hk hu (hall n List.mem_cons_self) hij hr hm hf
      obtain ⟨hn,hd⟩ := List.nodup_cons.mp hnd
      have hnxt := advance hn hinit ax ay hs hne
      have hnvalid : valid k b (colors (x::y::U)) P := by
        change valid k b (x%5::y%5::colors U) P = true
        rw [hx,hy]
        exact hP
      have hlast : EndOk b F := by
        intro h m hm
        apply hb h m
        rw [List.getLast?_cons,hm]
        rfl
      have hrec := ih (fun m h => hall m (List.mem_cons_of_mem n h)) hd hnxt ht hnvalid hlast
      rcases hpq with hp|hp
      · exact prepend hn hp (Or.inl ⟨rfl,rfl⟩) hrec
      exact prepend hn hp (Or.inr ⟨rfl,rfl⟩) hrec

#print axioms image_put
#print axioms prepend
#print axioms pack
end FiveColours
