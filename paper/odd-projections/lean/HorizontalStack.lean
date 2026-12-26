import DoubleFiberParity
import GapPairCount
namespace OddProjectionResearch
open Finset
noncomputable section

noncomputable def horizontalPairs (P:Finset (ℝ×ℝ)) : Finset ((ℝ×ℝ)×(ℝ×ℝ)) :=
  (P.product P).filter (fun z=>z.1.2=z.2.2 ∧ z.1.1<z.2.1)
noncomputable def heightPairs (K:Finset ℝ) : Finset (ℝ×ℝ) :=
  (K.product K).filter (fun z=>z.1<z.2)
def displacement (z:(ℝ×ℝ)×(ℝ×ℝ)):ℝ:=z.2.1-z.1.1
def gap (z:ℝ×ℝ):ℝ:=z.2-z.1

/-- The largest height gap always has multiplicity one. -/
theorem height_has_odd_gap (K:Finset ℝ) (hK:2≤K.card) :
    ∃ b∈(heightPairs K).image gap, Odd (((heightPairs K).filter (fun z=>gap z=b)).card) := by
  classical
  have hn:K.Nonempty:=card_pos.mp (by omega)
  let lo:=K.min' hn
  let hi:=K.max' hn
  have hlo:lo∈K:=min'_mem K hn
  have hhi:hi∈K:=max'_mem K hn
  have hlt:lo<hi:=by
    by_contra! H
    have hsub:K⊆{lo}:=by
      intro x hx
      have h1:=min'_le K x hx
      have h2:=le_max' K x hx
      exact mem_singleton.mpr (by linarith)
    have h:=card_le_card hsub
    rw [card_singleton] at h;omega
  let b:=hi-lo
  have hpair:(lo,hi)∈heightPairs K:=mem_filter.mpr ⟨mem_product.mpr ⟨hlo,hhi⟩,hlt⟩
  refine ⟨b,mem_image.mpr ⟨(lo,hi),hpair,rfl⟩,?_⟩
  have he : (heightPairs K).filter (fun z=>gap z=b)={(lo,hi)}:=by
    ext ⟨x,y⟩
    constructor
    · intro H
      have H1:=mem_filter.mp H
      have H2:=mem_product.mp (mem_filter.mp H1.1).1
      have h1:=min'_le K x H2.1
      have h2:=le_max' K y H2.2
      have hh:y-x=hi-lo:=H1.2
      exact mem_singleton.mpr (Prod.ext (by linarith) (by linarith))
    · intro H
      have h:=mem_singleton.mp H
      cases h
      exact mem_filter.mpr ⟨hpair,rfl⟩
  rw [he,card_singleton];decide

/-- In adapted planar coordinates, every horizontal line contains at most
two points. The odd-displacement hypothesis is exactly the finite parity
condition, not a unique spacing assumption. -/
theorem odd_horizontal_stack_levels (P:Finset (ℝ×ℝ)) (K:Finset ℝ)
    (hK:2≤K.card) (hcap:∀ y,(P.filter (fun p=>p.2=y)).card≤2)
    (hdisp:∃ a∈(horizontalPairs P).image displacement, Odd (((horizontalPairs P).filter (fun z=>displacement z=a)).card))
    (heven:Even (P.card*K.card)) :
    ∃ r:ℝ,0<r ∧ Odd (((P.product K).image (fun z=>(z.1.2,z.1.1+r*z.2))).card) := by
  classical
  let X:=horizontalPairs P
  let Y:=heightPairs K
  obtain ⟨r,hr,hodd⟩:=odd_gap_ratio (X.image displacement) (Y.image gap)
    (fun a=>(X.filter (fun z=>displacement z=a)).card) (fun b=>(Y.filter (fun z=>gap z=b)).card)
    hdisp (height_has_odd_gap K hK)
    (by intro a ha;obtain ⟨z,hz,rfl⟩:=mem_image.mp ha;have H: z.1.1<z.2.1:=(mem_filter.mp hz).2.2;dsimp [displacement];linarith)
    (by intro b hb;obtain ⟨z,hz,rfl⟩:=mem_image.mp hb;have H:z.1<z.2:=(mem_filter.mp hz).2;dsimp [gap];linarith)
  let S:=P.product K
  let f (z:(ℝ×ℝ)×ℝ):ℝ×ℝ:=(z.1.2,z.1.1+r*z.2)
  let key (z:(ℝ×ℝ)×ℝ):ℝ:=z.1.1
  have hinj : ∀ x∈S,∀ y∈S,f x=f y → key x=key y → x=y := by
    intro x _ y _ hf hk
    have h1:=congrArg Prod.fst hf
    have h2:=congrArg Prod.snd hf
    change x.1.2=y.1.2 at h1
    change x.1.1+r*x.2=y.1.1+r*y.2 at h2
    change x.1.1=y.1.1 at hk
    exact Prod.ext (Prod.ext hk h1) (by apply mul_left_cancel₀ (ne_of_gt hr);linarith)
  have hF (v:ℝ×ℝ) (_:v∈S.image f) : (S.filter (fun x=>f x=v)).card≤2 := by
    let U:=S.filter (fun x=>f x=v)
    have hInj : Set.InjOn Prod.fst (U: Set ((ℝ×ℝ)×ℝ)) := by
      intro x hx y hy he
      have hx':x∈U:=hx
      have hy':y∈U:=hy
      have Hx:=mem_filter.mp hx'
      have Hy:=mem_filter.mp hy'
      exact hinj x Hx.1 y Hy.1 (Hx.2.trans Hy.2.symm) (congrArg Prod.fst he)
    have hc : (U.image Prod.fst).card=U.card:=card_image_of_injOn hInj
    have hs:U.image Prod.fst⊆P.filter (fun p=>p.2=v.1) := by
      intro p hp
      obtain ⟨z,hz,rfl⟩:=mem_image.mp hp
      have H:=mem_filter.mp hz
      exact mem_filter.mpr ⟨(mem_product.mp H.1).1,congrArg Prod.fst H.2⟩
    have H:=card_le_card hs
    change U.card≤2
    rw [hc] at H;exact H.trans (hcap v.1)
  let C:=(S.product S).filter (fun xy=>f xy.1=f xy.2 ∧ key xy.1<key xy.2)
  let D:=(X.product Y).filter (fun z=>displacement z.1=r*gap z.2)
  have hCD : C.card=D.card := by
    apply card_bij (fun z _=>((z.1.1,z.2.1),(z.2.2,z.1.2)))
    · intro z hz
      have H:=mem_filter.mp hz
      have Hs:=mem_product.mp H.1
      have Hx:=mem_product.mp Hs.1
      have Hy:=mem_product.mp Hs.2
      have H1:=congrArg Prod.fst H.2.1
      have H2:=congrArg Prod.snd H.2.1
      change z.1.1.2=z.2.1.2 at H1
      change z.1.1.1+r*z.1.2=z.2.1.1+r*z.2.2 at H2
      have H3:z.1.1.1<z.2.1.1:=H.2.2
      have H4:z.2.2<z.1.2:=by by_contra! H';have HH:=mul_le_mul_of_nonneg_left H' hr.le;linarith
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨Hx.1,Hy.1⟩,H1,H3⟩,mem_filter.mpr ⟨mem_product.mpr ⟨Hy.2,Hx.2⟩,H4⟩⟩,by dsimp [displacement,gap];linarith⟩
    · intro a _ b _ H
      exact Prod.ext (Prod.ext (congrArg (fun z=>z.1.1) H) (congrArg (fun z=>z.2.2) H)) (Prod.ext (congrArg (fun z=>z.1.2) H) (congrArg (fun z=>z.2.1) H))
    · intro z hz
      have H:=mem_filter.mp hz
      have Hxy:=mem_product.mp H.1
      have HX:=mem_filter.mp Hxy.1
      have HY:=mem_filter.mp Hxy.2
      have Hx:=mem_product.mp HX.1
      have Hy:=mem_product.mp HY.1
      let a:=((z.1.1,z.2.2),(z.1.2,z.2.1))
      have HxY : a∈C := by
        apply mem_filter.mpr
        refine ⟨mem_product.mpr ⟨mem_product.mpr ⟨Hx.1,Hy.2⟩,mem_product.mpr ⟨Hx.2,Hy.1⟩⟩,?_,HX.2.2⟩
        apply Prod.ext
        · exact HX.2.1
        · have HE:=H.2
          dsimp [displacement,gap] at HE
          dsimp [a,f];linarith
      exact ⟨a,HxY,rfl⟩
  have hD : Odd D.card := by rw [show D.card=∑ v∈(X.image displacement).product (Y.image gap),if v.1=r*v.2 then (X.filter (fun z=>displacement z=v.1)).card*(Y.filter (fun z=>gap z=v.2)).card else 0 from gap_pair_count X Y displacement gap r];exact hodd
  have hCount := double_fiber_card S f key hF hinj
  change S.card=(S.image f).card+C.card at hCount
  rw [hCD] at hCount
  have hS : Even S.card := by change Even (P.product K).card; exact (card_product P K) ▸ heven
  obtain ⟨a,ha⟩:=hS
  obtain ⟨b,hb⟩:=hD
  refine ⟨r,hr,?_⟩
  change Odd (S.image f).card
  exact ⟨a-b-1,by omega⟩

#print axioms height_has_odd_gap
#print axioms odd_horizontal_stack_levels
end
end OddProjectionResearch
