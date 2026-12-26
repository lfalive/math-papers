import MergeSides
import District
namespace ClackyTLIR.Split
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 2500000

theorem of_optimal_reserve (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ v, dg (paritySameGraph G) v ≤ 4)
    (ht : ∀ q : V → Bool, Best (paritySameGraph G) q →
      Cheap (paritySameGraph G) q → ∃ J, Reserve G (fun v => if q v then 1 else 0) J) :
    ∃ (a : V → Fin 2) (b : Sym2 V → Fin 2),
      let d := fun i : Fin 2 => fun v : V =>
        (Finset.univ.filter (fun w => G.Adj v w ∧ b s(v,w)=i)).card + if a v=i then 1 else 0
      ∀ u v, G.Adj u v → d (b s(u,v)) u ≠ d (b s(u,v)) v :=
by
    obtain ⟨q,hmax,hmin⟩ := weighted (paritySameGraph G)
    obtain ⟨J,hj⟩ := ht q hmax hmin
    exact twoTotalToColors G (reserved_two G _ (fixed_cut G hd q hmax hmin) hj)

theorem localFansColors (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ v, dg (paritySameGraph G) v ≤ 4)
    (ht : LocalFans (paritySameGraph G)) :
    ∃ (a : V → Fin 2) (b : Sym2 V → Fin 2),
      let d := fun i : Fin 2 => fun v : V =>
        (Finset.univ.filter (fun w => G.Adj v w ∧ b s(v,w)=i)).card + if a v=i then 1 else 0
      ∀ u v, G.Adj u v → d (b s(u,v)) u ≠ d (b s(u,v)) v :=
by
    obtain ⟨c,hc,hf⟩ := label_fans ht
    obtain ⟨p,hp⟩ := good_cut G hd
    exact twoTotalToColors G (good_two G p hp hc hf)

theorem localNineteenColors (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ v, dg (paritySameGraph G) v ≤ 4)
    (ht : SmallDistricts (paritySameGraph G)) :
    ∃ (a : V → Fin 2) (b : Sym2 V → Fin 2),
      let d := fun i : Fin 2 => fun v : V =>
        (Finset.univ.filter (fun w => G.Adj v w ∧ b s(v,w)=i)).card + if a v=i then 1 else 0
      ∀ u v, G.Adj u v → d (b s(u,v)) u ≠ d (b s(u,v)) v :=
by
    obtain ⟨c,hc,hf⟩ := label_limit ht
    obtain ⟨p,hp⟩ := good_cut G hd
    exact twoTotalToColors G (good_two G p hp hc hf)

theorem sparseFansTwoTotal (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ v, dg (paritySameGraph G) v ≤ 4)
    (ht : SparseFans (paritySameGraph G)) : TwoTotal G := by
  obtain ⟨p,hp⟩ := good_cut G hd
  obtain ⟨c,hc,hf⟩ := label_fans (H:=paritySameGraph G)
    (fun s u v h h' _ _ => ht s u v h h')
  exact good_two G p hp hc hf

theorem sparseFansColors (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ v, dg (paritySameGraph G) v ≤ 4)
    (ht : SparseFans (paritySameGraph G)) :
    ∃ (a : V → Fin 2) (b : Sym2 V → Fin 2),
      let d := fun i : Fin 2 => fun v : V =>
        (Finset.univ.filter (fun w => G.Adj v w ∧ b s(v,w)=i)).card + if a v=i then 1 else 0
      ∀ u v, G.Adj u v → d (b s(u,v)) u ≠ d (b s(u,v)) v :=
  twoTotalToColors G (sparseFansTwoTotal G hd ht)

theorem nineteenColors (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ v, dg (paritySameGraph G) v ≤ 4)
    (ht : (fours (paritySameGraph G)).card ≤ 19) :
    ∃ (a : V → Fin 2) (b : Sym2 V → Fin 2),
      let d := fun i : Fin 2 => fun v : V =>
        (Finset.univ.filter (fun w => G.Adj v w ∧ b s(v,w)=i)).card + if a v=i then 1 else 0
      ∀ u v, G.Adj u v → d (b s(u,v)) u ≠ d (b s(u,v)) v :=
  localNineteenColors G hd (fun _ => (card_filter_le _ _).trans ht)

theorem noTwinFansTwoTotal (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ v, dg (paritySameGraph G) v ≤ 4)
    (ht : NoTwinFans (paritySameGraph G)) : TwoTotal G := by
  apply sparseFansTwoTotal G hd
  intro s u v h _
  rw [eq_empty_of_forall_notMem (s:=s) (fun i hi => ht _ _ _ (h i hi))]
  simp

theorem noTwinFansColors (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ v, dg (paritySameGraph G) v ≤ 4)
    (ht : NoTwinFans (paritySameGraph G)) :
    ∃ (a : V → Fin 2) (b : Sym2 V → Fin 2),
      let d := fun i : Fin 2 => fun v : V =>
        (Finset.univ.filter (fun w => G.Adj v w ∧ b s(v,w)=i)).card + if a v=i then 1 else 0
      ∀ u v, G.Adj u v → d (b s(u,v)) u ≠ d (b s(u,v)) v :=
  twoTotalToColors G (noTwinFansTwoTotal G hd ht)

theorem noFourTriangleColors (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ v, dg (paritySameGraph G) v ≤ 4)
    (ht : NoFourTriangle (paritySameGraph G)) :
    ∃ (a : V → Fin 2) (b : Sym2 V → Fin 2),
      let d := fun i : Fin 2 => fun v : V =>
        (Finset.univ.filter (fun w => G.Adj v w ∧ b s(v,w)=i)).card + if a v=i then 1 else 0
      ∀ u v, G.Adj u v → d (b s(u,v)) u ≠ d (b s(u,v)) v :=
by
    apply noTwinFansColors G hd
    intro u v w h
    obtain ⟨hu,hv,hw,huv,huw,hvw,_⟩ := h
    exact ht u v w huv huw hvw hu hv hw

#print axioms of_optimal_reserve
#print axioms localFansColors
#print axioms localNineteenColors
#print axioms sparseFansTwoTotal
#print axioms sparseFansColors
#print axioms nineteenColors
#print axioms noTwinFansTwoTotal
#print axioms noTwinFansColors
#print axioms noFourTriangleColors
end
end ClackyTLIR.Split
