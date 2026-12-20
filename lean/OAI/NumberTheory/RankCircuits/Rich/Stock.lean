module
public import OAI.NumberTheory.RankCircuits.Rich.Cone
public import OAI.NumberTheory.RankCircuits.Rich.TupleMint
public import OAI.NumberTheory.RankCircuits.Flags.GridCompact

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} [C.Wealth] {I : NSA.Obj.{3}}
variable {v : I → C.Obj} {x y : ∀ i, (v i).Flag}

@[rich] theorem rich_repair {s : I → Grain G} {u : ∀ i, Arrays (v i)}
    (hv : Petit v) (hs : Petit s) (hu : Richly u) :
    Richly (fun i => repair (s i) (u i)) := by unfold repair; rich

section
variable {V : C.Obj}

-- Adapted from Flags/GridCompact: changed to use only grain-indexed entries.
def slotRepair (s : Grain G) (u : {x : s.index → V.Sub // Legal x}) :
    {X : V.Flag // X.On s} :=
  ⟨span s.weight (fun i => if s.weight i = s.lo then ⊤ else u.1 i)
    Grain.weight_mod (by
      rw [← top_le_iff]
      obtain ⟨i,e⟩ := Grain.exists_weight_eq s.lo_mem
      exact le_trans (by rw [ite_eq_left e]) (Sub.le_join _ i)),
    span_on Grain.weight_mem⟩

end

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} [C.FullStock] {I : NSA.Obj}

/-- Flags on a given grain are minted. Retract of a tuple space by spanning,
with the lowest slot repaired. -/
theorem minted_on [Testable I] (v : I → C.Obj) (s : I → Grain G)
    (hv : Legal v := by legal) (hs : Legal s := by legal) :
    Minted (fun i => {X : (v i).Flag // X.On (s i)}) := by
  refine ((minted_sub v).tuples (fun i => (s i).index) (by rich) (by rich)).retract
    (fun i => slotRepair (s i))
    (fun i X => ⟨fun k => X.1.cut ((s i).weight k), by legal⟩) ?_ ?_ ?_
  · unfold slotRepair
    rich
  · rich
  · intro i X
    exact Subtype.ext (On.repair X.2)

theorem minted_on_petit (v : I → C.Obj) (s : I → Grain G)
    (hv : Petit v) (hs : Petit s) :
    Minted (fun i => {X : (v i).Flag // X.On (s i)}) := by
  small_hoist v s with P r f
  exact (minted_on (fun i => v (r i)) (fun i => s (r i)) (by rich) (by rich)).pull f

theorem stocked_on [Testable I] (v : I → C.Obj) (s : I → Grain G)
    (hv : Legal v := by legal) (hs : Legal s := by legal) :
    Stocked (fun i => {X : (v i).Flag // X.On (s i)}) :=
  (minted_on v s).stocked

/-- Minimize a penalty over flags on a grain. -/
theorem min_on_stock [Testable I] (v : I → C.Obj) (s : I → Grain G)
    (f : ∀ i, (v i).Flag → G.R)
    (hv : Legal v := by legal) (hs : Legal s := by legal)
    (hf : PenaltyOn f := by rich) :
    ∃ x : ∀ i, (v i).Flag, Legal x ∧ (∀ i, (x i).On (s i)) ∧
      ∀ i (Y : (v i).Flag), Y.On (s i) → f i (x i) ≤ f i Y :=
  let ⟨x,lx,m⟩ := (stocked_on v s).min (fun i X => f i X.1) (by rich)
  ⟨fun i => (x i).1,by legal,fun i => (x i).2,fun i Y h => m i ⟨Y,h⟩⟩

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
