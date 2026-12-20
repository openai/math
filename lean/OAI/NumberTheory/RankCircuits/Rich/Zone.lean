module
public import OAI.NumberTheory.RankCircuits.Rich.Wealth
public import OAI.NumberTheory.RankCircuits.Rich.Hoist

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} [C.Wealth] {I : NSA.Obj.{3}}

namespace Zone

variable {A B : I → κ.Wire} {U V : ∀ i, C.Zone (A i)} {W : ∀ i, C.Zone (B i)}
    {f : ∀ i, κ.Arr (A i) (B i)}

@[rich 100] theorem rich_petit (ha : Petit A) (hu : Petit U) :
    Richly U := by
  small_hoist A U with P r g
  have h : Richly (fun j => U (r j)) :=
    rich_zone_iff.mpr ⟨by rich, (Wealth.probe (by rich)).mpr (by rich)⟩
  exact h.pull g

@[rich] theorem twoway_dim (hu : Richly U) : TwoWay (fun i => (U i).dim) := by
  obtain ⟨ha,hu⟩ := rich_zone_iff.mp hu
  revert U
  small_hoist A with P r g
  exact fun _ h => Wealth.length (a := fun j => A (r j)) g (by rich) (by rich) h

@[rich] theorem rich_prod (hu : Richly U) (hw : Richly W) :
    Richly (fun i => (U i).prod (W i)) := by
  obtain ⟨ha,hu⟩ := rich_zone_iff.mp hu
  obtain ⟨hb,hw⟩ := rich_zone_iff.mp hw
  refine rich_zone_iff.mpr ⟨by rich,?_⟩
  revert U W
  small_hoist A B with P r g
  intros
  exact Wealth.prod (a := fun j => A (r j)) (b := fun j => B (r j))
    g (by rich) (by rich) (by rich) (by assumption) (by assumption)

theorem rich_both (hu : Richly U) (hb : Petit B) (hf : Petit f) :
    Richly (fun i => (U i).image (f i)) ∧ Richly (fun i => (U i).ker (f i)) := by
  obtain ⟨ha,h⟩ := rich_zone_iff.mp hu
  rw [rich_zone_iff,rich_zone_iff]
  simp only [ha,hb,true_and]
  clear hu
  revert U
  small_hoist A B f with P r g
  exact fun {_} h => Wealth.imageKer g (fun j => f (r j))
    (by rich) (by rich) (by rich) (by rich) h

@[rich] theorem rich_image (hu : Richly U) (hb : Petit B) (hf : Petit f) :
    Richly (fun i => (U i).image (f i)) := (rich_both hu hb hf).1

@[rich] theorem rich_ker (hu : Richly U) (hb : Petit B) (hf : Petit f) :
    Richly (fun i => (U i).ker (f i)) := (rich_both hu hb hf).2

@[rich] theorem rich_inf (hu : Richly U) (hv : Richly V) :
    Richly (fun i => U i ⊓ V i) := by
  have := (rich_zone_iff.mp hu).1
  change Richly (fun i => (((U i).prod (V i)).ker (Knobs.sub _)).image (Knobs.fst ..))
  rich

@[rich] theorem rich_sup (hu : Richly U) (hv : Richly V) :
    Richly (fun i => U i ⊔ V i) := by
  have := (rich_zone_iff.mp hu).1
  change Richly (fun i => ((U i).prod (V i)).image (Knobs.add _))
  rich

@[rich] theorem rich_whereIn (hu : Richly U) (hw : Richly W) (hf : Petit f) :
    Richly (fun i => (U i).whereIn (f i) (W i)) := by
  have ha := (rich_zone_iff.mp hu).1
  have hb := (rich_zone_iff.mp hw).1
  unfold whereIn
  rich

end Zone

namespace Obj.Sub

variable {X : I → C.Obj} {U V : ∀ i, (X i).Sub} {W : ∀ i, C.Zone (X i).wire}

@[rich 100] theorem rich_petit (hx : Petit X) (hu : Petit U) :
    Richly U := rich_sub_iff.mpr (by rich)

omit [C.Wealth] in
@[rich] theorem rich_zone (hu : Richly U) : Richly (fun i => (U i).zone) :=
  rich_sub_iff.mp hu

omit [C.Wealth] in
@[rich] theorem rich_mk (hw : Richly W) (lo : ∀ i, (X i).den ≤ W i)
    (hi : ∀ i, W i ≤ (X i).num) :
    Richly (fun i => (⟨W i,lo i,hi i⟩ : (X i).Sub)) := rich_sub_iff.mpr hw

@[rich] theorem rich_inf (hu : Richly U) (hv : Richly V) :
    Richly (fun i => U i ⊓ V i) :=
  rich_sub_iff.mpr (Zone.rich_inf (rich_zone hu) (rich_zone hv))

@[rich] theorem rich_sup (hu : Richly U) (hv : Richly V) :
    Richly (fun i => U i ⊔ V i) :=
  rich_sub_iff.mpr (Zone.rich_sup (rich_zone hu) (rich_zone hv))

@[rich] theorem rich_hull (hx : Petit X) (hw : Richly W) :
    Richly (fun i => (X i).hull (W i)) := by unfold hull; rich

@[rich] theorem twoway_dim (hx : Petit X) (hu : Richly U) :
    TwoWay (fun i => (U i).dim) := by unfold dim; rich

@[rich] theorem twoway_leak (hx : Petit X) (hu : Richly U) (hv : Richly V) :
    TwoWay (fun i => (U i).leak (V i)) := by unfold leak; rich

end Obj.Sub

end OAI.NumberTheory.RankCircuits.HX
