module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BaseAir
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Outside

/-! # Keeping only the closure from off-parameter -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R} {O : Layer S} {T : Trait S}

namespace Model

noncomputable section

open Reframe Crewed

variable (M : Model O T)

abbrev ash := M.space.red (closure M.generic)

variable {M} [ChartedAPI R.k] (c : Charted M.space)
include c

lemma charted_ash : Charted M.ash.space :=
  c.red isClosed_closure.isLocallyClosed

lemma dense_ash : Dense (ptMap M.ash.ι ⁻¹' M.generic) := by
  -- as in Normal.OpenNormalization.red_dense
  intro x
  rw [(c.red_closed isClosed_closure).pt.isInducing.closure_eq_preimage_closure_image,
    Set.image_preimage_eq_inter_range, range_red, Set.inter_eq_self_of_subset_left subset_closure]
  change ptMap _ _ ∈ closure M.generic
  exact Set.ext_iff.mp (range_red _) _ |>.mp ⟨x,rfl⟩

omit c in
lemma ash_mem {X : Space R.k} (a : X ⟶ M.space) (x : Charted X)
    (d : Dense (ptMap a ⁻¹' M.generic)) {A} (t : X A) :
    M.ash.mem (a.app t) := by
  apply map_mem_red a _ (x.reduced t)
  have : Set.MapsTo (ptMap a) _ M.generic := Set.mapsTo_preimage ..
  simpa only [d.closure_eq] using this.closure (continuous_ptMap a)


lemma iso_ash : IsoAbove M.ash.ι M.generic := by
  have o : IsOpen M.generic := by
    rw [generic_eq]
    exact (M.param.sec.isClosed_zeroSet (QC.Line.one _).isLine.isBundle).isOpen_compl
  intro A t h
  let i := (M.space.onSet M.generic).ι
  refine ⟨⟨_, ash_mem i (c.openImm (openImm_onSet o)) ?_ ⟨t,h⟩⟩, rfl, fun _ e => Subtype.ext e⟩
  refine dense_univ.mono (fun x _ => ?_)
  change ptMap i x ∈ M.generic
  exact Set.ext_iff.mp (range_ptMap_onSet _) _ |>.mp ⟨x,rfl⟩

variable [LandAPI S]

lemma act_ash {A} (x : M.ash.space A) a h :
    M.ash.mem (M.act.act a x.1 h) := by
  let q := M.ash.ι ≫ M.input
  let s := src O.level q
  let d : arrows O.level q ⟶ M.space := {
    app u := M.act.act _ _ u.fits
    naturality _ _ := (M.act.map_act ..).symm }
  obtain ⟨y,o⟩ := loft_space O.level (charted_ash c) q
  apply ash_mem d y _ ⟨x,a,h⟩
  refine ((dense_ash c).preimage o).mono ?_
  have e : d ≫ M.map ≫ O.t = s ≫ M.ash.ι ≫ M.map ≫ O.t := by
    ext
    exact (congrArg O.t.app (M.equivariant.act ..)).trans (O.t_lift ..)
  rintro z
  simp only [Set.mem_preimage,generic, Layer.generic, ← ptMap_comp, Category.assoc,e]
  exact id

def ashAct : Reframe O.level (M.ash.ι ≫ M.input) where
  act a x h := ⟨_,act_ash c x a h⟩
  app_act _ _ _ := M.act.app_act ..
  map_act _ _ _ _ := Subtype.ext (M.act.map_act ..)
  act_one _ := Subtype.ext (M.act.act_one _)
  act_mul _ _ _ ha hb := Subtype.ext (M.act.act_mul _ _ _ ha hb)

lemma equivariant_ash : (ashAct c).Equivariant M.act M.ash.ι :=
  equivariant_mk (fun _ => rfl) (fun _ _ _ => rfl)

def clink : Model O T :=
  ⟨_,_,_,_, (equivariant_ash c).trans M.equivariant⟩

lemma valid_clink (o : O.Valid) (p : PQPProper M.map) (i : IsoAbove M.map O.generic) :
    (clink c).Valid where
  layer := o
  charted := charted_ash c
  proper := (c.red_proper isClosed_closure).comp p
  iso := (iso_ash c).comp i
  dense := by
    refine (dense_ash c).mono ?_
    intro x h
    change ptMap (M.ash.ι ≫ M.map) x ∈ O.generic
    rwa [ptMap_comp]

end
end Model
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
