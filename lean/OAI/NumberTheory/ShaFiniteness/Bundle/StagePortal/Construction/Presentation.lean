module

public import OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal.Construction.Detect
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Presentation

/-!
# Points present a stage

Objects are modeled on bounded-volume families X with their
groups of points. Cuts are those mapped from families and length
is the score (well-defined by detection). Wires are maps arising
from families (there can also be new morphisms).
-/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness.StagePortal
open Stage Stage.Obj

variable {I : Type} {s : ScoreScale I} {C : I → Stage}

namespace Forest

abbrev Index (s : ScoreScale I) (C : I → Stage) :=
  {X : ObFam C // s.Fits X}

variable (F : Forest s C) {X Y : ObFam C}

def adm (U : AddSubgroup (F.Point X)) : Prop :=
  ∃ V, F.cut V = U

def wt (U : AddSubgroup (F.Point X)) : ℝ :=
  s.score fun i => len (Function.invFun F.cut U i)

theorem bound_len (h : s.Fits X) (U : X.Cuts) : s.Bound (fun i => len (U i)) :=
  h.mono (fun _ => Cut.len_nonneg _) (fun _ => Cut.len_le_vol _)

theorem score_le (h : s.Fits X) {U V : X.Cuts} (e : F.cut U ≤ F.cut V) :
    s.score (fun i => len (U i)) ≤ s.score (fun i => len (V i)) :=
  sub_nonpos.mp <| ((bound_len h U).reads.sub (bound_len h V).reads).le
    ((F.cut_le_iff ..).mp e) (fun _ => sub_le_gap ..)

theorem wt_cut (h : s.Fits X) (U : X.Cuts) :
    F.wt (F.cut U) = s.score (fun i => len (U i)) := by
  have e : F.cut (Function.invFun F.cut (F.cut U)) = F.cut U :=
    Function.invFun_eq ⟨_, rfl⟩
  exact le_antisymm (F.score_le h e.le) (F.score_le h e.ge)

theorem reads (h : s.Fits X) (U : X.Cuts) :
    s.Reads (fun i => len (U i)) (F.wt (F.cut U)) := by
  rw [F.wt_cut h]; exact (bound_len h U).reads

def wire (X Y : ObFam C) : AddSubgroup (F.Point X →+ F.Point Y) where
  carrier := Set.range F.map
  zero_mem' := ⟨_, F.map_zero_map ..⟩
  add_mem' := by rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩; exact ⟨_, F.map_add_map f g⟩
  neg_mem' := by rintro _ ⟨f,rfl⟩; exact ⟨_, F.map_neg_map f⟩

theorem map_ker (f : X.Arrow Y) :
    (F.map f).ker = F.cut (fun i => (f i).ker) := by
  simp only [← Hom.comap_bot, cut_comap, cut_bot]; rfl

theorem map_range (f : X.Arrow Y) :
    (F.map f).range = F.cut (fun i => (f i).range) := by
  simp only [← Hom.map_top, cut_map, cut_top]
  ext; simp [AddSubgroup.mem_map]

theorem map_injective {f : X.Arrow Y} (hf : ∀ i, Function.Injective (f i)) :
    Function.Injective (F.map f) := by
  rw [← AddMonoidHom.ker_eq_bot_iff, map_ker]
  simp [Hom.ker_eq_bot.mpr (hf _), cut_bot]

theorem map_surjective {f : X.Arrow Y} (hf : ∀ i, Function.Surjective (f i)) :
    Function.Surjective (F.map f) := by
  rw [← AddMonoidHom.range_eq_top, map_range]
  simp [Hom.range_eq_top.mpr (hf _), cut_top]

abbrev Model (i : Index s C) := F.Point i.val

theorem has_prod (i j : Index s C) :
    ∃ k : Index s C,
      ∃ p ∈ F.wire k.val i.val, ∃ q ∈ F.wire k.val j.val,
      ∃ l ∈ F.wire i.val k.val, ∃ r ∈ F.wire j.val k.val,
      (∀ x y, p (l x + r y) = x ∧ q (l x + r y) = y) ∧ ∀ z, l (p z) + r (q z) = z := by
  rcases i with ⟨X,h⟩; rcases j with ⟨Y,h'⟩
  let Z : ObFam C := fun i => X i ×ₒ Y i
  let p : Z.Arrow X := fun _ => fst ..
  let q : Z.Arrow Y := fun _ => snd ..
  let l : X.Arrow Z := fun _ => inl ..
  let r : Y.Arrow Z := fun _ => inr ..
  refine ⟨⟨Z, (h.add h').congr fun _ => (vol_prod ..).symm⟩, F.map p, ⟨_, rfl⟩,
    F.map q, ⟨_, rfl⟩, F.map l, ⟨_, rfl⟩, F.map r, ⟨_, rfl⟩, ?_, ?_⟩
  · intro x y
    obtain ⟨x,rfl⟩ := F.classOf_surj x
    obtain ⟨y,rfl⟩ := F.classOf_surj y
    simp only [map, act_class, ← map_add F.classOf, classOf_eq]
    constructor <;> intro t <;> refine Eventually.of_forall fun a i w => ?_
    · simp only [actRep_apply, AddSubgroup.coe_add, Pi.add_apply, sub_zero]
      exact add_zero _
    · simp only [actRep_apply, AddSubgroup.coe_add, Pi.add_apply, sub_zero]
      exact zero_add _
  · intro z
    obtain ⟨z,rfl⟩ := F.classOf_surj z
    simp only [map, act_class, ← map_add F.classOf, classOf_eq]
    intro t; refine Eventually.of_forall fun a i w => ?_
    simp only [AddSubgroup.coe_add, Pi.add_apply, actRep_apply, sub_zero]
    exact Prod.ext (add_zero _) (zero_add _)

def present : Presentation F.Model where
  adm _ := F.adm
  wt _ := F.wt
  wire _ _ := F.wire _ _
  id _ := ⟨_, F.map_id _⟩
  comp := by rintro _ _ _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩; exact ⟨_, F.map_comp ..⟩
  adm_bot _ := ⟨_, F.cut_bot _⟩
  adm_top _ := ⟨_, F.cut_top _⟩
  adm_inf := by rintro _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩; exact ⟨_, F.cut_inf ..⟩
  adm_sup := by rintro _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩; exact ⟨_, F.cut_sup ..⟩
  wt_bot i := by
    rw [← F.cut_bot, F.wt_cut i.property]
    simpa using s.reads_zero.score
  wt_mono := by
    rintro ⟨X,h⟩ _ _ ⟨U,rfl⟩ ⟨V,rfl⟩ e
    rw [F.wt_cut h, F.wt_cut h]
    exact F.score_le h e
  wt_val := by
    rintro ⟨X,h⟩ _ _ ⟨U,rfl⟩ ⟨V,rfl⟩
    rw [← cut_inf, ← cut_sup]
    exact (((F.reads h _).add (F.reads h _)).congr fun i => len_val (U i) (V i)).unique
      ((F.reads h U).add (F.reads h V))
  adm_map := by rintro _ _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩; exact ⟨_, F.cut_map ..⟩
  adm_comap := by rintro _ _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩; exact ⟨_, F.cut_comap ..⟩
  wt_map := by
    rintro ⟨X,h⟩ ⟨Y,k⟩ _ _ ⟨f,rfl⟩ ⟨U,rfl⟩
    rw [← cut_map, map_ker, ← cut_inf]
    exact (((F.reads k _).add (F.reads h _)).congr fun i => (f i).rank (U i)).unique
      (F.reads h U)
  has := ⟨⟨fun i => (C i).pi (fun x : Empty => x.elim),
    s.bound_zero.congr fun _ => by simp [vol_pi]⟩⟩
  sub := by
    rintro ⟨X,h⟩ _ ⟨U,rfl⟩
    let f : (ObFam.Arrow (fun i => (U i).sub) X) := fun i => (U i).incl
    refine ⟨⟨_, (bound_len h U).congr (fun i => (U i).vol_sub.symm)⟩, F.map f, ⟨_, rfl⟩,
      F.map_injective (fun i => (U i).incl_injective), ?_⟩
    simp [map_range, f]
  quo := by
    rintro ⟨X,h⟩ _ ⟨U,rfl⟩
    let f : X.Arrow (fun i => (U i).quot) := fun i => (U i).proj
    refine ⟨⟨_, (h.sub (bound_len h U)).congr (fun i => (U i).vol_quot.symm)⟩, F.map f, ⟨_, rfl⟩,
      F.map_surjective (fun i => (U i).proj_surjective), ?_⟩
    simp [map_ker, f]
  prod := F.has_prod

abbrev D := F.present.stage

@[implicit_reducible] def obj (h : s.Fits X) : F.D.Obj := F.present.obj ⟨X,h⟩

def transMap (h : s.Fits X) (k : s.Fits Y) (f : X.Arrow Y) :
    F.obj h ⟶ₒ F.obj k :=
  ⟨_, F.present.hom (i := ⟨_,h⟩) (j := ⟨_,k⟩) (f := F.map f) ⟨_, rfl⟩⟩

def portal : StagePortal s C F.D where
  base _ := F.obj
  transCut h U := ⟨F.cut U, ⟨U, rfl⟩⟩
  transMap := F.transMap
  transCut_top _ := Cut.sg_injective (F.cut_top _)
  transCut_bot _ := Cut.sg_injective (F.cut_bot _)
  transCut_inf _ U V := Cut.sg_injective (F.cut_inf U V)
  transCut_sup _ U V := Cut.sg_injective (F.cut_sup U V)
  transCut_len := F.reads
  transMap_id {X} _ := Hom.ext (without_expected_type DFunLike.congr_fun (F.map_id X))
  transMap_add _ _ f g := Hom.ext (without_expected_type DFunLike.congr_fun (F.map_add_map f g))
  transMap_comp _ _ _ g f := Hom.ext (without_expected_type DFunLike.congr_fun (F.map_comp g f))
  transCut_map _ _ f U := Cut.sg_injective (F.cut_map f U)
  transCut_comap _ _ f U := Cut.sg_injective (F.cut_comap f U)
  transCut_surj _ V := by
    obtain ⟨U,hU⟩ := V.adm
    exact ⟨U, Cut.sg_injective hU⟩
  covers x := ⟨_, _, ⟨F.present.iso x⟩⟩

end Forest
end OAI.NumberTheory.ShaFiniteness.StagePortal
