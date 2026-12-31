module

public import OAI.NumberTheory.Langlands.RankedUltralimitTensor
public import OAI.NumberTheory.Langlands.StoragePack
public import OAI.NumberTheory.Langlands.UFrame.StorageUltra
public import OAI.NumberTheory.Langlands.ULPlan.Eventually

/-!
# Internal-position pack of a step

The book of charts uses representatives; in particular, the step battery
has a specific presentation at every component. The structure isomorphisms
(join, renaming) may be specified only on an ultrafilter-large set.
We assemble this into the usual pack structure **on** the ranked ultraproduct.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Step

open Filter
open scoped Ac

variable {I : Type} (U : UFrame I) {S : I → Store.{0}}
  (B : ∀ i, ChartBook (S i))

abbrev book : ChartBook (U.store S) where
  Chart := ∀ i, (B i).Chart
  loc a := U.cls fun i => (B i).loc (a i)
  tiny a := Eventually.of_forall fun i => (B i).tiny (a i)
  exists_loc h := by
    obtain ⟨r, rfl, hr⟩ := U.store_tiny_lift S h
    choose a ha using fun i => (B i).exists_loc (hr i)
    exact ⟨a, congrArg U.cls (funext ha)⟩
  empty i := (B i).empty
  loc_empty := congrArg U.cls (funext fun i => (B i).loc_empty)

variable {U B}

theorem split_iff {a b c} : (book U B).Split a b c ↔
    ∀ᶠ i in U.f, (B i).Split (a i) (b i) (c i) := by
  constructor
  · rintro ⟨d, e⟩
    filter_upwards [(U.cls_disjoint ..).mp d, U.cls_eq.mp e] with i hi he
    exact ⟨hi, he⟩
  · intro h
    exact ⟨(U.cls_disjoint ..).mpr (h.mono fun _ hi => hi.disjoint),
      U.cls_eq.mpr (h.mono fun _ hi => hi.union)⟩

theorem sends_iff {m a b} : (book U B).Sends (U.cls m) a b ↔
    ∀ᶠ i in U.f, (B i).Sends (m i) (a i) (b i) :=
  U.cls_eq

section rep

-- Recipes for join and renaming representatives: we will use them on
-- the large set, and here we extend arbitrarily elsewhere.

open Classical

variable {T : Store} {C : ChartBook T} {N : Ac} [Tensor N] (J : PackOn C N)

def joinRep (a b c) : Mor (J.bat a ⊗ₒ J.bat b) (J.bat c) :=
  if h : C.Split a b c then (J.join h).hom else 0

def renRep (m : T.Move) (a b) : Mor (J.bat a) (J.bat b) :=
  if h : C.Sends m a b then (J.ren h).hom else 0

theorem joinRep_eq {a b c} (h : C.Split a b c) :
    joinRep J a b c = (J.join h).hom :=
  dite_eq_left h

theorem renRep_eq {m a b} (h : C.Sends m a b) :
    renRep J m a b = (J.ren h).hom :=
  dite_eq_left h

end rep

variable
  {H : I → Ac.{0}} [∀ i, Abel (H i)] [∀ i, Tensor (H i)]
  [∀ i, Measured (H i)] [∀ i, TensorMeasured (H i)]
  {K : ∀ i, PackOn (B i) (H i)} (hK : ∀ i, (K i).Small (len _))
  [Serre.Available.{0}]

local notation "P" => U.ranked H

def bat (a : (book U B).Chart) : (P).cat :=
  (P).obj (fun i => (K i).bat (a i))
    ⟨1, Eventually.of_forall fun i => (hK i (a i)).le⟩

def unit : IsoA (tUnit (P).cat) (bat hK (book U B).empty) :=
  (P).iso _ _ (fun i => (K i).unit)

def join {a b c} (h : (book U B).Split a b c) :
    IsoA (bat hK a ⊗ₒ bat hK b) (bat hK c) :=
  ((P).map_isIso _ _ (f := fun i => joinRep (K i) (a i) (b i) (c i)) (by
    filter_upwards [split_iff.mp h] with i hi
    rw [joinRep_eq _ hi]; exact IsoA.hom_isIso _)).iso

def ren {m a b} (h : (book U B).Sends m a b) :
    IsoA (bat hK a) (bat hK b) :=
  ((P).map_isIso _ _ (f := fun i => renRep (K i) (m.rep i) (a i) (b i)) (by
    rw [m.eq_cls_rep] at h
    filter_upwards [sends_iff.mp h] with i hi
    rw [renRep_eq _ hi]; exact IsoA.hom_isIso _)).iso

theorem unit_hom :
    (unit hK (U := U)).hom = (P).map _ _ (fun i => (K i).unit.hom) :=
  rfl

theorem join_hom {a b c} (h : (book U B).Split a b c) :
    (join hK h).hom = (P).map _ _ (fun i => joinRep (K i) (a i) (b i) (c i)) :=
  rfl

omit [∀ i, TensorMeasured (H i)] in
theorem ren_hom {m a b} (h : (book U B).Sends (U.cls m) a b) :
    (ren hK h).hom = (P).map _ _ (fun i => renRep (K i) (m i) (a i) (b i)) :=
  (P).map_congr_ae _ _ ((UFrame.Germ.rep_cls m).mono fun _ hi => by rw [hi])

def pack : PackOn (book U B) (P).cat where
  bat := bat hK
  join := join hK
  unit := unit hK
  ren := ren hK
  ren_one a := by
    rw [ren_hom hK (m := fun _ => 1), ← (P).map_aid]
    apply (P).map_congr
    intro i
    rw [renRep_eq _ ((B i).sends_one _)]
    exact (K i).ren_one _
  ren_seq {a b c m n} hm hn := by
    obtain ⟨m, rfl⟩ := U.cls_surjective m
    obtain ⟨n, rfl⟩ := U.cls_surjective n
    erw [ren_hom, ren_hom, ren_hom hK (m := fun i => n i * m i), ← ULPlan.map_seq]
    apply (P).map_congr_ae
    filter_upwards [sends_iff.mp hm, sends_iff.mp hn] with i e f
    rw [renRep_eq _ e, renRep_eq _ f, renRep_eq _ ((B i).sends_mul e f)]
    exact (K i).ren_seq e f
  ren_agree {a b m n} hm hn h := by
    obtain ⟨m, rfl⟩ := U.cls_surjective m
    obtain ⟨n, rfl⟩ := U.cls_surjective n
    apply IsoA.ext
    rw [ren_hom, ren_hom]
    apply (P).map_congr_ae
    filter_upwards [sends_iff.mp hm, sends_iff.mp hn, (U.store_agree ..).mp h] with i e f hi
    rw [renRep_eq _ e, renRep_eq _ f, (K i).ren_agree e f hi]
  join_ren {a b c a' b' c' m} h ha hb hc := by
    obtain ⟨m, rfl⟩ := U.cls_surjective m
    erw [join_hom, join_hom, ren_hom, ren_hom, ren_hom, ← ULPlan.map_tensor,
      ← ULPlan.map_seq, ← ULPlan.map_seq]
    apply (P).map_congr_ae
    filter_upwards [split_iff.mp h, sends_iff.mp ha, sends_iff.mp hb, sends_iff.mp hc]
      with i hi e f g
    rw [joinRep_eq _ hi, joinRep_eq _ ((B i).sends_split e f g hi),
      renRep_eq _ e, renRep_eq _ f, renRep_eq _ g]
    exact (K i).join_ren hi e f g
  join_assoc h hl h' hr := by
    erw [join_hom, join_hom, join_hom, join_hom,
      ← ULPlan.map_whiskerRight, ← ULPlan.map_tAssoc_hom, ← ULPlan.map_whiskerLeft,
      ← ULPlan.map_seq, ← ULPlan.map_seq, ← ULPlan.map_seq]
    apply (P).map_congr_ae
    filter_upwards [split_iff.mp h, split_iff.mp hl, split_iff.mp h', split_iff.mp hr]
      with i e el f fr
    rw [joinRep_eq _ e, joinRep_eq _ el, joinRep_eq _ f, joinRep_eq _ fr]
    exact (K i).join_assoc e el f fr
  join_unit_left a := by
    erw [unit_hom, join_hom, ← ULPlan.map_whiskerRight, ← ULPlan.map_seq, ← ULPlan.map_tLUnit_hom]
    apply (P).map_congr
    intro i
    rw [joinRep_eq _ ((B i).split_left _)]
    exact (K i).join_unit_left _
  join_unit_right a := by
    erw [unit_hom, join_hom, ← ULPlan.map_whiskerLeft, ← ULPlan.map_seq, ← ULPlan.map_tRUnit_hom]
    apply (P).map_congr
    intro i
    rw [joinRep_eq _ ((B i).split_right _)]
    exact (K i).join_unit_right _
  join_braid h := by
    erw [join_hom, join_hom, ← ULPlan.map_tBraid_hom, ← ULPlan.map_seq]
    apply (P).map_congr_ae
    filter_upwards [split_iff.mp h] with i hi
    rw [joinRep_eq _ hi.symm, joinRep_eq _ hi]
    exact (K i).join_braid hi

theorem small : (pack (U := U) hK).Small (len _) := fun a =>
  tendsto_nhds_unique (U.ranked_transfers H _)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (hK i (a i)).symm))

theorem pack_unit :
    (pack hK (U := U)).unit.hom = (P).map _ _ (fun i => (K i).unit.hom) :=
  unit_hom hK

theorem pack_join {a b c} (h : (book U B).Split a b c) :
    ((pack hK).join h).hom = (P).map _ _ (fun i => joinRep (K i) (a i) (b i) (c i)) :=
  join_hom hK h

theorem pack_ren {m a b} (h : (book U B).Sends (U.cls m) a b) :
    ((pack hK).ren h).hom = (P).map _ _ (fun i => renRep (K i) (m i) (a i) (b i)) :=
  ren_hom hK h

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Step
