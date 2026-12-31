module

public import OAI.NumberTheory.Langlands.Recording.Record
public import OAI.NumberTheory.Langlands.LayersAll
public import OAI.NumberTheory.Langlands.Recording.Layers.LayersSum
public import OAI.NumberTheory.Langlands.Recording.Layers.LayersAssemble

import OAI.NumberTheory.Langlands.AcBasic

/-! The record grading is valid (no splitting needed). -/

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Recording.Record

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {I L R S : Type}
variable [Finite I] (X : S → C) (p : S → Equiv.Perm I)
  {A : Room I C} (P : A.PairLayers L) (r : Label S I L R)

/-- Sector layers indexed by the answer tuple. -/
@[expose, instance_reducible] def sectors (s : S) : Layers (X s ⊗ₒ A.slot) (I → L) :=
  { (((Layers.tensorAll (fun i => P i (p s i))).move (A.pairUp (p s)).symm).map
      (tLeft (X s))) with
    source l := source X p P (s,l)
    obj l := target X p P (s,l) }

variable [Finite L] [Finite S]

abbrev pre (z : R) (a : Fiber r z) := source X p P a.1

lemma incl_layers_inc {z : R} (a : Fiber r z) :
    bipro.incl (pre X p P r z) a ≫ₐ (layers X p P r).inc z = inc X p P a.1 :=
  bipro.incl_desc ..

lemma incl_layers_read {z : R} (a : Fiber r z) :
    bipro.incl (pre X p P r z) a ≫ₐ (layers X p P r).read z =
      read X p P a.1 ≫ₐ bipro.incl (out X p P r z) a :=
  bipro.incl_map ..

lemma link_assemble :
    (Layers.assemble (sectors X p P) r).Link (layers X p P r)
      ((tRight A.slot).biproIso X).symm (fun _ => .refl _) := by
  intro z
  refine ⟨.refl _, ?_, ?_⟩
  · erw [IsoA.refl_hom, Mor.aid_seq, IsoA.symm_hom]
    refine bipro.ext_out fun a => ?_
    erw [← Mor.seq_assoc, Layers.incl_assemble_inc, incl_layers_inc X p P r a,
      Mor.seq_assoc, (tRight A.slot).incl_biproIso_inv X]
    change (_ ◁ₐ _) ≫ₐ (_ ▷ₐ _) = _
    rw [tMap_seq_tMap, Mor.aid_seq, Mor.seq_aid]
    rfl
  · erw [IsoA.refl_hom, IsoA.refl_hom, Mor.seq_aid, Mor.aid_seq]
    rfl

lemma valid_layers [Abel C] [TensorExact C] [Finite R] [LinearOrder L] [LinearOrder R]
    (hr : Ordered r) (h : ∀ i j, (P i j).Valid) :
    (layers X p P r).Valid := by
  apply (link_assemble X p P r).valid
  refine (Layers.adapted_assemble _ _ ?_ hr.inj hr.mono).valid
  intro s
  have ha := Layers.adapted_tensorAll (fun i => P i (p s i)) (fun i => (h ..).adapted)
  exact ((Layers.link_move _ (A.pairUp (p s)).symm).adapted ha).map (tLeft_exact (X s))

lemma ge_grade {X : S → C} [Abel C] [Measured C] [LengthComplete C] [TensorMeasured C]
    [Finite R] [LinearOrder L] [LinearOrder R]
    (hr : Ordered r) (h : ∀ i j, (P i j).Valid) (F : Score (Sb (bipro X))) (z : R) (t : ℝ) :
    (grade p P r F z).ge t = (layers X p P r).cut z ((tRight A.slot).sub (F.ge t)) :=
  (valid_layers X p P r hr h).ge_score z (propagate A F) t

end OAI.NumberTheory.Langlands.Recording.Record
