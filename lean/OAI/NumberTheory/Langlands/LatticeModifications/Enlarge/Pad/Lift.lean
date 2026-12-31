module

public import OAI.NumberTheory.Langlands.PackOn.Stitch
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Pad.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Grow
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Packed
public import OAI.NumberTheory.Langlands.Reamp
import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Retrofit
import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Scale
import OAI.NumberTheory.Langlands.AF.AFGraph
import OAI.NumberTheory.Langlands.TensorPP.OfCategoryInterchange
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Promotion via ancillary placement
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Pad

open CategoryTheory.Langlands

open Expand
open scoped Ac

variable {L : Ac.{0}} [Tensor L] {X Y : L}

section
variable {A B : L}

def Factor.promote (d : Factor A B) (f : Mor (A ⊗ₒ X) (A ⊗ₒ Y)) : Mor (B ⊗ₒ X) (B ⊗ₒ Y) :=
  (d.frame X).inv ≫ₐ d.anc ◁ₐ f ≫ₐ (d.frame Y).hom

variable [Abel L] [Measured L] [TensorMeasured L]

theorem Factor.graph_promote (d : Factor A B) (f : Mor (A ⊗ₒ X) (A ⊗ₒ Y)) :
    (tLeft B).graphSb (d.promote f) =
      d.pad (.ofCategory L) ((tLeft A).graphSb f) := by
  let i : AI ((tLeft A).seq (tLeft d.anc)) (tLeft B) := ⟨d.frame, by
    intro _ _ g
    change d.anc ◁ₐ A ◁ₐ g ≫ₐ (d.frame _).hom = (d.frame _).hom ≫ₐ B ◁ₐ g
    simp only [Factor.frame_hom]
    strings⟩
  change (tLeft B).graphSb (switch i ((tLeft d.anc).map f)) = _
  rw [switch_graph (tLeft_exact _), ← TensorPP.ofCategory_lcyl]
  rfl

end

namespace Placement

variable [Abel L] [Measured L] [TensorMeasured L]
  {S T T' : Store} {B : ChartBook S} {C : ChartBook T}
  {J : PackOn C L} {σ : T.Hom T'}

theorem back_tick {H : PackOn B L} (d : Placement H J) (V : Packed J σ)
    (h : H.Small (WireSys.ofCategory L).mass)
    (i) (f : Mor (H.bat i ⊗ₒ X) (H.bat i ⊗ₒ Y)) :
    ((d.back V.amp h).pre (Packed.unscale L)).tick i f =
      V.feed (d.chart i) ((d.factor i).promote f) := by
  apply V.w.F.graphSb_inj.mp
  rw [V.graph_feed, Factor.graph_promote]
  exact ((((d.back V.amp h).pre (Packed.unscale L)).socket i).graph f).symm

variable {M : Ac.{0}} [Tensor M] [Abel M] [Measured M] [TensorMeasured M]
  {K : PackOn B M} {F : TFun M L}
  (d : Placement (K.after F) J) (U : Amplified K) [U.w.Sound] (V : Packed J σ)

include d U V in
theorem scales : F.toAF.Scales 1 := by
  refine U.scales_of_pos F fun i => ?_
  have e := ((len L).iso (d.factor i).iso).trans (V.small _)
  rw [len_tObj] at e
  exact lt_of_le_of_ne ((len L).nonneg _)
    (Ne.symm (right_ne_zero_of_mul (ne_of_eq_of_ne e one_ne_zero)))

include d U V in
theorem small : (K.after F).Small (WireSys.ofCategory L).mass := by
  intro i
  rw [WireSys.mass_ofCategory]
  exact ((d.scales U V).len_eq _).trans (U.small i)

include U V in
theorem length_anc (i) : len L (d.factor i).anc = 1 :=
  (WireSys.mass_ofCategory ..).symm.trans
    ((d.factor i).mass _ (d.small U V i) (V.amp.small _))

variable [Reamp.{0}] [HasDenseExtensions.{0}]

/-- Promote old active arrows into the new stock.

* Push, under the wire identification, is given on *any* battery presentation:
  apply F and extend along the placement.
* Accordingly, for any old bank placed into a specified region,
  support there is carried into that region
  (more precisely, its image in the new store). -/
theorem hoist :
    ∃ m : Hoist U.w (V.w.pull F),
      (∀ i {X Y} (f : Mor (K.bat i ⊗ₒ X) (K.bat i ⊗ₒ Y)),
        m.read (m.push.map (U.feed i f)) =
          V.feed (d.chart i) ((d.factor i).promote
            ((F.mul ..).hom ≫ₐ F.map f ≫ₐ (F.mul ..).inv))) ∧
      ∀ r t, S.Bank r → d.Into r t → m.Into r (σ.region t) := by
  obtain ⟨m, hm⟩ := retrofit U (d.back V.amp (d.small U V)) V.unit
  simp only [back_tick] at hm
  refine ⟨m, hm, fun r t hr h X Y f hf => ?_⟩
  obtain ⟨i, hi, g, rfl⟩ := (U.supports_bank_iff hr _).mp hf
  rw [supports_pull, hm]
  exact (V.supports_feed ..).mono (σ.mono (h i hi))

end Placement
end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Pad
