module

public import OAI.NumberTheory.Langlands.Digit.Direct

/-!
# Changing base lattice

A linear embedding on localization preserves gaps (on valid inputs
with valid images) and thus the geometry up to base-lattice choice.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Passive
open Digit

variable {p : ℕ} [Fact p.Prime]
variable {D E : Type} [AddCommGroup D] [AddCommGroup E]

variable (f : DLoc p D →ₗ[AinfC p] DLoc p E)

def stretch (U : DShell p D) : DShell p E :=
  fun u => (U u).map f

lemma stretch_mono {U V : DShell p D} (h : U ≤ V) : stretch f U ≤ stretch f V :=
  fun u => Submodule.map_mono (h u)

lemma stretch_delta (t : ℝ) (U : DShell p D) :
    stretch f (delta t U) = delta t (stretch f U) :=
  funext fun _ => map_shift ..

open AddMonoidHom (inl inr fst snd)

/-- Extend by the identity on a second summand, to make surjective. -/
def augment : DLoc p (D × E) →ₗ[AinfC p] DLoc p E :=
  f.comp (DA.loc p (fst D E)) + DA.loc p (snd D E)

lemma augment_map (X Y) :
    (dprod X Y).map (augment f) = X.map f ⊔ Y := by
  have l : (augment f).comp (DA.loc p (inl D E)) = f := by
    ext x
    simp [augment, DA.loc_fst_inl, DA.loc_snd_inl]
  have r : (augment f).comp (DA.loc p (inr D E)) = LinearMap.id := by
    ext x
    simp [augment, DA.loc_fst_inr, DA.loc_snd_inr]
  rw [dprod, Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp, l, r, Submodule.map_id]

variable [Finite D] [Finite E] [PPower p D] [PPower p E] [ShellAPI]
variable {f} {U V : DShell p D}

lemma stretch_valid (hf : (std p _).map f ≤ std p _) (hU : IsShell U)
    {W : DShell p E} (hW : IsShell W) (hle : W ≤ stretch f U) :
    IsShell (stretch f U) := by
  have e : stretch f U = fun u => (direct U W u).map (augment f) := by
    funext u
    rw [direct_apply, augment_map]
    exact (sup_eq_left.mpr (hle u)).symm
  rw [e]
  refine (hU.direct hW).map ?_
  rw [← dprod_std, augment_map]
  exact sup_eq_right.mpr hf

lemma gap_stretch (hf : Function.Injective f) (hU : IsShell U) (hV : IsShell V)
    (hu : IsShell (stretch f U)) (hv : IsShell (stretch f V)) :
    (physical p E).gap (stretch f U) (stretch f V) = (physical p D).gap U V := by
  apply le_antisymm
  · exact gapOn_le hu hv hU hV fun _ h =>
      FiberFacts.gap_map (hU.isLat h) (hV.isLat h) _
  apply gapOn_le hU hV hu hv
  intro u h
  have e (X) : (stretch f X u).comap f = X u :=
    Submodule.comap_map_eq_of_injective hf _
  exact (e U) ▸ (e V) ▸ FiberFacts.gap_comap (hu.isLat h) (hv.isLat h) _

lemma cost_diff_stretch (hf : Function.Injective f) (hU : IsShell U) (hV : IsShell V)
    (hu : IsShell (stretch f U)) (hv : IsShell (stretch f V)) :
    (physical p E).cost (stretch f U) - (physical p E).cost (stretch f V) =
      (physical p D).cost U - (physical p D).cost V := by
  rw [(physical p E).cost_sub hu hv, (physical p D).cost_sub hU hV,
    gap_stretch hf hU hV hu hv, gap_stretch hf hV hU hv hu]

lemma dSq_stretch (hf : Function.Injective f) (hU : IsShell U) (hV : IsShell V)
    (hu : IsShell (stretch f U)) (hv : IsShell (stretch f V)) :
    (physical p E).dSq (stretch f U) (stretch f V) = (physical p D).dSq U V := by
  rw [Geometry.dSq, Geometry.dSq]
  congr 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards with t
  change (physical p E).gap (delta t _) _ + (physical p E).gap (delta t _) _ = _
  rw [← stretch_delta, ← stretch_delta, gap_stretch hf (hU.delta _) hV _ hv,
    gap_stretch hf (hV.delta _) hU _ hu]
  · rfl
  · rw [stretch_delta]
    exact hv.delta _
  · rw [stretch_delta]
    exact hu.delta _

end OAI.NumberTheory.Langlands.GaloisReciprocity.Passive
