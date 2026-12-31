module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesDiamond
public import OAI.NumberTheory.Langlands.Length.Integral
public import OAI.NumberTheory.Langlands.Length.WinProfile
public import OAI.NumberTheory.Langlands.CoreBasic
public import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Length of diamond products
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands


open scoped Ac
open Depths MeasureTheory

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]
  {X Y X' Y' : C}

lemma monic_star {f : Mor X X'} {g : Mor Y Y'} (hf : f.Monic) (hg : g.Monic) :
    (f ⋆ₐ g).Monic := by
  have e : (f ▷ₛ Y).Monic := by
    apply Mor.Monic.of_seq (g := (sBraid ..).hom)
    rw [sBraid_nat]
    exact (sBraid X Y).hom_monic.seq ((WindowTensor.leftExact Y).map_monic hf)
  simpa only [← sMap_seq, Mor.seq_aid, Mor.aid_seq] using
    e.seq (show (X' ◁ₛ g).Monic from (WindowTensor.leftExact X').map_monic hg)

variable {h : ℝ} {x : Sb X} {y : Sb Y}

lemma diamond_length (e : Eval C) (hh : 0 ≤ h)
    (hx : Killed h x.obj) (hy : Killed h y.obj) :
    (evlen e).sb (diamond h x y) =
      ∫ t in (0:ℝ)..h, (evlen e).profile x.obj (h-t) * (evlen e).profile y.obj t := by
  change (evlen e).rk _ = _
  rw [(evlen e).rk_seq_monic _ (monic_star x.incl_monic y.incl_monic)]
  exact winComp_image e hh hx hy

lemma evlen_tensor_eq_star (e : Eval C) (X Y : C) :
    evlen e (X ⊗ₒ Y) = evlen e (X ⋆ₒ Y) := by
  obtain ⟨d, hd⟩ := LocalCore.torsion Y
  have hy := killed_iff_tau.mpr hd
  rw [← (evlen e).integral_profile_total (hy.tensor_left X),
    ← (evlen e).integral_profile_total (killed_star X hy)]
  simp_rw [profile_tensor, profile_star]

lemma winComp_isIso_of_eval (h : ℝ) (X Y : C)
    (hfull : ∀ e : Eval C, (evlen e).rk (winComp h X Y) = evlen e (X ⋆ₒ Y)) :
    (winComp h X Y).IsIso := by
  have epi : (winComp h X Y).Epic := by
    apply (len_faithful C).epic_of_rk
    unfold Length.rk Length.sb
    rw [← integral_evlen, ← integral_evlen]
    exact integral_congr_ae (Filter.Eventually.of_forall hfull)
  have mono : (winComp h X Y).Monic := by
    apply (len_faithful C).monic_of_rk
    rw [(len C).rk_epic epi, ← integral_evlen, ← integral_evlen]
    exact integral_congr_ae
      (Filter.Eventually.of_forall fun e => (evlen_tensor_eq_star e X Y).symm)
  exact mono.isIso epi

lemma winComp_iso_flat_left (hh : 0 ≤ h) (hx : Killed h X)
    (hflat : ∀ e : Eval C, (evlen e).Flat h X) (hy : Killed h Y) :
    (winComp h X Y).IsIso := by
  apply winComp_isIso_of_eval
  intro e
  have hz := killed_star X hy
  rw [← (evlen e).h_killed hz,
      ← (evlen e).integral_profile_zero _ hh, Length.rk, winComp_image e hh hx hy]
  rw [intervalIntegral.integral_of_le hh, intervalIntegral.integral_of_le hh,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  obtain ⟨-, k, hk⟩ := hflat e
  intro t ht
  dsimp only
  rw [profile_star, (evlen e).profile_of_linear hk, (evlen e).profile_of_linear hk,
    ite_eq_left (max_lt (sub_lt_self _ ht.1) (ht.1.trans ht.2)),
    ite_eq_left (max_lt ht.2 (ht.1.trans ht.2))]

lemma winComp_iso_flat_right (hh : 0 ≤ h) (hx : Killed h X) (hy : Killed h Y)
    (hflat : ∀ e : Eval C, (evlen e).Flat h Y) :
    (winComp h X Y).IsIso := by
  have iso := winComp_iso_flat_left hh hy hflat hx
  have g : winComp h X Y = (tBraid X Y).hom ≫ₐ winComp h Y X ≫ₐ (sBraid X Y).inv := by
    rw [← Mor.seq_assoc, ← winComp_braid hx hy, Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid]
  rw [g]
  exact (tBraid _ _).hom_isIso.seq (iso.seq (sBraid _ _).inv_isIso)

lemma winComp_iso_win_left (hh : 0 ≤ h) (A : FB C) (hy : Killed h Y) :
    (winComp h (win h A) Y).IsIso :=
  winComp_iso_flat_left hh (killed_win ..) (fun e => (evlen e).flat_win A h) hy

lemma winComp_iso_win_right (hh : 0 ≤ h) (hx : Killed h X) (B : FB C) :
    (winComp h X (win h B)).IsIso :=
  winComp_iso_flat_right hh hx (killed_win ..) (fun e => (evlen e).flat_win B h)

end OAI.NumberTheory.Langlands.LatticeModifications
