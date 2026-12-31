module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Mortar
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.ChipRules
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Shape
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.SbFactor

/-!
Interpolation and collision laws after pasting.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

variable {C : Ac} [Abel C] {V A G : Type}
variable (P : PlaceDiagram C (Option A) G) (W : World V (Option A) G) (v : V)
variable [Fintype A] [Measured C]
namespace Cast

variable {P W v} {s : Site A G} {x : Option A → ℝ}
  {w : ℝ} {J K : Band G}
  (R : Cast P W v s)
include R
variable (hx : 0 ≤ width x)
include hx
open Chips

private theorem forward_thin {l j J K} (hl : 0 ≤ l) (hlj : l ≤ j)
    (hJ : Thin J) (hK : Thin K) (hp : s.Pair J K)
    {a b} (hc : b-a ≤ (j-l)*s.ν K) :
    mortar P W v x l J a b ≤ mortar P W v x j K a b := by
  rw [R.thin hx hl hJ, R.thin hx (hl.trans hlj) hK]
  obtain ⟨f, _, eq⟩ := R.ordinary.forward (W.hub v x) hl hlj (R.short hJ) (R.short hK)
    (R.pair hp) (l := a) (t := b) (by rwa [R.L])
  rw [spot, ← eq hx le_rfl]
  exact Mor.range_seq_le ..

private theorem forward {l j J K} (hl : 0 ≤ l) (hlj : l ≤ j)
    (hp : s.Pair J K)
    {a b} (hc : b-a ≤ (j-l)*s.ν K) :
    mortar P W v x l J a b ≤ mortar P W v x j K a b := by
  obtain ⟨K', _, each⟩ := hp.aligned
  rw [← R.cover hx hl _ (Chips.cover J)]
  refine Finset.sup_le fun i _ => ?_
  obtain ⟨sub, ne, thinK, pair⟩ := each i
  apply le_trans _ (R.mono hx (hl.trans hlj) le_rfl sub a b)
  exact R.forward_thin hx hl hlj (Chips.thin J i) thinK pair (hc.trans
    (mul_le_mul_of_nonneg_left (R.site.ν_sub sub ne) (sub_nonneg.mpr hlj)))

private theorem reverse {h j l J K} (hh : 0 < h) (hj : h ≤ j) (hl : h ≤ l)
    (hp : s.Pair J K)
    {a b d} (hc : b-a ≤ (l-h)*s.ν K)
    (hd : (j+l-h) * (Real.exp K.right * s.L) ≤ d-a) :
    ((P.slab x).ch a b a d).push (mortar P W v x j K a b) ≤
      mortar P W v x l J a d ⊔ mortar P W v x (j-h) K a d := by
  have j0 := hh.le.trans hj
  have l0 := hh.le.trans hl
  have jh := sub_nonneg.mpr hj
  have bd := R.site.deep j0 hl hc hd
  obtain ⟨K', cov, each⟩ := hp.aligned
  rw [← R.cover hx j0 _ cov, push_finset]
  refine Finset.sup_le fun i _ => ?_
  obtain ⟨sub, ne, thinK, pair⟩ := each i
  apply le_trans _ (sup_le_sup (R.mono hx l0 le_rfl (le J i) a d) (R.mono hx jh le_rfl sub a d))
  rw [R.thin hx j0 thinK, R.thin hx l0 (Chips.thin J i), R.thin hx jh thinK,
    spot, ← Mor.range_seq]
  apply R.ordinary.reverse hx le_rfl jh (sub_le_self _ hh.le) (by rwa [sub_sub_cancel])
    (R.short (Chips.thin J i)) (R.short thinK) (R.pair pair) bd
  · rw [sub_sub_cancel, R.L]
    exact hc.trans (mul_le_mul_of_nonneg_left (R.site.ν_sub sub ne) (sub_nonneg.mpr hl))
  · rw [show l + (j-h) = j+l-h by ring, R.L]
    exact (mul_le_mul_of_nonneg_left (R.site.high_sub sub ne) (by linarith)).trans hd

theorem law [Finite G] : (mortar P W v x).Law s (width x) := by
  refine ⟨fun hw hu le _ => R.mono hx hw hu le,
    fun hw _ _ _ ab => R.cap hw _ ab,
    fun _ _ => mortar_isSub _,
    fun hw _ _ _ _ ab _ => R.upper hw _ ab,
    fun hw _ => R.cover hx hw,
    ?_, fun hl hj _ _ => R.forward hx hl hj, fun hh hj hl _ _ => R.reverse hx hh hj hl⟩
  intro ι _ w hw J hJ hs a b ab
  have f := R.ordinary.sheet hx rfl hw (flat J) (fun i => R.short (Chips.thin _ _))
    (R.sheet (flat_sheet R.site hs)) ab
  rw [flat_mass, sup_sigma] at f
  exact f

end Cast
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
