module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Glimmer.Waves
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Shade
public import OAI.NumberTheory.Langlands.BlochKato.Stitch
import OAI.NumberTheory.Langlands.BlochKato.Cart.Valid.TempFrame
import OAI.NumberTheory.Langlands.CellFrame.FrameSpace

/-!
# Shaded lamp stitches
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Glimmer

open LinearAlgebra.Langlands.MatrixTape BlochKato
open scoped Classical

variable {D : Hub} (b : Glimmer D)

open ArithmeticIntersections Packet Mark Section Pressure

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {n : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} (W : World C n B E r s)


open _root_.MeasureTheory ProbabilityTheory

/-- Rows of shades. -/
abbrev Canopy := b.Lamp (C.F n) → Shade W.Ext

namespace Canopy

variable {b W} (L : b.Canopy W)

def blind : b.Canopy W := fun i => (L i).blind

structure Covers (x : b.Lamp (C.F n) → Score2 W.Ext) (f : ℝ → ℝ) (R : ℝ) : Prop where
  nonneg : 0 ≤ R
  law (i) : (x i).law = gaussianReal 0 1
  images (i) : (L i).Images (x i) f R

lemma exists_covers [HaveMarker] [Fam.BasicAPI] [StabilizeAPI] [E.R.Ambient]
    {S : Roll K} {H : W.Booth (C.surface S n)} {heat : Heat W.Ext}
    (hk : (H.kit heat).Valid)
    {d : PosReal} {Z : b.Panels s} (hz : Z.Aligned W heat d)
    {M : ℕ} (hm : 0 < M) (q : Mark.Place (b.row n M))
    {R η f} (hf : Clip f R η) (hfin : (Set.range f).Finite) :
    ∃ L : b.Canopy W, L.Covers (b.waves W heat d q) f R := by
  have ex (i) : ∃ u : Shade W.Ext, u.Images (b.waves W heat d q i) f R := by
    refine Shade.exists_images (fun y hy => ?_) hf hfin
    exact hk.cart.temp_frame q ((b.tag n (b.read i)).good_pilot M d) hy
  choose L h using ex
  exact ⟨L,(abs_nonneg _).trans (hf.le 0),hz.law_waves hm q,h⟩

/-- Value as stitches, for offset θ ≥ R at scale a. -/
@[instance_reducible]
def pleat (a θ : ℝ) : Stitches (C.G n) W.Ext where
  ι := b.Lamp (C.F n)
  pin i :=
    { I := (L i).I
      frame := (L i).frame
      cap := (a * (θ+θ)) • b.patch C n i
      f := fun j => (a * (θ - (L i).y j)) • b.patch C n i }

namespace Covers

open Analysis.Langlands

variable {L} {x f R} (h : L.Covers x f R)
include h

lemma blind : L.blind.Covers x 0 R :=
  ⟨h.nonneg, h.law, fun i => (L i).images_blind _ h.nonneg⟩

lemma mean_point (i) : (L i).point.mean = 0 := (h.images i).mean (h.law i)

lemma pleat_mean (a θ) : (L.pleat a θ).mean = (L.blind.pleat a θ).mean := by
  simp only [Stitches.mean,Stitch.mean,pleat,Canopy.blind,Shade.blind]
  apply Finset.sum_congr rfl
  intro i _
  have hm : ∑ j, rk ((L i).frame.cell j) * (L i).y j = 0 :=
    ((L i).frame.mean_point _).symm.trans (h.mean_point i)
  change ∑ j, rk ((L i).frame.cell j) • (a * (θ - (L i).y j)) • b.patch C n i =
    ∑ j, rk ((L i).frame.cell j) • (a * (θ - 0)) • b.patch C n i
  simp only [sub_zero,
    smul_smul,← Finset.sum_smul]
  congr 1
  simp only [mul_sub,Finset.sum_sub_distrib]
  rw [sub_eq_self]
  simp_rw [mul_left_comm _ a, ← Finset.mul_sum, hm,mul_zero]

lemma pleat_valid [Annuli.Pricer] (hb : b.Valid) {a θ} (ha : 0 ≤ a) (ht : R ≤ θ) :
    (L.pleat a θ).Valid := by
  have t := h.nonneg.trans ht
  have p : 0 ≤ a * (θ+θ) := by positivity
  constructor
  · intro i
    have hp := hb.patch_nonneg C n i
    refine ⟨smul_nonneg p hp,(hb.patch_compact C n i).smul _,fun j => ?_,fun j => ?_⟩
    · exact smul_nonneg (mul_nonneg ha (sub_nonneg.mpr
        ((abs_le.mp ((h.images i).bound j)).2.trans ht))) hp
    · exact smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by linarith [(abs_le.mp ((h.images i).bound j)).1]) ha) hp
  · intro i j hn
    ext z
    rw [Age.inf_apply]
    simp only [pleat,Age.smul_apply, ← mul_min_of_nonneg _ _ p,← Age.inf_apply,
      hb.patch_disjoint C n hn,Age.zero_apply,mul_zero]

end Covers
end Canopy
end OAI.NumberTheory.Langlands.GaloisReciprocity.Glimmer
