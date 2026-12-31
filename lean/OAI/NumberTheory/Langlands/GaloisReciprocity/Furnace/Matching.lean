module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Integrate
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.StarBatch
import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Reduction
import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.LensLaw.RightOps

/-!
# Integrating directional mismatch estimates
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace

open MeasureTheory.Langlands
open _root_.MeasureTheory Set

open ArithmeticIntersections
variable {K : Sky} {S : Static} {R : Arith} {k : Seat R K} {b : MountOp S R}
  {F : Surface K S} {D : Deck k b F} {A : Alphabet} {L X : Shape K}
  {x : (F.slot L).Cut A} {ε : ℝ}

theorem mismatch_adds (hs : F.SlotLaw) (hl : F.LensLaw)
    {d : Shot} {Y : Shape K} (hd : d.On X Y)
    (x : (F.slot L).Cut A) (u v : ℝ) :
    AddsTo (volume.restrict (Ioc u v))
      (fun t => 2 * direction d ((F.reply X x).ge t) ((F.reply Y x).ge t))
      (F.mismatch d X Y x u v) := by
  let U := (F.left d X Y).flag (F.reply X x)
  let V := (F.right d X Y).flag (F.reply Y x)
  refine ((adds_d1 u v U V).const_mul (d.area X Y)).congr fun t => ?_
  have h : rk (U.ge t) = rk (V.ge t) := by
    unfold U V Surface.reply
    rw [Beam.ge_flag, Beam.ge_flag, Beam.ge_flag, Beam.ge_flag,
      ← Beam.cut_comp, ← Beam.cut_comp, hs.lensReduction hl hd, lensReduction_right hs hl hd]
  unfold U V at h ⊢
  rw [Beam.ge_flag, Beam.ge_flag] at h ⊢
  rw [direction, hl.hit_flip, hl.hit_flip, Surface.hit, Surface.hit, Beam.cut_top, top_inf_eq]
  unfold rdist gap
  rw [h, inf_comm]
  ring

theorem Burn.matching [R.Coherent] (h : Burn D x ε)
    (hl : F.LensLaw) (hg : (D L.side).Gathers)
    {ι : Type} [Fintype ι] {d : ι → Shot} {Y : ι → Shape K}
    (hd : Shot.Star d X Y)
    (hr : X.Regular) (ha : L.Apart X)
    (hr' : ∀ i, (Y i).Regular) (ha' : ∀ i, L.Apart (Y i))
    {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u ≤ v) :
    ∑ i, F.mismatch (d i) X (Y i) x u v ≤ 2 * Surface.allowance L X ε (v-u) := by
  obtain ⟨_,_,_,hae,a,l⟩ := h.slices_crude hr ha hu hv huv
  refine le_trans ?_ (mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ) ≤ 2))
  refine (AddsTo.finsetSum _ (fun i _ =>
    mismatch_adds h.slot hl (hd.on i) x u v)).mono_ae (a.const_mul 2) (hae.mono fun t ht => ?_)
  dsimp only
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (ht.directed hg hd hr' ha') (by norm_num)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace
