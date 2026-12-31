module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Dew
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar.Echo
import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar.Scroll
import OAI.Probability.Langlands.Cov.Dual

/-!
# Exact frame covariance of echo increments

The pared-down price formula after scrolling a gate uses only
standard parts for transforming the frame.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Physics

open Noise Pitch EN Probability.Langlands.Cov _root_.Filter Fwd
open scoped Topology

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {s : Setup E K} {υ I ι : Type} [Fintype υ] [Fintype ι] [DecidableEq ι]

theorem temper_smul (b : Ori) (G : Frame ι) (P : Point ι) :
    temper b (star G • P) = sight G b • temper b P := by
  cases b with
  | low => rfl
  | high =>
    rw [temper, sight, temper, inv_smul_point]
    change star ((star G)⁻¹) • _ = _
    simp

namespace Calendar

open Stem

variable (c : Calendar s υ I) [Fact c.Valid] [Thermal] [Fuzz]
  (l : ι → ℕ) {κ m : Type} [Fintype κ] [Fintype m]
  (R : c.Keys κ) (b : Ori) (v : m → c.Mark κ)
  {x y : m → c.StemVec ι}

private theorem echo_scroll (e : m ↪ ι) (G : Frame ι)
    (hx : ∀ j, ev G (axis (e j)) = coast (x j)) (P Q : Point ι) :
    Tendsto (fun i =>
        c.knot l b (c.recipe R v) e (temper b (star G • P)) i -
        c.knot l b (c.recipe R v) e (temper b (star G • Q)) i) c.u
      (𝓝 ((c.echo l R b v x).busemann ((c.basin l b).pt P) ((c.basin l b).pt Q))) := by
  obtain ⟨U,hUG,hu⟩ := lift_sail e hx
  obtain ⟨f,hf⟩ := exists_cast (face U b)
  rw [(c.perform R b v (e := e) (x := x) (c.recipe_voices ..)
    (c.sees_cast hf) (by simpa using hu)).echo]
  rw [← hUG]
  simp only [temper_smul, ← shore_face]
  have := Script.scroll l b ⟨e,c.recipe R v,c.peekFrame f⟩ (Script.rep ..)
    rfl hf.tendsto (temper b P) (temper b Q)
  exact this


theorem echo_frame (F : Frame ι) (hx : c.Free x)
    (hy : ∀ j, ev (star F) (coast (x j)) = coast (y j)) (P Q : Point ι) :
    (c.echo l R b v x).busemann ((c.basin l b).pt (F • P)) ((c.basin l b).pt (F • Q)) =
      (c.echo l R b v y).busemann ((c.basin l b).pt P) ((c.basin l b).pt Q) := by
  have hd := hx.fintype_card_le_finrank
  rw [finrank_euclideanSpace] at hd
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hd
  obtain ⟨G,hg⟩ := exists_frame e hx
  refine tendsto_nhds_unique (c.echo_scroll l R b v e G hg _ _) ?_
  have hy' (j : m) : ev (star F * G) (axis (e j)) = coast (y j) := by
    rw [ev_mul, LinearMap.comp_apply, hg, ← hy]
    rfl
  simpa only [star_mul, star_star, mul_smul] using c.echo_scroll l R b v e _ hy' P Q

end OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar
