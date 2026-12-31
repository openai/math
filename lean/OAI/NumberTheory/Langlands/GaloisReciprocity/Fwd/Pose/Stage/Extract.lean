module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage.Chart
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage.Visible
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage.Triple

/-! Pushing readings to seed. -/

noncomputable section

open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage

open ArithmeticIntersections
open scoped Ac
open Arith

variable (d : Stage)

open Tip

theorem test_of_push (m : d.M)
    {X Y : d.R.G} (f : Mor X Y) (P : Sb X) (mon : f.MonicOn P)
    (x y z : Meter (Sb Y) d.M)
    (X₀ Y₀ Z₀ : Set d.M → Sb X)
    (xe : ∀ F, f.push (X₀ F) = x.cell F)
    (ye : ∀ F, f.push (Y₀ F) = y.cell F)
    (ze : ∀ F, f.push (Z₀ F) = z.cell F)
    (yl : ∀ F, Y₀ F ≤ P)
    (zl : ∀ F, Z₀ F ≤ P)
    (split : ∀ {F G}, MeasurableSet F → MeasurableSet G →
      Meter.Binary (Z₀ G) (Z₀ Gᶜ) (Y₀ F))
    (enclose : ∀ {F G U}, MeasurableSet F → MeasurableSet G →
      IsOpen U → d.Encloses F G U → Y₀ F ⊓ Z₀ G ≤ X₀ (d.around m U)) :
    d.Test m x y z := by
  have a (F G) : y.cell F ⊓ z.cell G = f.push (Y₀ F ⊓ Z₀ G) := by
    rw [mon.push_inf (yl _) (zl _), ye, ze]
  constructor
  · intro F h G k
    rw [a,a,← Mor.push_sup,split h k,ye]
  · intro F G U h k u enc
    rw [a,← xe]
    exact f.push_mono (enclose h k u enc)

variable [WindowUp] [Weave] [d.Visible] [d.Stable]

abbrev readSmall (t s m) := d.reading m (d.slit t) (d.slit s)

open Classical in
def readSeed (t s : ℝ) (m : d.M) : Meter d.duo.Cut d.M :=
  if ts : d.Short t s then
    pack (d.readSmall t s m) d.packQ₂
      (by rw [d.reading_carrier m ts.near]; exact d.pack_monic₂ t s)
      (by rw [d.reading_carrier m ts.near]; exact d.pack_strip₂ t s)
  else Meter.const _ m

variable {t s r : ℝ}

theorem readSeed_cell (ts : d.Short t s) (m F) :
    (d.readSeed t s m).cell F = d.packQ₂.push ((d.readSmall t s m).cell F) := by
  rw [readSeed, dite_eq_left ts]
  rfl

theorem pair_seed (ts : d.Short t s) (m) :
    d.Test m ((d.tag t).push d.L₁) ((d.tag s).push d.L₂) (d.readSeed t s m) := by
  apply d.test_of_push m _ _ (d.pack_monic₂ t s) _ _ _
    (d.first (d.slit t) (d.slit s)) (d.second (d.slit t) (d.slit s)) (d.readSmall t s m).cell
  · intro F
    rw [first, Sb.push_tensor, d.pack_strip, Meter.cell_push, up_apply, tag_cell]
  · intro F
    rw [second, Sb.push_tensor, d.pack_strip, Meter.cell_push, back_apply, tag_cell]
  · exact fun F => (d.readSeed_cell ts m F).symm
  · exact fun F => Sb.tensor_mono le_rfl ((d.valid _).cell_le (d.Sfit _) _)
  · exact fun F => d.reading_le m ts.near F
  · exact d.knot_split m ts.near
  · exact d.knot m ts.near

theorem triple_seed (ts : d.Short t s) (tr : d.Short t r) (sr : d.Short s r) (m n) :
    d.Test n ((d.readSeed t s m).push d.L₁₂) ((d.readSeed t r m).push d.L₁₃)
      ((d.readSeed s r n).push d.L₂₃) := by
  apply d.test_of_push n _ _ (d.pack_monic₃ t s r) _ _ _
    (d.edge12 m (d.slit t) (d.slit s) (d.slit r))
    (d.edge13 m (d.slit t) (d.slit s) (d.slit r))
    (d.edge23 n (d.slit t) (d.slit s) (d.slit r))
  · intro F
    rw [edge12, extend_map, d.pack_strip, Tip.extend_top, Meter.cell_push, d.readSeed_cell ts]
  · intro F
    rw [edge13, extend_map, d.pack_strip, Tip.extend_top, Meter.cell_push, d.readSeed_cell tr]
  · intro F
    rw [edge23, Sb.push_tensor, d.pack_strip, Meter.cell_push, back_apply, d.readSeed_cell sr]
  · intro F
    exact (last.extend_mono d.stock (d.reading_le m tr.near F) le_rfl).trans
      (extend_last ..).le
  · exact fun F => Sb.tensor_mono le_rfl (d.reading_le n sr.near F)
  · exact d.edge_split m n ts.close tr.close sr.near
  · exact fun f g u => d.edge_enclosure m n ts.close tr.close sr.near f g u

public theorem exists_chart : Nonempty d.Chart := by
  refine ⟨d.readSeed, d.pair_seed, d.triple_seed, ?_, ?_⟩
  · intro t s ts m F f
    have h := (d.strong_reading m ts.near f).toHorizontal
    have q : d.pan.Integral d.seed d.packQ := d.integral _
    have w := h.push ((d.neutral _).tensor (d.neutral _)) (q.tensor q)
    apply (congrArg (d.Horizontal d.duo) ?_).mp w
    funext r
    rw [d.readSeed_cell (ts.shift r), shift_shift, shift_shift]
  · intro m F f
    have h : ContinuousOn (fun p : ℝ × ℝ => (d.readSmall p.1 p.2 m).cell F)
        {p | d.Short p.1 p.2} :=
      (d.continuousOn_reading m f).mono (fun _ ts => Short.near ts)
    exact (d.packQ₂.continuous_push.comp_continuousOn h).congr (fun _ ts =>
      d.readSeed_cell ts m F)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage
