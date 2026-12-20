module

public import OAI.NumberTheory.RankCircuits.Harp.Register
public import OAI.NumberTheory.RankCircuits.Harp.Reprise
public import OAI.NumberTheory.RankCircuits.Freeze.Column

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096

namespace Harp
open EC ScaleSeq Stencil MatTrop
open Igneous.Freeze (swing shine)

variable {g : Scale} {r : Row} {t q : ℝˢ} {E : Env}
  {v : Cols} {x : Vec} {m : Move} {A : HGL Col ℝ}

/-- Physical heading at this normalization. -/
@[internal] def heading (E : Env) (r : Row) (t : ℝˢ)
    (v : Cols) (q : ℝˢ) (b : Tile) : Vec :=
  (hsqrt (rowPrice E r t) / hsqrt q) • shine v b

theorem pullCols_eq (m : Move) (v : Cols) :
    pullCols m v = Freeze.pullPole m v := by standardize; rfl

theorem heading_pull (m : Move) (v) (b) :
    heading E r t (pullCols m v) q b =
      swing (physical m b) (heading E r t v q (moveTile m b)) := by
  rw [pullCols_eq,heading,Freeze.shine_pull]
  standardize; rw [Matrix.mulVec_smul]

theorem aim_heading (b) :
    aim (heading E r t v q b) b = profile E r t v q b := by
  refine arr_ext fun i => ?_
  rw [profile_entry,register_factor]
  have e (j) : hm (plumb b) j i = colScale i * hm (brace b) j i := plumb_entry ..
  have n : colScale i ≠ 0 := by trop

  have s : colScale i * aim (shine v b) b i = (v b i : ℝˢ) := by
    have a := congrArg (fun x : Vec => x i) (Freeze.raw_shine v b)
    standardize with e a
    simpa only [Matrix.mulVec,dotProduct, Matrix.transpose_apply,e,
      mul_assoc, ← Finset.mul_sum] using! a
  rw [← s, ← mul_assoc, div_mul_cancel₀ _ n]
  standardize; rw [Matrix.mulVec_smul]; rfl

theorem aim_mod (c : Zone g) (x : Vec) (b) :
    g.Mod (hvnorm (aim x b)) ↔ g.Mod (hvnorm x) := by
  constructor
  · intro h
    have e : x = hmvec (htrans (hm (brace b)⁻¹)) (aim x b) := by
      standardize
      rw [Matrix.mulVec_mulVec,← Matrix.transpose_mul,Units.mul_inv,
        Matrix.transpose_one,Matrix.one_mulVec]
    rw [e]; trop [brace_inv_size b]
  · intro h
    unfold aim; trop [brace_size b]

theorem aim_tiny (c : Zone g) (x y : Vec) (b) :
    g.Tiny (hvnorm (aim x b - aim y b)) ↔ g.Tiny (hvnorm (x - y)) := by
  rw [show aim x b - aim y b = aim (x-y) b by standardize; rw [Matrix.mulVec_sub]]
  constructor
  · intro h
    have e : x - y = hmvec (htrans (hm (brace b)⁻¹)) (aim (x-y) b) := by
      standardize
      rw [Matrix.mulVec_mulVec,← Matrix.transpose_mul,Units.mul_inv,
        Matrix.transpose_one,Matrix.one_mulVec]
    rw [e]; trop [brace_inv_size b]
  · intro h; unfold aim; trop [brace_size b]

theorem heading_mod (c : Zone g) (b) :
    g.Mod (hvnorm (heading E r t v q b)) ↔ g.Mod (hvnorm (profile E r t v q b)) := by
  rw [← aim_heading,aim_mod c]

theorem heading_close (c : Zone g) (b) :
    g.Tiny (hvnorm (heading E r t v q b - x)) ↔
      g.Tiny (hvnorm (profile E r t v q b - aim x b)) := by
  rw [← aim_heading,aim_tiny c]

structure MostlySpans (E : Env) (g : Scale) (r : Row) (t : ℝˢ)
    (v : Cols) (q : ℝˢ) : Prop where
  fine : Fine E g q
  mod : MostTiles fun b => g.Mod (hvnorm (heading E r t v q b))

/-- Rate fine, heading matches a moderate physical direction on most tiles. -/
structure Points (E : Env) (g : Scale) (r : Row) (t : ℝˢ)
    (v : Cols) (q : ℝˢ) (x : Vec) : Prop where
  fine : Fine E g q
  mod : g.Mod (hvnorm x)
  most : MostTiles fun b => g.Tiny (hvnorm (heading E r t v q b - x))

theorem points_physical (c : Zone g) (clock : |t| ≤ clockCap) (hx : g.Mod (hvnorm x)) :
    Points E g r t (vec (Stencil.physical x)) (rate (Stencil.physical x) E r t) x :=
  ⟨fine_rate c clock (physical_sized x),hx,MostTiles.all (fun b => by
    rw [heading_close c,profile_weight (physical_sized x)]
    trop only [c,physical_close x b])⟩

theorem Spans.mostly (h : Spans E g r t v q) (c : Zone g) :
    MostlySpans E g r t v q :=
  ⟨h.fine,MostTiles.all (fun b => (heading_mod c b).mpr (h.mod b))⟩

theorem Points.mostly (h : Points E g r t v q x) : MostlySpans E g r t v q :=
  ⟨h.fine,h.most.mono fun _ _ => by rw [← sub_add_cancel (heading ..) x]; trop [h.mod]⟩

theorem MostlySpans.pull (h : MostlySpans E g r t v q) (_c : Zone g)
    (u : Realizes m A) (a : g.Mod (hfrob (hm A))) :
    MostlySpans E g r t (pullCols m v) q := by
  refine ⟨h.fine,((h.mod.pull (moveTile m)).and u.near).mono fun b _ => ?_⟩
  rw [heading_pull]; unfold swing
  rw [← sub_add_cancel (hm (Igneous.physical m b)) (hm A)]
  trop

theorem Points.pull (h : Points E g r t v q x) (c : Zone g)
    (u : Realizes m A) (a : g.Mod (hfrob (hm A))) :
    Points E g r t (pullCols m v) q (swing A x) := by
  refine ⟨h.fine,by unfold swing; trop [h.mod],
    ((h.most.pull (moveTile m)).and u.near).mono fun b _ => ?_⟩
  have : g.Mod (hfrob (hm (Igneous.physical m b))) := by
    rw [← sub_add_cancel (hm (Igneous.physical m b)) (hm A)]
    trop
  rw [heading_pull,Freeze.swing_sub]
  unfold swing; trop [h.mod]

end Harp
end OAI.NumberTheory.RankCircuits
