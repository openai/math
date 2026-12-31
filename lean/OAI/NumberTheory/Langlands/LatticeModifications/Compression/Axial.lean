module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Gauges
public import OAI.NumberTheory.Langlands.ThermalMaps

/-!
# Measurements reduce to the individual axes

When there's a smooth axis, the smoothing is on a bit. That bit and that
axis participate; the other axes and remaining message letters have no
effect on the smoothing step distance.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN Lab

variable {ι : Type} [Fintype ι] {M : Lab finiteKit}
  (H : Geo finiteKit) {w : ℝ}


def Smooth.vertical (s : Smooth ι M) : Smooth Unit M :=
  ⟨(), s.scale, s.bit⟩

namespace Box
variable (b : Box ι) (T : ℝ)

lemma norm_thermal :
    dist (b.thermal H T) 0 ^ 2 = ∑ i, dist ((b i).thermal H T) 0 ^ 2 := by
  erw [thermal, ←tensPi_zero (Parts.fpi fun i => (b i).noise.lab), dist_tensPi]

lemma tile_thermal {I : Type*} (f : I → b.Noise) :
    tile f (b.thermal H T) = ∏ i, tile (fun j => f j i) ((b i).thermal H T) := by
  rw [thermal, tile_tensPi];rfl

def rest (i : ι) : Box {j // j ≠ i} := fun j => b j

open Classical

private def apart (i : ι) :
    Gate (b.noise.lab.prod M)
      (((b i).line.noise.lab.prod M).prod (b.rest i).noise.lab) where
  toEquiv :=
    let e := Equiv.piSplitAt i (fun j => (b j).Noise)
    {
      toFun z := (((fun _ => (e z.1).1), z.2), (e z.1).2)
      invFun z := (e.symm (z.1.1 (), z.2), z.1.2)
      left_inv z := by simp
      right_inv z := by simp; rfl
    }
  isMap' := trivial


private lemma apart_W (s : Smooth ι M) (n : ℤ) :
    push (b.apart s.axis) (b.W H (some s) T n) =
      (b s.axis).line.W H (some s.vertical) T n ⊗ₑ (b.rest s.axis).thermal H T := by
  have p := (b.diffused H (some s) T).map (isometry_push (b.apart s.axis))
  have q := ((b s.axis).line.diffused H (some s.vertical) T).map
    (Controller.Context.right _ ((b.rest s.axis).thermal H T)).isometry
  refine p.unique q (fun j => ?_) n
  change push (b.apart s.axis) _ = _ ⊗ₑ _
  rw [←tile_iff_push, tile_tens]
  erw [b.tile_Z H (some s) T j Prod.fst Prod.snd,
    (b s.axis).line.tile_Z H (some s.vertical) T j
      (fun z : b.Noise × M => fun _ => z.1 s.axis) Prod.snd]
  rw [tile_thermal, tile_thermal, tile_thermal, Fintype.prod_unique (fun _ : Unit => _),
    Fintype.prod_eq_mul_prod_subtype_ne _ s.axis, mul_right_comm]
  congr 1

  · have e v : b.kick (some s) v s.axis = (b s.axis).line.kick (some s.vertical) v () := by
      simp only [kick, step, Smooth.vertical, ite_true]
      rfl
    simp only [Pi.sub_apply, Pi.smul_apply, e]
    rfl
  · refine Finset.prod_congr rfl (fun i _ => ?_)
    simp only [Pi.sub_apply, Pi.smul_apply, kick, step, ite_eq_right i.prop, smul_zero, sub_zero]
    rfl

variable {s : Smooth ι M}

private lemma bit_split (fair : s.Fair) (i : ℤ) :
    push (((Gate.refl _).prod fair.piece.coord).trans (Gate.assoc ..).symm)
      (b.W H (some s) T i) =
      b.W H (some s.bare) T i ⊗ₑ 0 :=
  b.pull_W_pad H (some s.bare) T fair.piece.coord i

lemma dist_W_cell (fair : s.Fair) (i j : ℤ) :
    dist (b.W H (some s) T i) (b.W H (some s) T j) =
      dist ((b s.axis).line.W H (some (Calibration.smooth s.scale)) T i)
        ((b s.axis).line.W H (some (Calibration.smooth s.scale)) T j) := by
  rw [←dist_push (((Gate.refl _).prod fair.piece.coord).trans (Gate.assoc ..).symm),
    bit_split, bit_split, dist_tens_tens_right,
    ← dist_push (b.apart s.bare.axis), apart_W, apart_W, dist_tens_tens_right]
  rfl

lemma cadence_cell (fair : s.Fair) :
    b.cadence H (some s) T =
      (b s.axis).line.cadence H (some (Calibration.smooth s.scale)) T := by
  rw [cadence, b.dist_W_cell H T fair]
  rfl


lemma norm_state_plain :
    dist (b.state H (M:=M) none T) 0 ^ 2 = ∑ i, dist ((b i).thermal H T) 0 ^ 2 := by
  rw [←W_zero, W_none, dist_tens_zero_sq, dist_self, zero_pow (by decide), add_zero, norm_thermal]

lemma norm_state_cell {B : Type} (m : Msg ι B M) (hm : m.Valid) :
    dist (b.state H m.smooth T) 0 ^ 2 =
      ∑ i, dist ((b i).line.state H ((m.scale i).map Calibration.smooth) T) 0 ^ 2 := by
  have plain (c : Cell) :
      dist (c.line.state H (M:=Calibration.M) none T) 0 ^ 2 =
      dist (c.thermal H T) 0 ^ 2 := by rw [norm_state_plain, Fintype.sum_unique];rfl
  unfold Msg.scale
  cases e : m.smooth with
  | none =>
    simp only [Option.bind_none, Option.map_none, plain]
    exact norm_state_plain ..
  | some s =>
    have fair := hm.fair s e
    rw [Fintype.sum_eq_add_sum_subtype_ne _ s.axis,
      ← W_zero, ←dist_push_zero (((Gate.refl _).prod fair.piece.coord).trans (Gate.assoc ..).symm),
      bit_split, dist_tens_zero_sq, dist_self, zero_pow (by decide), add_zero,
      ←dist_push_zero (b.apart s.bare.axis), apart_W, dist_tens_zero_sq, norm_thermal, W_zero]
    simp only [Smooth.bare, Option.bind_some, ite_true, Option.map_some]
    refine congrArg₂ _ rfl ?_
    exact Finset.sum_congr rfl (fun i _ => by rw [ite_eq_right i.prop, Option.map_none, plain];rfl)


end Box

namespace Good

variable {H} (g : Good H w) (b : Box ι)
  {T : ℝ}
include g

lemma lon_gauge (u : Option (Smooth ι M)) (ht : 0 ≤ T) :
    lon (b.state H u T) =
      w * (b.logBins + ∑ i, Calibration.length H w (b i)) * T := by
  rw [g.state_lon b u ht, Box.lon_state, Box.thermal, lon_tensPi, mul_comm T]
  unfold Box.logBins Calibration.length Cell.w
  rw [Finset.sum_sub_distrib, add_sub_cancel, ← Finset.sum_div, mul_div_cancel₀ _ g.pos.ne']

lemma energy_gauge {B : Type} (m : Msg ι B M) (hm : m.Valid) (ht : 0 ≤ T) :
    dist (b.state H m.smooth T) 0 ^ 2 =
      w * (b.logBins + ∑ i, Calibration.energy H w (m.scale i) (b i)) * T ^ 2 := by
  have d := g.state_dist b m.smooth ht (le_refl 0)
  rw [(g.state_ray b m.smooth).2, sub_zero, abs_of_nonneg ht] at d
  rw [d, mul_pow, b.norm_state_cell H _ m hm, mul_comm]
  unfold Box.logBins Calibration.energy Cell.w
  rw [Finset.sum_sub_distrib, add_sub_cancel, ← Finset.sum_div, mul_div_cancel₀ _ g.pos.ne']


lemma cadence_gauge {s : Smooth ι M} (fair : s.Fair) (ht : 0 ≤ T) :
    b.cadence H (some s) T =
      Calibration.pace H w s.scale (b s.axis) * T * √w := by
  rw [Calibration.pace, mul_right_comm, div_mul_cancel₀ _ (Real.sqrt_pos.mpr g.pos).ne',
    ← b.cadence_cell H _ fair, Box.cadence, g.dist_W _ _ _ _ ht, Box.cadence]
  ring

end Good
end OAI.NumberTheory.Langlands.LatticeModifications.Compression
