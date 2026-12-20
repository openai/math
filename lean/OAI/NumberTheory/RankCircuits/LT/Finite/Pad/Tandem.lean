module

public import OAI.NumberTheory.RankCircuits.LT.Finite.Pad.Lift
public import OAI.NumberTheory.RankCircuits.LT.Finite.Pad.Test

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Pad

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {s : Finset Nat.Primes}

structure Tandem (t : Flight K L) (C : Carpet K s) (D : Carpet L s) where
  rod : Rod t
  down : Surface C
  up : Surface D
  warp : Links rod C.warp D.warp
  weft : Links rod C.weft D.weft
  scale : Bin.map s t.i down.u.val = up.u.val
  reserve : C.Clip (Bin.diag s (t.N rod.e) * down.u.val)

namespace Tandem
open Bin

variable {t : Flight K L} {C : Carpet K s} {D : Carpet L s}
    (P : Tandem t C D)

@[no_expose] def mapM (s : Finset Nat.Primes) (f : K →+* L) : Mat K s →+* Mat L s :=
  (Bin.map s f).mapMatrix

lemma mat_map (f : K →+* L) (g : GL2 (Bin K s)) :
    GL2.mat (GL2.map (Bin.map s f) g) = mapM s f (GL2.mat g) :=
  GL2.mat_map g _

lemma mapM_smul (f : K →+* L) (a : Bin K s) (x : Mat K s) :
    mapM s f (a • x) = Bin.map s f a • mapM s f x :=
  Matrix.map_smulₛₗ _ _ _ (fun _ => map_mul ..) _

@[fun_prop] lemma continuous_mapM (s : Finset Nat.Primes) (f : K →+* L) : Continuous (mapM s f) :=
  continuous_id.matrix_map (Bin.continuous_map s f)

lemma mapM_fix (x : Mat K s) : mapM s t.job (mapM s t.i x) = mapM s t.i x :=
  Matrix.ext fun _ _ => job_fix t _

lemma links (i j) : Links P.rod (C.cell i j) (D.cell i j) := by
  rw [Carpet.cell,Carpet.cell]
  split
  · exact P.weft
  · exact P.warp

@[no_expose] def spin (y : D.grid) : D.grid :=
  ⟨mapM s t.job y.val, (D.mem_grid _).mpr fun i j => (P.links i j).job_mem (D.entry y i j)⟩

lemma val_spin (y : D.grid) : (P.spin y).val = mapM s t.job y.val := by rfl

lemma spin_add (y z : D.grid) : P.spin (y+z) = P.spin y + P.spin z :=
  Subtype.ext (map_add (mapM s t.job) y.val z.val)

@[fun_prop] lemma continuous_spin : Continuous P.spin :=
  ((continuous_mapM s t.job).comp continuous_subtype_val).subtype_mk _

@[no_expose] def stitch (x : C.grid) : D.grid :=
  ⟨diag s P.rod.e • mapM s t.i x.val,
    (D.mem_grid _).mpr fun i j => (P.links i j).lift_mem (C.entry x i j)⟩

lemma val_stitch (x : C.grid) :
    (P.stitch x).val = diag s P.rod.e • mapM s t.i x.val := by rfl

lemma stitch_add (x z : C.grid) : P.stitch (x+z) = P.stitch x + P.stitch z :=
  Subtype.ext (by simp [val_stitch])

@[fun_prop] lemma continuous_stitch : Continuous P.stitch := by
  rw [continuous_induced_rng]
  simp only [Function.comp_def, val_stitch]
  exact (continuous_const (y := diag s P.rod.e)).smul ((continuous_mapM s t.i).comp continuous_subtype_val)

lemma cover (z : D.grid) : ∃ x y, P.stitch x + (P.spin y - y) = z := by
  choose x hx y hy e using fun i j => (P.links i j).cover (D.entry z i j)
  exact ⟨⟨Matrix.of x, (C.mem_grid _).mpr hx⟩,
    ⟨Matrix.of y, (D.mem_grid _).mpr hy⟩, Subtype.ext (Matrix.ext fun i j => e i j)⟩

lemma spin_surj : Function.Surjective P.spin := by
  intro y
  have h (j : ℕ) (k l) : ((P.spin^[j] y).val k l) = (map s t.job)^[j] (y.val k l) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← ih]; rfl
  refine ⟨P.spin^[t.d - 1] y, ?_⟩
  rw [← Function.iterate_succ_apply' P.spin, show (t.d-1).succ = t.d from Nat.sub_add_cancel t.prime.pos]
  apply Subtype.ext
  exact Matrix.ext fun i j => by rw [h,← deck_iterate,deck_d]

lemma scale_inv : map s t.i (P.down.u⁻¹).val = (P.up.u⁻¹).val :=
  congrArg (fun u : (Bin L s)ˣ => (u⁻¹).val) (show Units.map (map s t.i) P.down.u = P.up.u
    from Units.ext P.scale)

lemma scale_fixed : map s t.job P.up.u.val = P.up.u.val := by rw [← P.scale, job_fix]

lemma χ_stitch (x : C.grid) : P.up.χ (P.stitch x) = P.down.χ x := by
  change ψ ((P.up.u⁻¹).val * (diag s P.rod.e * map s t.i (x.val 0 1))) = _
  rw [← P.scale_inv, mul_left_comm, ← map_mul, ← ψ_trace t,
    trace_mul, P.rod.trace_one, one_mul]
  rfl

lemma χ_spin (y : D.grid) : P.up.χ (P.spin y) = P.up.χ y := by
  have e : map s t.job (P.up.u⁻¹).val = (P.up.u⁻¹).val := by rw [← P.scale_inv, job_fix]
  change ψ ((P.up.u⁻¹).val * map s t.job (y.val 0 1)) = _
  rw [← e, ← map_mul, ψ_job]
  rfl

lemma shift_fixed : GL2.map (map s t.job) P.up.shift = P.up.shift := by
  rw [Surface.shift,GL2.map_diagA,map_mul]
  rw [show Units.map (map s t.job) P.up.u = P.up.u from Units.ext P.scale_fixed]

lemma aim_spin (y : D.grid) :
    GL2.map (Ade.map t.job) (P.up.aim y) = P.up.aim (P.spin y) := by
  have h : GL2.map (map s t.job) (P.up.row y) = P.up.row (P.spin y) :=
    GL2.mat_injective (by
      rw [mat_map, Surface.mat_row, map_add, map_one, mapM_smul, P.scale_fixed,
        Surface.mat_row, val_spin])
  simp only [Surface.aim, Surface.chart, map_postG, map_mul, map_inv, P.shift_fixed, h]

lemma stable : P.up.W.push (GL2.map (Ade.map t.job)) = P.up.W := by
  ext f hf
  rw [Amp.push_apply _ (by fun_prop) hf, Surface.eval _ (by fun_prop), Surface.eval _ hf]
  conv =>
    rhs
    rw [← (Tilt.of_add P.spin_add).eval D.contract P.continuous_spin P.spin_surj (by fun_prop)]
  simp_rw [P.aim_spin, P.χ_spin]

end Tandem

end Pad

end OAI.NumberTheory.RankCircuits.LT
