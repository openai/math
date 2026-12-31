module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Run.DyeMatrix
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.PlainOps
public import OAI.NumberTheory.Langlands.HitsLift
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Scaled

/-!
# Algebra of coefficient evaluation

For the display-matrix algebra we only need a commutative extension
of the coefficient arrays together with evaluation. In particular there is
no assumption that their images commute with arbitrary digit operations,
or across sides.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open Matrix OpMat

variable {R : Type} [Ring R] {r : Run} {M : ℕ → Type}

structure Liquid (p : Postal r.kit M R) (b : Bool) where
  A : Type
  [commRing : CommRing A]
  base : r.Tincture M b →+* A
  ev : A →+* R
  compat (x) : ev (base x) = p.coeff b x

namespace Liquid

attribute [instance] commRing

variable {p : Postal r.kit M R} {b : Bool} (l : Liquid p b)

/-- Constant (time- and marker-independent) coefficients. -/
def dry : (r.P.sheet b).O →+* l.A := l.base.comp (r.constant M b)

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem dry_plain (Q : Matrix I I (r.P.sheet b).O) :
    Plain p.proj (l.ev.mapMatrix (l.dry.mapMatrix Q)) := by
  refine Plain.mk fun i j => ?_
  change p.proj (l.ev (l.base (fun _ _ => Q i j))) = l.ev (l.base (fun _ _ => Q i j))
  rw [l.compat]
  exact p.proj_coeff ..

theorem dry_V :
    IsUnit (l.ev.mapMatrix (l.dry.mapMatrix (r.P.sheet b).V)) :=
  (r.P.sheet b).lifted_V (l.ev.comp l.dry) (p.unit b)

theorem dry_J :
    IsUnit (l.ev.mapMatrix (l.dry.mapMatrix (r.P.sheet b).J)) :=
  (r.P.sheet b).lifted_J (l.ev.comp l.dry) (p.unit b)

def act (g : r.Face M) := l.base.mapMatrix (r.acting b g)

theorem act_mul (g h : r.Face M) : l.act (g*h) = l.act g * l.act h := by
  rw [act, Run.acting_mul, map_mul]; rfl

theorem act_unit (g : r.Face M) : IsUnit (l.act g) := (r.acting_unit b g).map _

def jump (k : r.C.Tags) := l.base.mapMatrix (r.hop M b k)

theorem jump_zero : l.jump 0 = proj (r.P.sheet b).co := by
  rw [jump, Run.hop_zero, Sheet.power, pow_zero, Matrix.mul_one, mapMatrix_proj, mapMatrix_proj]

theorem jump_early (k : Fin r.C.m) :
    l.jump k.castSucc = l.dry.mapMatrix ((r.P.sheet b).power k.val) := by
  rw [jump, Run.hop_early]; rfl

theorem jump_rank (hr : r.c.rank = true) (k : r.C.Tags) :
    l.jump k = l.dry.mapMatrix ((r.P.sheet b).power k.val) := by
  rw [jump, Run.hop_rank _ _ _ hr]; rfl

/-- Render an output matrix as a horizontal column. -/
def stroke (U : BoxMat r.C.d l.A) : Matrix r.C.Ax Unit R := flat (l.ev.mapMatrix U)

/-- The linear operation producing a stroke `U * act g` from pose
mask coordinates. -/
def mixer (U : BoxMat r.C.d l.A) : Matrix r.C.Ax r.C.Ax R :=
  onRow (l.ev.mapMatrix U) * l.ev.mapMatrix (l.dry.mapMatrix (r.P.sheet b).V)

variable (U V : BoxMat r.C.d l.A)

theorem stroke_mul : l.stroke (U * V) = onRow (l.ev.mapMatrix U) * l.stroke V := by
  rw [stroke, stroke, map_mul, flat_mul]

omit [Fintype I] [DecidableEq I] in
private theorem asCol_compat (x : I → r.Tincture M b) :
    (asCol x).map (l.ev.comp l.base) = asCol (p.coeff b ∘ x) :=
  Matrix.ext fun i _ => l.compat (x i)

theorem stroke_act (g : r.Face M) :
    l.stroke (l.act g) =
      l.ev.mapMatrix (l.dry.mapMatrix (r.P.sheet b).V) * p.motif (r.pose b g) := by
  change (flat (r.acting b g)).map (l.ev.comp l.base) = _
  rw [Run.acting_flat, Matrix.map_mul, asCol_compat]
  rfl

theorem stroke_mix (g : r.Face M) :
    l.stroke (U * l.act g) = l.mixer U * p.motif (r.pose b g) := by
  rw [stroke_mul, stroke_act, mixer, Matrix.mul_assoc]

theorem onset (g : r.Face M) :
    l.ev.mapMatrix (l.dry.mapMatrix (r.P.sheet b).J) * l.stroke (l.act g) =
      p.onsetCol g b := by
  have h := congrArg (fun x => x.map (l.ev.comp l.base)) (r.acting_onset b g)
  dsimp only at h
  rw [Matrix.map_mul, asCol_compat] at h
  exact h

theorem mixer_plain (h : Plain p.proj (l.ev.mapMatrix U)) :
    Plain p.proj (l.mixer U) :=
  h.onRow.mul (l.dry_plain _)

theorem mixer_unit (h : IsUnit (l.ev.mapMatrix U)) : IsUnit (l.mixer U) :=
  (h.map _).mul l.dry_V

theorem mixer_hits {Q : BoxMat r.C.d (r.P.sheet b).O} {s}
    (hQ : (r.P.sheet b).Fills Q s) (h : IsUnit (l.ev.mapMatrix U)) :
    Hits (l.mixer (l.dry.mapMatrix Q * U)) (pane s 1) := by
  have hits : Hits (l.ev.mapMatrix (l.dry.mapMatrix Q)) (proj s) :=
    (r.P.sheet b).lifted_fills (l.ev.comp l.dry) (p.unit b) hQ
  rw [pane_one, mixer, map_mul]
  exact ((hits.mul_unit h).rep _).mul_unit l.dry_V

theorem stroke_panel (s) (u : R) :
    pane s u * l.stroke U = sc _ u * l.stroke (proj s * U) :=
  pane_flat_map ..

theorem stroke_sum {ι : Type*} (s : Finset ι) (f : ι → BoxMat r.C.d l.A) :
    l.stroke (∑ i ∈ s, f i) = ∑ i ∈ s, l.stroke (f i) := by
  simp only [stroke, map_sum, flat_sum]

theorem stroke_smul (c : l.A) : l.stroke (c • U) = l.stroke U * knob (l.ev c) := by
  ext
  rw [mul_sc_apply]
  change l.ev (c * _) = l.ev _ * l.ev c
  rw [mul_comm, map_mul]

/-- A plain matrix evaluating to a two-sided unit, also after transpose. -/
structure Good : Prop where
  plain : Plain p.proj (l.ev.mapMatrix U)
  unit : IsUnit (l.ev.mapMatrix U)
  tr : IsUnit (l.ev.mapMatrix Uᵀ)

variable {l} in
theorem Good.tr_act {U} (h : l.Good U) (g : r.Face M) :
    IsUnit (l.ev.mapMatrix (U * l.act g))ᵀ := by
  have hu : IsUnit (l.act g)ᵀ := (isUnit_transpose _).mpr (l.act_unit g)
  change IsUnit (l.ev.mapMatrix (U * l.act g)ᵀ)
  rw [transpose_mul, map_mul]
  exact (hu.map _).mul h.tr

end Liquid

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
