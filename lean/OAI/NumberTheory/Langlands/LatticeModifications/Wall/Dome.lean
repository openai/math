module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fan.Fan
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Active
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallScreen
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Param

/-!
# Domes

Public data of a peak geometry (`Dome`) for the collar comparison:
a vertical stage, aperture class and classical fee evaluations.
Not assuming any properties here. We specialize to well-formed
data realized by appropriate weighted projective models.

Single central profile (or joint), common order and actual tags,
already aligned. Give the label **setting** at this slope of alignment,
on which just the diagonal remarking group acts. At applications the
setting may already incorporate offset restrictions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open CategoryTheory AG

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}

/-- Classical reading parameters. No validity properties assumed. -/
structure Season (f : Fan S) (F : FieldOver R.toGround) where
  C : Scene S F
  t : unitBall F.K
  n : ℕ

variable {f : Fan S}

namespace Season
variable (e : Season f F)

def L := -Real.log ‖e.t‖
def radius := f.radius e.L

def start := e.n * e.radius
def finish := e.start + e.radius

def Fits (x y : e.C.Strings) : Prop := f.Link e.C e.start x y

def inband (s : ℝ) (x y : e.C.Strings) : Prop :=
  0 ≤ s ∧ s ≤ e.radius ∧ f.Link e.C (e.finish - s) x y

/-- Loss of contact duration on the collar, 0 by default unless fits. -/
def loss (x y : e.C.Strings) := sInf {s | e.inband s x y}

/-- Conditions on the season for reading a family with given parameters. -/
structure Active (T : Trait S) (N : Precision S) : Prop where
  nonzero : e.t ≠ 0
  small : ‖e.t‖ < 1
  tag : ∃ v, e.C.At (T.offset N e.t v)
  large : f.P ≤ e.n

variable {e} {T : Trait S} {N : Precision S}

lemma Active.L_pos (h : e.Active T N) : 0 < e.L :=
  neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr h.nonzero) h.small)

lemma Active.radius_pos (h : e.Active T N) : 0 < e.radius :=
  f.radius_pos h.L_pos

lemma Active.start_pos (h : e.Active T N) : 0 < e.start :=
  mul_pos (Nat.cast_pos.mpr (lt_of_lt_of_le f.P_pos h.large)) h.radius_pos

lemma Active.finish_pos (h : e.Active T N) : 0 < e.finish :=
  add_pos h.start_pos h.radius_pos

lemma inband.fits {x y : e.C.Strings} {s} (h : e.inband s x y) : e.Fits x y :=
  h.2.2.down (by rw [finish]; linarith [h.2.1])

lemma Fits.inband {x y : e.C.Strings} (h : e.Fits x y) (hr : 0 ≤ e.radius) :
    e.inband e.radius x y :=
  ⟨hr, le_rfl, by rw [finish, add_sub_cancel_right]; exact h⟩

lemma inband.bounds {x y : e.C.Strings} {s} (h : e.inband s x y) :
    e.loss x y ∈ Set.Icc 0 s :=
  ⟨le_csInf ⟨s,h⟩ (fun _ h => h.1), csInf_le ⟨0,fun _ h => h.1⟩ h⟩

end Season

/-- Farm parameter from the distinguished coordinate. -/
abbrev domeParam {O : Layer S} (M : Farm O) := M.param

/-- Geometry data for contact at the fan speeds. The class `xi` is scaled
such that aperture `j` refers to `j • xi`. Reading `read` intended on
`Fits`, and at seasons active for associated parameters. -/
structure Dome (D : Setting R) (f : Fan S) where
  O : Screen D S
  M : Farm O.toLayer
  xi : EPicR M.special.gd
  read {F : FieldOver R.toGround} (e : Season f F) (a : D.Stone)
    (x y : e.C.Strings) : VDivR M.param →ₗ[ℝ] ℝ

namespace Dome
variable {D : Setting R} (P : Dome D f)

abbrev Fees := VDivR P.M.param

end Dome

/-- A family of stages to be admitted for collar sampling.
Index a priori by central input parameters too. No axioms here. -/
class Roofs where
  excellent {R : Roster} {S : Shape R} {D : Setting R} {f : Fan S}
    (T : Trait S) (N : Precision S) (P : Dome D f) : Prop

/-- Among the admitted models (criterion itself part of a proof;
use only with the properties on `Roofs` in consumer APIs). -/
def Dome.Excellent [Roofs] {D : Setting R}
    (T : Trait S) (N : Precision S) (P : Dome D f) : Prop :=
  Roofs.excellent T N P

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
