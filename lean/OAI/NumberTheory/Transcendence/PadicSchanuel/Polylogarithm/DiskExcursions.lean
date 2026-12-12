module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.SheetLogarithms
public import OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Veronese
public import OAI.Analysis.Harmonic.CircleMeasure

/-!
# Polylogarithmic disk excursions and return labels

For two markings differing in one coordinate, a finite family of labels
records the possible boundary transports. A label has a horizontal disk of
flags centered near the second marking. Its boundary stays near the first
marking after the indicated integral transport, outside a small exceptional
set. The same labels apply in nearby markings with bounds on the lifted
logarithms and on the graded matrix entries.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm

open OAI.Analysis.Harmonic
open Matrix Metric Filter Topology OAI.NumberTheory.Transcendence.Schanuel

def EqOutside {Q : Type*} (i : Q) (x y : Q → ℂ) : Prop :=
  ∀ j, j ≠ i → x j = y j

lemma EqOutside.rfl {Q : Type*} (i : Q) (x : Q → ℂ) : EqOutside i x x := by
  intro; simp

namespace Shape

variable (s : Shape)

/-- Polynomial budget on code. -/
structure CodeBounds (c : s.Code) (J : ℝ) : Prop where
  size : (s.support c).card ≤ J
  letters : ∀ a ∈ s.support c, ∀ j, (a j : ℝ) ≤ J
  weights : ∀ o i a, |(↑((c o i).coeff a) : ℝ)| ≤ J

lemma CodeBounds.mono {s : Shape} {c : s.Code} {J J' : ℝ} (h : s.CodeBounds c J) (hj : J ≤ J') :
    s.CodeBounds c J' :=
  ⟨h.size.trans hj, fun a ha j => (h.letters a ha j).trans hj, fun o i a =>
    (h.weights o i a).trans hj⟩

/-- ComplexPoints endpoint at moderate height, letters safely in convergence zone. -/
structure AdmissibleEndpoint (c : s.Code) (H : ℝ) (x : s.Q → ℂ) : Prop where
  size : ∀ j, ‖x j‖ ≤ H / 100
  letters : ∀ a ∈ s.support c, ‖spin (dot a x)‖ ≤ 1/2

/-- Flag estimate: unipotent raising the grade; no maps from outputs
to inputs; and the same-block maps obey graded growth (cross-block
exponent can be higher). -/
structure GradedBounds (H : ℝ) (E : ℕ) (A : Matrix s.Wire s.Wire ℂ) : Prop where
  diag : ∀ j, A j j = 1
  raises {i j} : i ≠ j → A i j ≠ 0 → s.grade j < s.grade i
  bot : ∀ i j, A (.inr i) (.inl j) = 0
  bound : ∀ i j, ‖A i j‖ ≤ H ^ E
  same : ∀ i j, i.isLeft = j.isLeft →
    ‖A i j‖ ≤ (√√(Real.log H)) * H ^ (s.grade i - s.grade j)

structure GradedGLBounds (H : ℝ) (E : ℕ) (g : GL s.Wire ℂ) : Prop where
  val : s.GradedBounds H E g.val
  inv : s.GradedBounds H E g⁻¹.val

def Close (H : ℝ) (f g : GL s.Wire ℂ) : Prop :=
  ∀ i j, dist (f.val i j) (g.val i j) ≤ Real.exp (-H)

variable (c : s.Code) (i : s.Q) (N : ℕ)

/-- Boundary labels. Full integer shifts in normalized logs (on
different sheets for the logs of `sheetFactor`). Outside the good set
their values won't matter. -/
structure Label where
  good : Set Circle
  d : Circle → ℤ
  wind : Circle → s.Sheet c i (ZMod N) → ℤ
  loc : ∀ t ∈ good, ∀ᶠ u in 𝓝 t, u ∈ good ∧ d u = d t ∧ wind u = wind t

variable {s c i N}

lemma Label.open_good (L : s.Label c i N) : IsOpen L.good :=
  isOpen_iff_mem_nhds.mpr fun t ht => (L.loc t ht).mono fun _ h => h.1

/-- The jump read in a finite register. -/
def Label.jump [NeZero N] (L : s.Label c i N) (t : Circle) : GL s.Wire (ZMod N) :=
  s.G c i (fun p => (L.wind t p : ZMod N)) * s.trans (Pi.single i (L.d t : ZMod N))

lemma Label.mem_returns [NeZero N] (L : s.Label c i N) (t : Circle) :
    L.jump t ∈ s.returns c i (ZMod N) :=
  (s.returns c i (ZMod N)).mul_mem (s.G_mem_returns c i _) (s.trans_mem_returns c i _)

lemma Label.loc_jump [NeZero N] (L : s.Label c i N) (t : Circle) (ht : t ∈ L.good) :
    ∀ᶠ u in 𝓝 t, u ∈ L.good ∧ L.jump u = L.jump t := by
  filter_upwards [L.loc t ht] with u hu
  refine ⟨hu.1, ?_⟩
  simp only [Label.jump, hu.2.1, hu.2.2]

local notation "disk" => closedBall (0:ℂ) 1

/-- Flags disk conditions. -/
structure HorizontalFlagDisk [NeZero N] (H : ℝ) (E : ℕ) (x y : s.Q → ℂ) (L : s.Label c i N)
    (g : ℂ → GL s.Wire ℂ) : Prop where
  horiz : Interpolation.Horizontal (fun j => (s.grade j : ℤ)) (fun t => (g t).val)
  trims : ∀ t ∈ disk, s.GradedGLBounds H E (g t)
  start : s.Close H (g 0) (s.flag c y)
  exit : ∀ t ∈ L.good, ∃ Z : GL s.Wire ℂ, s.GradedGLBounds H E Z ∧ s.Close H Z (s.flag c x) ∧
    ∃ M : GL s.Wire ℤ,
      GeneralLinearGroup.map (Int.castRingHom _) M = L.jump t ∧
      g t = GeneralLinearGroup.map (Int.castRingHom ℂ) M * Z

structure HasHorizontalDisk [NeZero N] (ε H : ℝ) (E : ℕ) (x y : s.Q → ℂ) (L : s.Label c i N) : Prop where
  bad : circleMeasure.real L.goodᶜ ≤ ε
  runs : ∃ g, HorizontalFlagDisk H E x y L g

/-- Logs disk conditions. -/
structure SheetLogDisk [NeZero N] (H B : ℝ) (x y : s.Q → ℂ) (z : ℂ) (L : s.Label c i N)
    (ℓ : ℂ → s.Q → ℂ) (w : ℂ → s.Sheet c i (ZMod N) → ℂ) : Prop where
  log_ana : AnalyticOnNhd ℂ ℓ disk
  principalSheetLog_ana : AnalyticOnNhd ℂ w disk
  log_bound : ∀ t ∈ disk, ‖ℓ t‖ ≤ B
  principalSheetLog_bound : ∀ t ∈ disk, ‖w t‖ ≤ B
  along : ∀ t ∈ disk, EqOutside i (ℓ t) y
  sheetFactor : ∀ t ∈ disk, ∀ p, spin (w t p) = sheetFactor (dot p.1 (ℓ t)) p.2
  away : ∀ t ∈ disk, Real.exp (-5*H) ≤ dist (spin (ℓ t i)) (spin (x i))
  near : ∀ t ∈ L.good, dist (spin (ℓ t i)) (spin (x i)) ≤ Real.exp (-4*H)
  log_start : ℓ 0 = coordinateLog i y z
  principalSheetLog_start : ∀ p, w 0 p = principalSheetLog (dot p.1 (ℓ 0)) p.2
  log_exit : ∀ t ∈ L.good,
    ℓ t = coordinateLog i x (spin (ℓ t i)) + Pi.single i (L.d t : ℂ)
  principalSheetLog_exit : ∀ t ∈ L.good, ∀ p,
    w t p = principalSheetLog (dot p.1 (ℓ t)) p.2 + (L.wind t p : ℂ)

lemma SheetLogDisk.mono [NeZero N] {H B B' : ℝ} {x y : s.Q → ℂ} {z : ℂ} {L : s.Label c i N}
    {ℓ w} (h : SheetLogDisk H B x y z L ℓ w) (hb : B ≤ B') : SheetLogDisk H B' x y z L ℓ w :=
  { h with
    log_bound := fun t ht => (h.log_bound t ht).trans hb
    principalSheetLog_bound := fun t ht => (h.principalSheetLog_bound t ht).trans hb }

variable (s c i N)

/-- Endpoint marking gives convergence-zone logs with bounds on a tube. -/
structure Tube (H B : ℝ) (x : s.Q → ℂ) : Prop where
  away : Real.exp (-H) < ‖spin (x i)‖
  letters : ∀ z, dist z (spin (x i)) ≤ Real.exp (-H) →
    ∀ a ∈ s.support c, ‖spin (dot a (coordinateLog i x z))‖ < 1
  log_bound : ∀ z, dist z (spin (x i)) ≤ Real.exp (-H) → ‖coordinateLog i x z‖ ≤ B
  principalSheetLog_bound : ∀ z, dist z (spin (x i)) ≤ Real.exp (-H) →
    ∀ p : s.Sheet c i (ZMod N), ‖principalSheetLog (dot p.1 (coordinateLog i x z)) p.2‖ ≤ B

variable {s c i N}

lemma Tube.mono {H B B' : ℝ} {x} (h : s.Tube c i N H B x)
    (hb : B ≤ B') : s.Tube c i N H B' x :=
  { h with
    log_bound := fun z hz => (h.log_bound z hz).trans hb
    principalSheetLog_bound := fun z hz p => (h.principalSheetLog_bound z hz p).trans hb }

variable [NeZero N]

/-- ReturnLabels capability for frame calculation. Used at perturbed markings. -/
structure HasLogDisks (H B : ℝ) (menu : Finset (s.Label c i N)) (x y : s.Q → ℂ) : Prop where
  along : EqOutside i x y
  tube_left : s.Tube c i N H B x
  tube_right : s.Tube c i N H B y
  ask : ∀ z, dist z (spin (y i)) ≤ Real.exp (-2*H) →
    Real.exp (-3*H) ≤ dist z (spin (x i)) →
      ∃ L ∈ menu, ∃ ℓ w, SheetLogDisk H B x y z L ℓ w

lemma HasLogDisks.mono {H B B' : ℝ} {menu : Finset (s.Label c i N)} {x y : s.Q → ℂ}
    (h : HasLogDisks H B menu x y) (hb : B ≤ B') : HasLogDisks H B' menu x y := by
  refine ⟨h.along, h.tube_left.mono hb, h.tube_right.mono hb, ?_⟩
  intro z hz haway
  obtain ⟨L, hL, ℓ, w, ht⟩ := h.ask z hz haway
  exact ⟨L, hL, ℓ, w, ht.mono hb⟩

/-- Both menu capabilities at once. -/
structure ReturnLabels (ε H : ℝ) (E : ℕ) (menu : Finset (s.Label c i N)) (x y : s.Q → ℂ) :
    Prop where
  test : ∀ L ∈ menu, HasHorizontalDisk ε H E x y L
  fetch : ∃ B : ℝ, ∀ᶠ p in 𝓝 (x,y), EqOutside i p.1 p.2 → HasLogDisks H B menu p.1 p.2

end Shape

open Shape

/-- Both estimates uniform over capped codes. -/
structure DiskEstimates (s : Shape) (C E : ℕ) (ε H : ℝ) : Prop where
  port : ∀ {c : s.Code} {x}, s.CodeBounds c (H^C) → s.AdmissibleEndpoint c H x →
    s.GradedGLBounds H E (s.flag c x)
  menu : ∀ {c : s.Code} (i : s.Q) (N : ℕ) [NeZero N] {x y}, H^E ≤ (N:ℝ) →
    s.CodeBounds c (H^C) → s.AdmissibleEndpoint c H x → s.AdmissibleEndpoint c H y → EqOutside i x y →
      ∃ m : Finset (s.Label c i N), ReturnLabels ε H E m x y

/-- MarkedDisk contract (assembly node). -/
def MarkedDisk : Prop :=
  ∀ (s : Shape) (C : ℕ), ∃ E : ℕ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ H in atTop, DiskEstimates s C E ε H

end OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm
