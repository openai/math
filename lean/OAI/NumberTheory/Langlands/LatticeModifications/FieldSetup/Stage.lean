module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chassis
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Guild
public import OAI.NumberTheory.Langlands.AdeleRat
public import OAI.NumberTheory.Langlands.Offset
public import OAI.NumberTheory.Langlands.CubeChart.Coupled.Coupling
public import OAI.NumberTheory.Langlands.LatticeModifications.Style
public import Mathlib.Analysis.Matrix.Normed

/-!
# Columns and coordinates for the W scanner

We fix g matrix entries in real coordinates restricting to local Lie coordinates,
use them to speak about cubes, and take the scanner Haar factor from this chart.
The OK property says that the entries are suitable coordinates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Matrix MGL

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)

def Winf (g : MGL S.n (Adele F)) : GL S.Main ℝ :=
  GeneralLinearGroup.map Adele.real (S.W g)

/-- Right offset action on frames (by the inverse matrix). -/
def offsetW : Offset S.n F →* GL S.Main ℝ :=
  (GeneralLinearGroup.map Adele.real).comp (S.W.toMonoidHom.comp Offset.adel)

def move : ∀ b : Option S.clock.Aux, Offset S.n F →* GL (S.Idx b) ℝ
  | none => S.offsetW
  | some _ => 1

def g : ℕ := S.n ^ 2 * Module.finrank ℚ F - 1

lemma g_pos : 0 < S.g := by
  have : 2^2*1 ≤ S.n ^ 2 * Module.finrank ℚ F := by
    gcongr
    · exact S.hn
    · exact Module.finrank_pos
  unfold g
  omega

structure LieChoice where
  src : Fin S.g → S.Main
  dst : Fin S.g → S.Main
  atPt : (Fin S.g → ℝ) → Offset S.n F
  c : ℝ
  pos : 0 < c

open _root_.Topology Filter
open scoped Matrix.Norms.Operator

namespace LieChoice

variable {S} (a : LieChoice S)

def cubeChart : CubeChart (Offset S.n F) S.g where
  coord h i := ((S.offsetW h).val - 1) (a.dst i) (a.src i)
  atPt := a.atPt
  c := a.c
  pos := a.pos

structure OK : Prop where
  chart_ok : a.cubeChart.OK (Offset.Haar S.n F S.b)
  embedding : IsEmbedding S.offsetW
  bound : ∃ B > 0, ∀ᶠ h in 𝓝 1, ‖(S.offsetW h).val - 1‖ ≤ B * ‖a.cubeChart.coord h‖

end LieChoice

def LieChoice.requested {S : FieldSetup F} (a : S.LieChoice) : Prop :=
  S.eyes = some ⟨a.src, a.dst⟩

open Classical in
def lie : LieChoice S :=
  if k : ∃ a : LieChoice S, a.OK ∧ a.requested then k.choose
  else if h : ∃ a : LieChoice S, a.OK then h.choose
  else ⟨fun _ => Classical.ofNonempty, fun _ => Classical.ofNonempty, fun _ => 1, 1, one_pos⟩

abbrev chart := S.lie.cubeChart

abbrev chassis : Chassis S.clock where
  Ax := S.Idx
  g := S.g
  haar := S.chart.c
  haar_pos := S.chart.pos
  src := S.lie.src
  dst := S.lie.dst

lemma coord_apply (h) (i) :
    S.chart.coord h i =
      ((S.offsetW h).val - 1) (S.chassis.dst i) (S.chassis.src i) := rfl

abbrev OkLie : Prop := S.lie.OK

lemma okLie_of_exists (h : ∃ a : LieChoice S, a.OK) : S.OkLie := by
  by_cases k : ∃ a : LieChoice S, a.OK ∧ a.requested
  · rw [OkLie, lie, dite_eq_left k]
    exact k.choose_spec.1
  rw [OkLie, lie, dite_eq_right k, dite_eq_left h]
  exact h.choose_spec

lemma lie_requested (k : ∃ a : LieChoice S, a.OK ∧ a.requested) :
    S.lie.requested := by
  rw [lie, dite_eq_left k]
  exact k.choose_spec.2

/-- Requested warp. This permits independent choices of fixed chart in a
given chip. Mathematically: give a smooth change-of-variable germ and its
inverse, centered at zero; normalize derivative determinant to absolute
value 1 by adjusting scalar units on that chip. Extend forward map globally
continuously; only the germ matters for cubes. As formal input provide
OK and Coupled (local chart estimates, density, second-order error). -/
def styled : CubeStyle → CubeChart (Offset S.n F) S.g
  | none => S.chart
  | some p => { S.chart with
      coord := (p S.g).1 ∘ S.chart.coord
      atPt := S.chart.atPt ∘ (p S.g).2 }

def viewable (k : CubeStyle) : Prop :=
  (S.styled k).OK (Offset.Haar S.n F S.b) ∧ (S.styled k).Coupled S.chart

open Classical in
def tryStyle : CubeStyle → CubeStyle
  | none => none
  | some p => if S.viewable (some p) then some p else none

/-- Actually used chart (revert to basic one on invalid requests). Its
density is definitionally equal to that of the basic chart. -/
def chartAt (k : CubeStyle) : CubeChart (Offset S.n F) S.g :=
  { S.styled (S.tryStyle k) with
    c := S.chart.c
    pos := S.chart.pos }

lemma chartAt_none : S.chartAt none = S.chart := rfl

lemma chartAt_styled (k : CubeStyle) (h : S.viewable k) :
    S.chartAt k = S.styled k := by
  cases k with
  | none => rfl
  | some p =>
    rw [chartAt, tryStyle, ite_eq_left h]
    rfl

variable {S}

private lemma OkLie.viewed (h : S.OkLie) (k : CubeStyle) :
    (S.chartAt k).OK (Offset.Haar S.n F S.b) ∧ (S.chartAt k).Coupled S.chart := by
  have base : S.viewable none := ⟨h.chart_ok, .refl h.chart_ok.toLocal⟩
  by_cases q : S.viewable k
  · rw [S.chartAt_styled k q]
    exact q
  cases k with
  | none => exact base
  | some p =>
    rw [chartAt, tryStyle, ite_eq_right q]
    exact base

lemma OkLie.chartAt_ok (h : S.OkLie) (k : CubeStyle) :
    (S.chartAt k).OK (Offset.Haar S.n F S.b) :=
  (OkLie.viewed h k).1

lemma OkLie.coupled (h : S.OkLie) (k : CubeStyle) :
    (S.chartAt k).Coupled S.chart :=
  (OkLie.viewed h k).2

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
