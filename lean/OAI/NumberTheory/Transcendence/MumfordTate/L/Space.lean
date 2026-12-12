module

public import OAI.NumberTheory.Transcendence.Curves.Punctured
public import OAI.NumberTheory.Transcendence.Curves.Cover.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Data.Matrix.Block
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.FieldTheory.Separable

/-!
# Measurement core interface (paper 1, §§M and L)

We isolate the linear data for the archimedean stations and raw cusp germs.
It will be accompanied by markings on finite covers, separately specified.
This data is for proving the headlines of paper 1; not intended to state a
measurement characterization or to be a full notion of measured space.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L

open Curves
open Matrix
open Path.Homotopic.Quotient

open Polynomial in
/-- Punctured line with a small positive rational anchor `a` near the cusp 0.
The choice of scale in `shape` anticipates uniform denominator bounds at every
finite place; `sep` has its ordinary algebraic meaning, not a metric bound. -/
structure Base where
  line : Line ℚ
  sep : line.d.Separable
  shape : ∃ Q : ℤ[X], Q.coeff 0 = 1 ∧ line.d = X * Q.map (algebraMap ℤ ℚ)
  card : 2 ≤ (line.poles (algebraMap ℚ ℂ)).card
  a : ℚ
  pos : 0 < a
  small : 10 * a ≤ 1
  clear : ∀ z ∈ line.poles (algebraMap ℚ ℂ), z ≠ 0 → 10 * (a:ℝ) < ‖z‖

namespace Base

variable (B : Base)

/-- Finite punctures. -/
abbrev poles : Finset ℂ := B.line.poles (algebraMap ℚ ℂ)

/-- The analytic punctured plane. -/
abbrev plane : Set ℂ := U B.poles

lemma pos_real : 0 < (B.a:ℝ) := by exact_mod_cast B.pos

lemma norm_a : ‖(B.a:ℂ)‖ = (B.a:ℝ) := by
  simp [abs_of_pos B.pos_real]

lemma zero_mem : (0:ℂ) ∈ B.poles := by
  obtain ⟨Q, -, hd⟩ := B.shape
  rw [poles, B.line.mem_poles, hd, Polynomial.eval₂_mul, Polynomial.eval₂_X, zero_mul]

lemma ne_zero (z : B.plane) : (z:ℂ) ≠ 0 :=
  fun h => z.prop (h.symm ▸ B.zero_mem)

lemma mem_plane {z : ℂ} (hz : z ≠ 0) (hz' : ‖z‖ ≤ 10 * (B.a:ℝ)) :
    z ∈ B.plane :=
  fun h => (B.clear z h hz).not_ge hz'

/-- Reference Betti fiber is at this point. -/
abbrev anchor : B.plane :=
  ⟨B.a, B.mem_plane (by exact_mod_cast B.pos.ne') (by rw [B.norm_a]; linarith [B.pos_real])⟩

/-- Loops at the reference point. -/
abbrev Loop := πpath B.anchor B.anchor

/-- The path lies inside a punctured cusp disk. -/
def InCusp {x y : B.plane} (p : Path x y) : Prop :=
  ∀ t, ‖(p t : ℂ)‖ < 2 * (B.a:ℝ)

end Base

/-- Path-chart data and row reader in the supplied lattice bases. -/
structure FlatData (T F : Type) [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
    extends Base where
  /-- Monodromy on E = F ⊕ T, bottom F then top T. -/
  M : toBase.Loop → GL (F ⊕ T) ℤ
  /-- Reader row. -/
  R : F ⊕ T → ℤ
  /-- Writer column in bottom coordinates. -/
  W : F → ℂ

variable {T F : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]

namespace FlatData
variable (C : FlatData T F)

/-- Extension of scalars of the monodromy. -/
abbrev MC (p : C.Loop) : GL (F ⊕ T) ℂ :=
  GeneralLinearGroup.map (algebraMap ℤ ℂ) (C.M p)

/-- Transported station reader covector along a loop. -/
def readRow (p : C.Loop) : F ⊕ T → ℤ := C.R ᵥ* (C.M p)⁻¹.val

/-- Extension of scalars of the transported reader row. -/
def readC (p : C.Loop) : F ⊕ T → ℂ := fun i => ↑(C.readRow p i)

/-- Transported station writer column along a loop. -/
def writeCol (p : C.Loop) : F → ℂ :=
  (C.MC p).val.toBlocks₁₁ *ᵥ C.W

end FlatData

/-- `PSDenom` means a denominator bound for the entire series, not
per-coefficient bounded exponential growth. -/
def PSDenom (s : PowerSeries ℚ) : Prop :=
  ∃ d : ℕ, d ≠ 0 ∧ ∀ j, IsIntegral ℤ ((d:ℚ) * PowerSeries.coeff j s)

/--
Measurement core, common to many tests and levels. Only the parts of measured data
needed by stations are stored: for example, no Gauss–Manin connection matrix,
p-adic quotient periods, or primitivity condition on the reader is needed here.
-/
structure Core (T F : Type) [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
    extends FlatData T F where
  reader_ne : ∃ i : F, R (.inl i) ≠ 0
  reader_span : Submodule.span ℂ (Set.range toFlatData.readC) = ⊤
  writer_span : Submodule.span ℂ (Set.range toFlatData.writeCol) = ⊤
  P : GL T ℂ
  /-- Betti (flat) to dR (raw) pathwise chart. -/
  A : {x : toFlatData.plane} → πpath toFlatData.anchor x → GL (F ⊕ T) ℂ
  A_mon (p : toFlatData.Loop) {x} (q : πpath toFlatData.anchor x) :
    A (p.trans q) = A q * toFlatData.MC p
  A₂₁ {x} (p : πpath toFlatData.anchor x) : (A p).val.toBlocks₂₁ = 0
  A₂₂ {x} (p : πpath toFlatData.anchor x) : (A p).val.toBlocks₂₂ = P.val
  A_analytic {x} (p : πpath toFlatData.anchor x) (i j) :
    AnalyticAt ℂ (fun y => (A (p.trans (direct x (toU _ y)))).val i j) (x : ℂ)
  rd : F ⊕ T → PowerSeries ℚ
  wd : F → PowerSeries ℚ
  rd_denom (i) : PSDenom (rd i)
  wd_denom (i) : PSDenom (wd i)
  matches_cusp : ∃ δ : ℝ, 0 < δ ∧
    ∀ (x : toFlatData.plane), ‖(x:ℂ)‖ < δ →
    ∀ p : Path toFlatData.anchor x, toFlatData.InCusp p →
      (∀ i, HasSum (fun j => ((PowerSeries.coeff j (rd i):ℚ) : ℂ) * (x:ℂ)^j)
        (((fun i => (R i : ℂ)) ᵥ* (A (mk p))⁻¹.val) i)) ∧
      (∀ i, HasSum (fun j => ((PowerSeries.coeff j (wd i):ℚ) : ℂ) * (x:ℂ)^j)
        (((A (mk p)).val.toBlocks₁₁ *ᵥ W) i))

end OAI.NumberTheory.Transcendence.MumfordTate.L
