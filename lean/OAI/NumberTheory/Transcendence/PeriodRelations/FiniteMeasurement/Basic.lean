module

public import OAI.NumberTheory.Transcendence.MumfordTate.L.Mark
public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix
public import OAI.NumberTheory.Transcendence.Torsion.Tate
public import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Finite measurement interface

Internal interface between geometric setup, polynomial orbit bound, and the
finite-level algorithm for Paper 3.

We need only étale and Betti data. Extension and flag-base conventions match
`MumfordTate.L` (bottom comes first). A single Galois-invariant beacon; writing uses
the bottom pairing. We don't need de Rham stations.

Most closely related: Proposition setup-measurement of the manuscript (an
ingredient; not targeting all its clauses). Patterned after old `MumfordTate.L.Mark`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations

open Curves Groups Matrix Path.Homotopic.Quotient
open scoped Polynomial LaurentSeries

namespace FiniteMeasurement

variable (K : IntermediateField ℚ ℂ)

/-- Measuring base over an embedded number field, as in `MumfordTate.L.Base`. -/
structure Base where
  line : Line K
  sep : line.d.Separable
  zero_mem : 0 ∈ line.poles (algebraMap K ℂ)
  coeff_one : line.d.coeff 1 = 1
  integral (i : ℕ) : IsIntegral ℤ (line.d.coeff i)
  card : 2 ≤ (line.poles (algebraMap K ℂ)).card
  a : ℚ
  pos : 0 < a
  small : 10 * a ≤ 1
  clear : ∀ z ∈ line.poles (algebraMap K ℂ), z ≠ 0 → 10 * (a:ℝ) < ‖z‖

namespace Base
variable {K} (D : Base K)

abbrev poles : Finset ℂ := D.line.poles (algebraMap K ℂ)
abbrev plane : Set ℂ := U D.poles

lemma pos_real : 0 < (D.a:ℝ) := by exact_mod_cast D.pos
lemma norm_a : ‖(D.a:ℂ)‖ = (D.a:ℝ) := by simp [abs_of_pos D.pos_real]
lemma ne_zero (z : D.plane) : (z:ℂ) ≠ 0 := fun h => z.prop (h.symm ▸ D.zero_mem)
lemma mem_plane {z : ℂ} (hz : z ≠ 0) (hz' : ‖z‖ ≤ 10 * (D.a:ℝ)) : z ∈ D.plane :=
  fun h => (D.clear z h hz).not_ge hz'

abbrev anchor : D.plane :=
  ⟨D.a, D.mem_plane (by exact_mod_cast D.pos.ne') (by rw [D.norm_a]; linarith [D.pos_real])⟩

abbrev Loop := πpath D.anchor D.anchor
def InCusp {x y : D.plane} (p : Path x y) : Prop :=
  ∀ t, ‖(p t : ℂ)‖ < 2 * (D.a:ℝ)

abbrev Fiber (A : Cover D.line) (z : D.plane) :=
  A.Fiber (algebraMap K ℂ) z

/-- Transport of sheets. -/
def Along {A : Cover D.line} {x y : D.plane} (p : Path x y)
    (s : D.Fiber A x) (s' : D.Fiber A y) : Prop :=
  ∃ q : Path s.val s'.val, ∀ t, A.z (q t) = (p t:ℂ)

end Base

variable {K} {I : Type} [DecidableEq I] [Fintype I]

/-- A finite cover implementing monodromy and Galois actions mod n. -/
structure Level (D : Base K) (μ : D.Loop → GL I ℤ)
    (ρ : GK K →* GL I ZHat) (n : ℕ) [NeZero n] where
  A : Cover D.line
  sheet : (I → ZMod n) ≃ D.Fiber A D.anchor
  mon (p : Path D.anchor D.anchor) (v : I → ZMod n) :
    D.Along p (sheet v) (sheet ((μ (mk p)).val.map (algebraMap ℤ (ZMod n)) *ᵥ v))
  gal (g : Gal(ℂ/ℚ)) (σ : GK K) (hg : galRes g = σ.val)
      (v : I → ZMod n) (f : A) :
    g ((sheet v).val f) = (sheet ((ρ σ).val.map (ZHat.mod n) *ᵥ v)).val f

namespace Level

variable {D : Base K} {μ : D.Loop → GL I ℤ} {ρ : GK K →* GL I ZHat} {n : ℕ} [NeZero n]

/-- At a distinguished sheet, a K-rational branch at zero with
bounded-denominator expansions. -/
structure Mark (l : Level D μ ρ n) (v : I → ZMod n) where
  series : l.A →ₐ[D.line.R] K⸨X⸩
  denom (f : l.A) : LaurentSeries.HasDenom (series f)
  cusp {x : D.plane} (p : Path D.anchor x) (hp : D.InCusp p)
      (s : D.Fiber l.A x) (hs : D.Along p (l.sheet v) s) (f : l.A) :
    HasSum (fun i : ℤ => (((series f).coeff i : K):ℂ) * (x:ℂ)^i) (s.val f)

end Level

abbrev Ind (b h : ℕ) := Fin h ⊕ Fin b

end FiniteMeasurement

open FiniteMeasurement

/-- Finite measurement data on a punctured line. -/
structure FiniteMeasurement (K : IntermediateField ℚ ℂ) (b h : ℕ) extends FiniteMeasurement.Base K where
  μ : toBase.Loop → GL (Ind b h) ℤ
  r : Ind b h → ℤ
  B : Matrix (Fin h) (Fin h) ℤ
  ρ : GK K →* GL (Ind b h) ZHat
  ρTop : GK K →* GL (Fin b) ZHat
  continuous : Continuous ρ
  continuous_top : Continuous ρTop
  μ_refl : μ (.refl _) = 1
  μ_trans (p q) : μ (trans p q) = μ q * μ p
  μ₂₁ (p) : (μ p).val.toBlocks₂₁ = 0
  μ₂₂ (p) : (μ p).val.toBlocks₂₂ = 1
  ρ₂₁ (σ) : (ρ σ).val.toBlocks₂₁ = 0
  ρ₂₂ (σ) : (ρ σ).val.toBlocks₂₂ = (ρTop σ).val
  B_det : B.det ≠ 0
  B_mon (p) : (μ p).val.toBlocks₁₁ * B * (μ p).val.toBlocks₁₁ᵀ = B
  B_gal (σ) :
    ∃ c : ZHatˣ, (ρ σ).val.toBlocks₁₁ * B.map (algebraMap ℤ ZHat) * (ρ σ).val.toBlocks₁₁ᵀ =
      (c : ZHat) • B.map (algebraMap ℤ ZHat)
  r_ne : ∃ i : Fin h, r (.inl i) ≠ 0
  r_span :
    Submodule.span ℚ (Set.range (fun p => fun i => ((r ᵥ* (μ p).val) i : ℚ))) = ⊤
  level (n : ℕ) [NeZero n] : Level toBase μ ρ n
  dual (n : ℕ) [NeZero n] : Level toBase (fun p => glDual (μ p)) (glDual.comp ρ) n
  mark (n : ℕ) [NeZero n] : (dual n).Mark (fun i => (r i : ZMod n))

namespace FiniteMeasurement

variable {K : IntermediateField ℚ ℂ} {b h : ℕ} {I : Type} [DecidableEq I] [Fintype I]

/-- A twist of a representation can be read off via fixed matrices. -/
def Reads (D : FiniteMeasurement K b h) (φ : GK K →* GL I ZHat)
    (ν : ℤ) (c : ℕ) (L : Matrix I (Fin b) ℤ) (R : Matrix (Fin b) I ℤ) : Prop :=
  0 < c ∧ ∀ σ, L.map (algebraMap ℤ ZHat) * (D.ρTop σ).val * R.map (algebraMap ℤ ZHat) =
    ((c : ZHat) * (cycHat σ.val ^ ν : ZHatˣ)) • (φ σ).val

end FiniteMeasurement

end OAI.NumberTheory.Transcendence.PeriodRelations
