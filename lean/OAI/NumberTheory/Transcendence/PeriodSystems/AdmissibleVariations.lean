module

public import OAI.NumberTheory.Transcendence.PeriodSystems.MarkedPairFamily
public import OAI.NumberTheory.Transcendence.IteratedPeriods.BoundaryDiskTests
public import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSDefs
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization.Graphs
public import OAI.NumberTheory.Transcendence.Geo.An.Plots

/-!
# Admissible Hodge variations on marked bases

Test a variation on holomorphic plots and on punctured disks in every
smooth base change. Its weight-graded polarizations are invariant under
change of marking, and its relative monodromy filtrations are rational.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodSystems

open _root_.AlgebraicGeometry CategoryTheory Analytic Groups Matrix Filter
open scoped Topology Matrix.Norms.Elementwise
open IteratedPeriods IteratedPeriods.Monodromy IteratedPeriods.BoundaryDisk

variable {W : MarkedBase}

/-- Test disk (germ) in a visitor. It extends as a holomorphic
germ in the target of the
specified open immersion (no need/premise of
properness; includes compactifications). -/
structure SmoothBaseChange.PuncturedDisk (L : SmoothBaseChange W) where
  γ : ℂ → L.Points
  Y : SchFT L.field
  j : L.source ⟶ Y
  openImm : IsOpenImmersion j.hom
  extendsAtZero : ∃ g : ℂ → Y.pt (Sp.pt L.embedding), HolAt g 0 ∧
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), j.pt (γ z) = g z

variable {n : Type} [DecidableEq n] [Fintype n]

/-- The Hodge filtration extends on each unipotent cover of the punctured
disk, and the relative monodromy filtration is defined over `ℚ`. -/
structure AdmissiblePuncture (T : Matrix n n ℂ) (U : Fil n) (F : ℂ → Fil n) : Prop where
  quasi : IsQuasiUnipotent T
  nil : IsNilpotent (logarithm T)
  exp (d : ℕ) : IsUnipotentCover T d → NormedSpace.exp ((d : ℂ) • logarithm T) = T ^ d
  relative : ∃ M : Fil n,
    (Monotone M ∧ (∃ i, M i = ⊥) ∧ (∃ i, M i = ⊤)) ∧
    (∀ i, DefinedOver ℚ (SetLike.coe (M i))) ∧
    IsRelativeFiltration (logarithm T) U M
  extendF (d : ℕ) : IsUnipotentCover T d → ∃ G : Fil n,
    (Antitone G ∧ (∃ i, G i = ⊥) ∧ (∃ i, G i = ⊤)) ∧
    HasLimitHodgeFiltration (logarithm T) U F d G

theorem AdmissibleBoundary.toAdmissiblePuncture {T : Matrix n n ℂ} {U : Fil n} {F : ℂ → Fil n}
    (h : AdmissibleBoundary T U F) : AdmissiblePuncture T U F := by
  obtain ⟨M, r, e⟩ := h.boundary
  exact ⟨h.quasi, h.nil, h.exp,
    ⟨_, ⟨M.opposed.monoW, M.opposed.botW, M.opposed.topW⟩, M.defined_W, r⟩,
    fun d hd => ⟨_, ⟨M.opposed.antiF, M.opposed.botF, M.opposed.topF⟩, e d hd⟩⟩

variable (m : W.Cover → MHS n)
  (shift : ∀ s t, W.coveringPoint s = W.coveringPoint t → GL n ℂ)

/-- Disk tests at infinity (even on smooth pullbacks). Require a
lift to marked points on the log cover, and at it the boundary
condition. -/
def HasAdmissibleBoundary : Prop :=
  ∀ (L : SmoothBaseChange W) (D : L.PuncturedDisk), ∃ (a : ℂ → W.Cover) (T : GL n ℂ),
    (∀ᶠ z in highIm, ContinuousAt a z ∧ W.coveringPoint (a z) = L.pointsMap (D.γ (diskParameter z))) ∧
    (∀ᶠ z in highIm, ∃ e, shift (a z) (a (z+1)) e = T) ∧
    ∀ t, AdmissiblePuncture T.val (m t).W (fun z => (m (a z)).F)

/-- The Hodge filtration is Griffiths horizontal on each lifted
holomorphic plot. -/
def IsGriffithsHorizontal : Prop :=
  ∀ (r : ℕ) (a : (Fin r → ℂ) → W.Cover) (x),
    (∀ᶠ y in 𝓝 x, ContinuousAt a y) →
    HolAt (W.coveringPoint ∘ a) x →
    MumfordTate.H.VHS.Horizontal (fun y => (m (a y)).F) x

/-- Graded polarizations by fixed rational matrices; define forms
on the weight gradeds, invariant under the shifts. -/
def HasGradedPolarizations : Prop :=
  ∀ i, ∃ b : Matrix n n ℚ,
    let B := b.map (algebraMap ℚ ℂ)
    (∀ t, PeriodRelations.Adelic.Polarization.Form i ((m t).W (i-1)) ((m t).W i) (m t).action B) ∧
    ∀ s t e, ∀ x ∈ (m s).W i, ∀ y ∈ (m s).W i,
      (shift s t e).val *ᵥ x ⬝ᵥ B *ᵥ ((shift s t e).val *ᵥ y) =
        x ⬝ᵥ B *ᵥ y

/-- Admissible variation with polarizable weight gradeds. -/
structure IsAdmissibleVariation : Prop where
  preservesHodge (s t : W.Cover) (e : W.coveringPoint s = W.coveringPoint t) :
    (m s).IsHom (m t) (shift s t e).val
  weight (s t : W.Cover) : (m s).W = (m t).W
  rank (i p : ℤ) (s t : W.Cover) :
    Module.finrank ℂ ↥((m s).W i ⊓ (m s).F p) =
      Module.finrank ℂ ↥((m t).W i ⊓ (m t).F p)
  interior : IsGriffithsHorizontal m
  polar : HasGradedPolarizations m shift
  boundary : HasAdmissibleBoundary m shift

end OAI.NumberTheory.Transcendence.PeriodSystems
