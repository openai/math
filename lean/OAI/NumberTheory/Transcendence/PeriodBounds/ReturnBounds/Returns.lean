module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.SheetLifts
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.PrescribedLifts

/-!
# Returns on either sheet

One scale at a time, uniformly for all the corners
(geometric components Z') of specified field degree cost.
For a fine disk we assume the property from the remark on
prescribed lifts (only need the case of an affine
dominant generically finite map — not necessarily finite).
For a coarse disk, just Gaussian center, rational radius,
and the associated height bounds.

We don't require data on the other disk, on the path,
on the points being in specific neighborhoods, etc.

Credits as in ReturnBounds.Window.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

open MarkedSystems Filter

variable {σ : Type} [Fintype σ]

section Prescribed

variable {T : Type} [CommRing T]
variable (E : IntermediateField ℚ ℂ) [Algebra E T]

/-- Section over a disk. -/
structure OnDisk (disk : Set (σ → ℂ)) (coord : σ → T) where
  pt : (σ → ℂ) → T →ₐ[E] ℂ
  holo (a : T) : AnalyticOnNhd ℂ (fun z => pt z a) disk
  points (z) (hz : z ∈ disk) : pt z ∘ coord = z

def OnDisk.image {E : IntermediateField ℚ ℂ} [Algebra E T]
    {disk : Set (σ → ℂ)} {coord : σ → T} (s : OnDisk E disk coord) : Set (T →+* ℂ) :=
  (fun z => (s.pt z).toRingHom) '' disk

end Prescribed

/-- Prescribed lifts property with absolute height bound H and
relative mass numerator r. (r at least ρ/4 for the fine disk.) -/
def Prescribed (disk : Set (σ → ℂ)) (H r : ℝ) : Prop :=
  ∀ (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E], Complex.I ∈ E →
    ∀ (T : Type) [CommRing T] [IsDomain T] [Algebra E T] [Algebra.Smooth E T]
      (coord : σ → T), 0 < sheetDegree E coord →
      ∀ L : Finset (OnDisk E disk coord),
        ∃ s : Sample E T,
          1 + Arith.affineHeight (s.point ∘ coord) ≤ H ∧
          ∀ t ∈ L, r / sheetDegree E coord ≤
            ((s.packet (algebraMap E ℂ) t.image).ncard : ℝ) / Module.finrank E s.L

/-- Fine-disk property. We don't need an explicit lower bound on ρ. -/
def Fine (disk : Set (σ → ℂ)) (η K : ℝ) : Prop :=
  ∃ ρ ∈ Set.Ioc (0 : ℝ) 1, Prescribed disk (K^(1 - η) * ρ) (ρ/4)

/-- Price of the coarse-disk parameters. -/
structure Gaussian (q : ℝ) (center : σ → ℂ) (r : ℝ) : Prop where
  center_mem (j) : center j ∈ IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ)
  rational : ∃ c : ℚ, (c : ℝ) = r
  center_height (j) : Arith.height (center j) ≤ q
  radius_height : Arith.height (r : ℂ) ≤ q

variable {Z : Hall}

/-- Disk is a sheet for these coordinates. -/
def Disk.On (D : Disk Z σ) (coord : σ → Z.A) : Prop :=
  ∀ z ∈ D.ball, D.pt z ∘ coord = z

variable {ι : Type} {W : Hall}

/-- Coordinates of a closed embedding. -/
def Generates (W : Hall) (g : ι → W.A) : Prop :=
  Algebra.adjoin W.E (Set.range g) = ⊤

/-- Model of the geometric component with coordinate map. -/
def BaseComponent [Fintype ι] (g : ι → W.A) {idx : σ → ι} (e : Equations idx)
    (f : Hom Z W) : Prop :=
  Complex.I ∈ Z.E ∧ e.Face Z.E (f.ψ ∘ g)

/-- The integer scale k used in §4. -/
def decimate (K lam : ℝ) : ℝ := ↑⌈K ^ lam⌉₊

/-- Returns on a sheet, uniformly for any lift through a spreading
and any compatible component. For all corners and all disk sheets,
at all late scales. -/
def Returns : Prop :=
  ∀ (ι σ : Type) [Fintype ι] [Fintype σ] [Nonempty σ] (idx : σ → ι),
    ∀ (W : Hall) (g : ι → W.A), Generates W g →
    ∀ (H : Hall) (w : Hom H W), w.ψ.Etale →
    ∀ (τ : Type) [Fintype τ] (h : τ → H.A)
      (K : Stage) (η : ℝ), η ∈ Set.Ioo (0 : ℝ) 1 →
    ∀ lam ∈ Set.Ioo (1 - η) 1, ∀ α ∈ Set.Ioo ((1 - η)/lam) 1,
    ∀ q : ℕ → ℝ, K.Little q →
    ∃ q' : ℕ → ℝ, K.Little q' ∧
      ∀ᶠ n in atTop, ∀ (e : Equations idx), e.Bounded (q n) →
        ∀ (Z Y : Hall) (f : Hom Z W) (u : Hom Y H) (b : Hom Y Z),
          BaseComponent g e f → Corner w f u b →
          (Module.finrank ℚ Y.E : ℝ) ≤ q n →
          ∀ D : Disk Y σ, D.On (b.ψ ∘ f.ψ ∘ g ∘ idx) →
            (Fine D.ball η (K.k n) →
              Offers Y D.ball D.pt (u.ψ ∘ h) (FineCost (decimate (K.k n) lam) α)) ∧
            (Gaussian (q n) D.center D.r →
              Offers Y D.ball D.pt (u.ψ ∘ h) (CoarseCost (q' n)))

/-- Height bound on the fixed spreading, evaluated on arbitrary
algebraic points. -/
def UpperHeight : Prop :=
  ∀ (H W : Hall) (w : Hom H W), w.ψ.Etale →
    ∀ (ι : Type) [Fintype ι] (g : ι → W.A), Generates W g →
    ∀ (τ : Type) [Fintype τ] (h : τ → H.A),
      ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] (t : H.A →+* K),
        1 + Arith.affineHeight (t ∘ h) ≤ C * (1 + Arith.affineHeight (t ∘ w.ψ ∘ g))

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
