module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Refract
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Target
public import OAI.NumberTheory.Langlands.LocalWeil.UpperRam
public import OAI.NumberTheory.Langlands.Param.FiniteDefs

/-!
# Rational finite place for reading costs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
open LocalWeil
open scoped ComplexConjugate

abbrev WP (q : Nat.Primes) := LocalWeil ℚ_[q.val]

scoped instance (L : Type) [NontriviallyNormedField L] [LocalFld L] :
    MeasurableSpace (LocalWeil L) := borel _

scoped instance (L : Type) [NontriviallyNormedField L] [LocalFld L] :
    BorelSpace (LocalWeil L) := ⟨rfl⟩

def delay (q : Nat.Primes) (n : ℕ) : ℝ := n * Real.log q.val

/-- A q-localization of the compact group. -/
structure Port (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
    (q : Nat.Primes) where
  α : ClosureHom ℚ ℚ_[q.val]
  loc : WP q × SU2 →ₜ* K
  gal (w x) : GalCompact.gal K (loc (w, x)) = α.galMap (toGalois _ w)

variable {S : OpenSubgroup (AbsGal ℚ)} {K : Type} [Group K] [TopologicalSpace K]
  [GalCompact K] {q : Nat.Primes}

namespace Port

open MeasureTheory.Langlands Langlands

variable (L : Port K q)

/-- Place for a conjugated localization. -/
def place (u : K) : ClosureHom ℚ ℚ_[q.val] :=
  L.α.comp (ClosureHom.auto (GalCompact.gal K u)⁻¹)

lemma gal_place (u w x) :
    GalCompact.gal K (u * L.loc (w, x) * u⁻¹) =
      (L.place u).galMap (toGalois _ w) := by
  rw [map_mul, map_mul, map_inv, L.gal, place, ClosureHom.comp_galMap_apply,
    ClosureHom.auto_galMap_apply, inv_inv]

variable (s : Split S q.val)

/-- Conjugated localization on the mask. -/
def lift (s : Split S q.val) (u : K) : WP q × SU2 →ₜ* galMask K S :=
  let f : K →ₜ* K :=
    ⟨(MulAut.conj u).toMonoidHom, (continuous_const.mul continuous_id).mul continuous_const⟩
  (f.comp L.loc).codRestrict _ fun v =>
    (mem_galMask ..).mpr ((L.gal_place u v.1 v.2).symm ▸ s (L.place u) _)

lemma gal_lift (u w x) :
    galMask.gal K S (L.lift s u (w, x)) =
      s.loc (L.place u) (toGalois _ w) :=
  Subtype.ext (L.gal_place u w x)

variable (t : Target S q)

open Classical in
def event (w : WP q) (u : K) : ℝ :=
  if t.Hit (t.split.loc (L.place u) (toGalois _ w)) then 1 else 0

variable [MeasurableSpace K] [BorelSpace K]

def chance : ℝ :=
  ∫ i : WeilDegree.inertia (WP q), (∫ u, L.event t (Refract.scan t.n i) u ∂haarProb K)
    ∂haarProb _

/-- Fixed (positive) transmission factor at the target. -/
def gain : ℝ :=
  SU2.ratio (-delay q t.n) (t.l-1) * L.chance t

end Port

namespace ProbeData

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ} (d : ProbeData ι S)
    (P : d.I ⊕ d.J → Param (galMask K S))
    (L : Port K q)

/-- Local normalized full Weil trace. -/
def full (s : Split S q.val) (u : K) (w : WP q) (i : d.I ⊕ d.J) : ℂ :=
  ((P i).comp (L.lift s u)).weilPart.char w / d.size i

/-- Spectral shape requirements. A long string on the right, and constant
full traces on the target transition event. -/
structure Shape (t : Target S q) (z : d.I ⊕ d.J → ℂ) : Prop where
  short (i) : (P (.inl i)).dim ≤ t.l
  long (j u) : ∃ A : Param (WP q),
    (P (.inr j)).comp (L.lift t.split u) = A.sp (t.l-1)
  hit (u : K) (w : WP q) : WeilDegree.deg w = -(t.n : ℤ) →
    t.Hit (t.split.loc (L.place u) (toGalois _ w)) →
    d.full P L t.split u w = z

/-- Real palette signal. -/
def flash (t : Target S q) (z : d.I ⊕ d.J → ℂ) : ℝ :=
  (∑ i, ∑ j, d.spark t i j * (z (.inl i) * conj (z (.inr j)))).re

end ProbeData
end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
