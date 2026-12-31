module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas.Acoustic
public import OAI.NumberTheory.Langlands.StageFrob
public import OAI.NumberTheory.Langlands.MotionArtin
public import Mathlib.GroupTheory.IndexNormal

/-!
# Good beats

We use a fixed system of arithmetic Frobenius lifts and the fixed
cofinite good predicate from a basic stage. It remains a valid good
predicate even at levels capturing larger books and more digits.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas

open Real
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

open _root_.Filter _root_.NumberField LieQuotient
open scoped Meridian

namespace Song

/-- Mask Galois field. -/
def border (S : Song K) : GField :=
  GField.fixed S.M.S (Subgroup.normal_of_index_eq_two S.M.index)

lemma u_border (S : Song K) : S.border.U = S.M.S := GField.U_fixed ..

lemma d_border (S : Song K) : S.border.d = 2 := by
  rw [← LField.index_U, S.u_border]
  exact S.M.index

lemma mem_border (S : Song K) (g : K) :
    GalCompact.artin K S.border g = 1 ↔ g ∈ S.H := by
  rw [GalCompact.artin_apply, GField.proj_eq_one, S.u_border]
  rfl

end Song

lemma Heard.border {S : Song K} {q} (hq : Heard S q) :
    artin K S.border ≤ q := by
  rw [le_iff, kernel_artin]
  exact fun g hg => (S.mem_border _).mpr (hq.mask hg)

variable [Stabilizers K]

def good (q : LieQuotient K) (p : Nat.Primes) : Prop :=
  q.Good p ∧ p.val ≠ 5

lemma good_many [PrimeDistribution K] (q : LieQuotient K) :
    ∀ᶠ p in cofinite, good q p :=
  q.eventually_good.and ((Subtype.val_injective).tendsto_cofinite.eventually
    (show ∀ᶠ n : ℕ in cofinite, n ≠ 5 by simp [Filter.eventually_cofinite]))

def Drums (h : Nat.Primes → K) : Prop :=
  ∀ p, ∃ x : PlacePt K, x.rational = FinPlace.ratEquiv.symm p ∧
    (Multiplicative.ofAdd (log p.val), h p) ∈ x.D

lemma conj_step {x : PlacePt K} {t : Multiplicative ℝ} {g : K}
    (h : (t, g) ∈ x.D) (k : K) :
    (t, k*g*k⁻¹) ∈ (((1, k) : TimeGroup K) • x).D := by
  let w : TimeGroup K := (1, k)
  change _ ∈ (w • x).D
  rw [PlacePt.mem_D, show (t, k*g*k⁻¹) = w * (t, g) * w⁻¹ from
    Prod.ext (by simp [w]) rfl, mul_smul, inv_smul_smul, mul_smul, (x.mem_D _).mp h]

namespace Drums

variable {h : Nat.Primes → K}

lemma pulse (hd : Drums h) (q : LieQuotient K)
    (p) (hp : good q p)
    (z : TimeGroup K) (ht : z.1.toAdd = log p.val)
    (hc : IsConj z.2 (h p)) :
    ∃ (x : PlacePt K) (v : FinPlace ℚ), x.rational = v ∧ v.p.val ≠ 5 ∧ z ∈ x.D := by
  obtain ⟨x, hx, e⟩ := hd p
  obtain ⟨k, hk⟩ := isConj_iff.mp hc.symm
  have ez : z = (Multiplicative.ofAdd (log p.val), k*h p*k⁻¹) := Prod.ext ht hk.symm
  rw [ez]
  refine ⟨_, _, (x.rational_smul _).trans hx, ?_, conj_step e k⟩
  simpa using hp.2

lemma stage (hd : Drums h) {q : LieQuotient K}
    {p} (hp : q.Good p) : IsConj (q.proj (h p)) (q.stageFrob p) := by
  obtain ⟨x, hx, e⟩ := hd p
  rw [← goodPrime.displacement_eq hp hx (k := h p) (by simpa using e)]
  exact (hp.isConj_stageFrob hx).symm

end Drums

namespace Heard

variable [PeriodRings] {S : Song K} {q : LieQuotient K} {p : Nat.Primes}

/-- Book character is trivial on compact displacements at time zero. -/
lemma vanish (hq : Heard S q) (hv : S.Valid)
    (hp : good q p) {x : PlacePt K} (hx : x.rational = FinPlace.ratEquiv.symm p)
    {g : K} (hg : (1, g) ∈ x.D) :
    ∃ h : GalCompact.gal K g ∈ S.M.S,
      ∀ (d : ℕ) (m : ℤ), |m| ≤ (d : ℤ) → S.M.b d m ⟨_, h⟩ = 1 := by
  have he := (good_iff.mp hp.1) x hx g hg
  let y : S.H := ⟨g, hq.mask he⟩
  refine ⟨y.property, fun d m hm => ?_⟩
  obtain ⟨a, ha, h⟩ := hv.admits.compare x _ hx (by simpa using hp.2)
    1 le_rfl y hg d m hm
  have : a = 1 := by
    apply GaussianInt.toComplex_injective
    rw [ha, hq.phase y he]
    simp
  rw [this, map_one] at h
  exact Units.ext h.symm

/-- Every book remains good. -/
lemma book (hq : Heard S q) (hv : S.Valid)
    {n : ℕ} (B : S.M.Book n)
    (hp : good q p) {x : PlacePt K} (hx : x.rational = FinPlace.ratEquiv.symm p)
    {g : K} (hg : (1, g) ∈ x.D) :
    B.rep (GalCompact.gal K g) = 1 := by
  have h (f : AbsGal ℚ) : ∃ h : f * GalCompact.gal K g * f⁻¹ ∈ S.M.S,
      ∀ (d : ℕ) (m : ℤ), |m| ≤ (d : ℤ) → S.M.b d m ⟨_, h⟩ = 1 := by
    obtain ⟨k, rfl⟩ := GalCompact.gal_surjective K f
    rw [← map_inv, ← map_mul, ← map_mul]
    exact hq.vanish hv hp ((x.rational_smul _).trans hx) (conj_step hg k)
  choose h1 h2 using h
  exact B.kernel _ h1 (fun d _ m hm f => h2 f d m hm)

/-- Enhanced stages via book levels. -/
lemma survives (hq : Heard S q) (hv : S.Valid)
    {n : ℕ} (B : S.M.Book n)
    (F : GField) (hF : ∀ σ, σ ∈ S.M.S → B.rep σ = 1 → F.proj σ = 1)
    (hp : good q p) : (q ⊔ artin K F).Good p := by
  rw [good_sup]
  refine ⟨hp.1, good_iff.mpr (fun x hx g hg => ?_)⟩
  rw [kernel_artin]
  obtain ⟨hm,-⟩ := hq.vanish hv hp hx hg
  exact hF _ hm (hq.book hv B hp hx hg)

end Heard
end OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas
