module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Wick
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Lighting forces local equations to dissolve
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Scores
open Shadow PrimeSpectrum

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {V : Type} {P : Pool V}
  {d : Model k P} (s : Scores A d.R) {R : Type} [CommRing R] (φ : R →+* d.R)

/-- Access to a strict chart.

`reaches` is a mild fullness property. Even if `y` isn't accessible on the
chart, a division witnessed by `y` still has the expected geometric
consequence. For a chart of observables this will follow from centralizer
identities. -/
structure Access : Prop where
  strict (x) : s.Strict (φ x)
  reaches {x y z} : s.Strict y → φ x * y = φ z → y * φ x = φ z →
    basicOpen z ≤ basicOpen x

variable (U : Set G.Pt)

def Supplies (O : TopologicalSpace.Opens (PrimeSpectrum R)) : Prop :=
  ∀ p ∈ U, ∀ i, ∃ j h, Disjoint i j ∧ φ h ∈ d.onWord j ∧
    IsUnit (s.tan (A.inc p) (φ h)) ∧ basicOpen h ≤ O

def Cold (b : R) : Prop :=
  ∀ p ∉ U, ∃ ε : ℝ, 0 < ε ∧ (∀ᶠ q in 𝓝 p, ε ≤ s.depth (A.inc q) (φ b))

variable {s φ U} [Play d s] (a : Access s φ)
include a

theorem Cold.mul {x} (c : Cold s φ U x) (y : R) : Cold s φ U (x*y) := by
  intro p hp
  obtain ⟨e,pos,h⟩ := c p hp
  refine ⟨e,pos, h.mono fun q lt => ?_⟩
  rw [map_mul]
  exact (lt.trans (le_add_of_nonneg_right ((a.strict y).ok _))).trans
    (s.mul.depth _ (a.strict x).rat (a.strict y).rat)

private theorem fraction {x u b z : R} (unit : IsUnit (φ b)) (e : z*b = x*u) :
    ∃ y, s.rat y ∧ φ x * y = φ z ∧ y * φ x = φ z := by
  obtain ⟨j,ej⟩ := unit
  refine ⟨φ u * ↑(j⁻¹), s.mul.rat (a.strict u).rat
    ((s.unit j).rat (ej.symm ▸ (a.strict b).rat)), ?_, ?_⟩
  · rw [← mul_assoc, ← map_mul, ← e, map_mul, ← ej]
    simp
  · suffices φ u * ↑(j⁻¹) * φ x * ↑j = φ z * ↑j by
      simpa using congrArg (· * (↑(j⁻¹) : d.R)) this
    rw [mul_assoc, ej, ← map_mul, mul_comm x b, map_mul, ← mul_assoc, ← ej,
      Units.inv_mul_cancel_right, ej, ← map_mul, ← map_mul, mul_comm u, e]

private theorem unit_pow {p h} (e : IsUnit (s.tan p (φ h))) (n : ℕ) :
    IsUnit (s.tan p (φ (h ^ n))) := by
  induction n with
  | zero => simp
  | succ _ ih =>
    rw [pow_succ, map_mul, s.mul.tan ((a.strict _).strictAt _) ((a.strict _).strictAt _)]
    exact ih.mul e

theorem dissolve [s.Regular] [s.LongView] [s.Compactifies] [Torch d s]
    (surj : Function.Surjective A.inc)
    (cont : Continuous A.inc) (prop : Tendsto A.inc (cocompact _) (cocompact _))
    {O} (sup : Supplies s φ U O) (ne : U.Nonempty) {g x} (cold : Cold s φ U g)
    (pr : basicOpen g ⊓ O ≤ basicOpen x) :
    basicOpen g ≤ basicOpen x := by
  have rel {h} (lo : basicOpen h ≤ O) : ∃ n : ℕ, ∃ u, g^n*h^n = x*u := by
    have : basicOpen (g*h) ≤ basicOpen x := by
      rw [basicOpen_mul]
      exact (inf_le_inf le_rfl lo).trans pr
    obtain ⟨n,e⟩ := (basicOpen_le_basicOpen_iff ..).mp this
    rw [mul_pow, Ideal.mem_span_singleton] at e
    exact ⟨n,e⟩
  obtain ⟨n,w,r,c,v⟩ : ∃ n : ℕ, ∃ w,
      s.rat w ∧ φ x * w = φ (g^n) ∧ w * φ x = φ (g^n) := by
    obtain ⟨p,hp⟩ := ne
    obtain ⟨_,h,-,-,t,l⟩ := sup p hp ∅
    obtain ⟨n,_,e⟩ := rel l
    have unit := s.isUnit_of_tan ((a.strict _).strictAt _) (unit_pow a t n)
    exact ⟨n, fraction a unit e⟩
  have fuel (p) (hp : p ∈ U) : Fuel d s w (φ g) (A.inc p) := by
    classical
    obtain ⟨i,hw⟩ := d.cover w
    obtain ⟨i',hg⟩ := d.cover (φ g)
    obtain ⟨j,h,dis,mem,test,l⟩ := sup p hp (i ∪ i')
    obtain ⟨m,u,e⟩ := rel l
    refine ⟨m,φ (h^m),i ∪ i',j,mul_mem (d.mono Finset.subset_union_left hw)
      (pow_mem (d.mono Finset.subset_union_right hg) m),
      map_pow φ h m ▸ pow_mem mem m, dis, a.strict _, ?_, unit_pow a test m⟩
    rw [← map_pow, mul_assoc, ← map_mul, e, map_mul, ← mul_assoc, v, ← map_mul]
    exact a.strict _
  obtain ⟨m,y⟩ := burn r (a.strict _) cont prop surj _ ne fuel cold
  rw [← map_pow] at y
  refine le_trans ?_ (a.reaches (z := g^(n+m)) y ?_ ?_)
  · cases n+m with
    | zero => simp
    | succ _ => rw [basicOpen_pow _ _ (Nat.succ_pos _)]
  · rw [← mul_assoc, c, ← map_mul, pow_add]
  · rw [mul_assoc, ← map_mul, mul_comm _ x, map_mul, ← mul_assoc, v, ← map_mul, pow_add]

end OAI.NumberTheory.Langlands.FundamentalCurve.Scores
