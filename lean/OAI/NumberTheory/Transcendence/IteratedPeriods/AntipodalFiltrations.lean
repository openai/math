module

public import OAI.LinearAlgebra.ComplexConjugation
public import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedLineLift
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RLimit

/-!
# Projectors of antipodal filtrations

Complex conjugation interchanges complementary projected pieces. This
condition persists under projector limits and polarization-preserving
changes of basis.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Matrix MumfordTate.Spec OAI.LinearAlgebra Topology
open Filter hiding map_sup map_inf
open scoped Matrix.Norms.Operator

open Complex (I)

variable {n : Type} [Fintype n] [DecidableEq n]

lemma entrywiseConj_eq_of_rational {M : Mat n} (h : Groups.IsRationalPoint ℚ M) : entrywiseConj M = M :=
  h Complex.conjAe.toRingEquiv (fun _ => by simp)

variable {B : Pairing n} {m : ℤ} {F : Filtration n} {p : ℤ}

lemma _root_.OAI.NumberTheory.Transcendence.MumfordTate.Spec.Pairing.Positive.orth_iff_projector_eq_zero (h : B.Positive F) (x : n → ℂ) :
    (∀ z ∈ F p, B.h z x = 0) ↔ B.P F p *ᵥ x = 0 := by
  rw [eq_comm (a := _ *ᵥ _), h.eq_P_iff, and_iff_right (zero_mem _), mulVec_zero]
  exact forall₂_congr fun _ _ => by rw [dotProduct_zero, eq_comm (a := B.h _ _)]; rfl

lemma Antipodal.mem_iff (h : Antipodal B m F) (x : n → ℂ) :
    star x ∈ F (m - p + 1) ↔ B.P F p *ᵥ x = 0 :=
  (h.2 p x).trans (h.1.orth_iff_projector_eq_zero x)

lemma Antipodal.conj_projector (h : Antipodal B m F) (p : ℤ) :
    entrywiseConj (B.P F p) = 1 - B.P F (m - p + 1) := by
  refine Matrix.mulVec_injective <| funext fun x => ?_
  rw [sub_mulVec, one_mulVec]
  let q := m - p + 1
  let y := B.P F q *ᵥ x
  have kill : B.P F p *ᵥ star y = 0 :=
    (h.mem_iff _).mp (by rw [star_star]; exact (h.1.proj q).mem _)
  have fix : star (x - y) ∈ F (m - q + 1) :=
    (h.mem_iff _).mpr (by
      rw [mulVec_sub, (h.1.proj q).fix y ((h.1.proj q).mem x), sub_self])
  rw [show m - q + 1 = p by omega] at fix
  have := (h.1.proj p).fix _ fix
  rw [star_sub, mulVec_sub, kill, sub_zero, ← star_sub] at this
  exact star_injective (by rw [star_mulVec_eq_entrywiseConj, entrywiseConj_entrywiseConj]; exact this)

lemma _root_.OAI.NumberTheory.Transcendence.MumfordTate.Spec.Pairing.Positive.antipodal_of_conj_projector (h : B.Positive F)
    (hf : ∀ p, entrywiseConj (B.P F p) = 1 - B.P F (m - p + 1)) :
    Antipodal B m F := by
  refine ⟨h, fun p x => ?_⟩
  rw [h.orth_iff_projector_eq_zero, ← star_eq_zero, star_mulVec_eq_entrywiseConj, hf, sub_mulVec, one_mulVec, sub_eq_zero,
    (h.proj _).mem_iff, eq_comm]

lemma Antipodal.conj_gradedProjector (h : Antipodal B m F) (p : ℤ) :
    entrywiseConj (B.gr F p) = B.gr F (m - p) := by
  rw [Pairing.gr, map_sub, h.conj_projector, h.conj_projector, show m - (p + 1) + 1 = m - p by omega,
    sub_sub_sub_cancel_left, Pairing.gr]

lemma Antipodal.conj_grading (h : Antipodal B m F) :
    entrywiseConj (B.A F) = B.A F + (2 * I * m) • (1 : Mat n) := by
  refine h.1.ext_gr_right fun p _ => ?_
  have := congr_arg entrywiseConj (h.1.A_mul_gr (m - p))
  rw [map_mul, entrywiseConj_smul, h.conj_gradedProjector, sub_sub_cancel] at this
  rw [this, add_mul, h.1.A_mul_gr, smul_mul_assoc, one_mul, ← add_smul]
  congr 1
  simp; ring

lemma _root_.OAI.NumberTheory.Transcendence.MumfordTate.Spec.Pairing.Positive.grading_add_smul_mem (h : B.Positive F) {x} (hx : x ∈ F p) :
    B.A F *ᵥ x + (2 * I * p) • x ∈ F (p + 1) := by
  set C := B.A F + (2 * I * p) • (1 : Mat n)
  have e : B.P F (p+1) * C * B.P F p = C * B.P F p := by
    apply h.ext_gr_right
    intro q _
    have : C * B.gr F q = (-2 * I * q + 2 * I * p) • B.gr F q := by
      rw [add_mul, h.A_mul_gr, smul_mul_assoc, one_mul, add_smul]
    simp only [mul_assoc, h.P_mul_gr]
    split
    · rw [this, mul_smul_comm, h.P_mul_gr]
      split
      · rfl
      · rw [show p = q by omega]
        simp
    · simp
  have : C *ᵥ x ∈ F (p + 1) := by
    rw [← (h.proj p).fix _ hx, (h.proj _).mem_iff, mulVec_mulVec, mulVec_mulVec,
      mulVec_mulVec, e]
  rwa [add_mulVec, smul_mulVec, one_mulVec] at this

lemma Antipodal.of_projector_limit {α : Type*} {l : Filter α} [NeBot l] {G : α → Filtration n}
    (hp : B.Positive F) (h : ∀ p, Tendsto (fun t => B.P (G t) p) l (𝓝 (B.P F p)))
    (ha : ∀ᶠ t in l, Antipodal B m (G t)) :
    Antipodal B m F := hp.antipodal_of_conj_projector fun p =>
  tendsto_nhds_unique_of_eventuallyEq ((continuous_entrywiseConj.tendsto _).comp (h p))
    ((h _).const_sub _) (ha.mono fun _ ht => ht.conj_projector p)

lemma Antipodal.push_bilinear (h : Antipodal B m F)
    {g : Mat n} (u : IsUnit g) (hg : gᴴ * B.Q * entrywiseConj g = B.Q)
    (hp : B.Positive (push g F)) :
    Antipodal B m (push g F) := by
  refine ⟨hp, fun p v => ?_⟩
  obtain ⟨x,rfl⟩ := mat_surj (u.map entrywiseConj) v
  have e (y) : B.h (g *ᵥ y) (entrywiseConj g *ᵥ x) = B.h y x := by
    change star (g *ᵥ y) ⬝ᵥ B.Q *ᵥ _ = _
    rw [adjoint_dot, mulVec_mulVec, mulVec_mulVec, hg]; rfl
  rw [star_mulVec_eq_entrywiseConj, entrywiseConj_entrywiseConj, mulVec_mem_push_iff u, h.2]
  constructor
  · rintro hx _ ⟨y,hy,rfl⟩
    exact (e y).trans (hx y hy)
  · exact fun hx y hy => (e y).symm.trans (hx _ (mulVec_mem_push _ hy))

lemma Antipodal.push_real (h : Antipodal B m F)
    {g : Mat n} (hg : B.Isom g) (hr : entrywiseConj g = g) :
    Antipodal B m (push g F) :=
  h.push_bilinear hg.isUnit (by rw [hr, hg]) (h.1.push hg)

lemma Antipodal.push_exp (h : Antipodal B m F)
    {N : Mat n} (hs : B.Skew N) (hr : entrywiseConj N = N) (z : ℂ)
    (hp : B.Positive (push (NormedSpace.exp (z • N)) F)) :
    Antipodal B m (push (NormedSpace.exp (z • N)) F) := by
  refine h.push_bilinear (NormedSpace.isUnit_exp _) ?_ hp
  have : SemiconjBy B.Q (star z • N) (-(z • N)ᴴ) := by
    rw [SemiconjBy, mul_smul_comm, neg_mul, conjTranspose_smul, smul_mul_assoc, hs.eq,
      smul_neg, neg_neg]
  rw [entrywiseConj_exp, entrywiseConj_smul, hr, ← Matrix.exp_conjTranspose]
  simpa using! this.exp_neg_mul_mul_exp_eq_self

end OAI.NumberTheory.Transcendence.IteratedPeriods
