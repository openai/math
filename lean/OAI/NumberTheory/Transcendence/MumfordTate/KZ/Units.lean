module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Degree
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Generate
public import OAI.NumberTheory.Transcendence.Groups.Group.Rational
public import OAI.NumberTheory.Transcendence.Groups.RationalPoint

/-!
# Units in the period ring, degree along μ, and π.

The unit theorem follows by constancy of the polynomial
restriction of a function and its inverse. We also extract from the degree
argument an additive-on-products nonnegative-integer measure of complexity
assigning degree one to π; this will be useful for Gamma values.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.KZ.Degree

open Set Filter Topology


open Groups Matrix

variable {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
  {X : HSys m} {Y : HSys n} {geo : HPred}

variable {p q : Poly m} {d e : ℕ}

/-! ## Units -/

private def stabilizer (X : HSys m) (p : Poly m) : Subgroup (GL m ℂ) where
  carrier := {g | g ∈ X.mt id ∧ ∀ h ∈ X.mt id, read X (g*h) p = read X h p}
  one_mem' := ⟨one_mem _, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨ha, h₁⟩ ⟨hb, h₂⟩
    exact ⟨mul_mem ha hb, fun h hh => by rw [mul_assoc, h₁ _ (mul_mem hb hh), h₂ _ hh]⟩
  inv_mem' := by
    rintro _ ⟨ha, h₁⟩
    exact ⟨inv_mem ha, fun h hh => by rw [← h₁ _ (mul_mem (inv_mem ha) hh), mul_inv_cancel_left]⟩

private lemma closed_stabilizer (X : HSys m) (p : Poly m) :
    ZClosed (SetLike.coe (stabilizer X p)) := by
  refine (X.zClosed_mt _).inter (zClosed_setOf_forall fun h =>
    zClosed_setOf_forall fun _ => ?_)
  exact ((regular_read X p).comp (regular_id.mul regular_const)).zClosed_eq regular_const

lemma invariant_mem [RatGenMHS] [Comparison geo] (hX : geo X)
    (hinv : ∀ h ∈ X.mt id, ∀ σ t, read X (nu X σ t * h) p = read X h p) :
    read X 1 p ∈ qbar := by
  obtain ⟨M, hM⟩ := (Comparison.at_sys hX).2.2
  have le : X.mt id ≤ stabilizer X p := by
    rw [hM.mt_eq, RatGenMHS.eq, zSubgroupClosureOver_eq_iUnion]
    refine zSubgroupClosure_minimal ?_ (closed_stabilizer _ _)
    simp only [iUnion_subset_iff, image_subset_iff, range_subset_iff]
    intro σ _ t
    change twist σ (M.mu t) ∈ stabilizer X p
    have : M.mu t = X.T (t, 1) := (hM.act _).symm
    rw [this, show twist σ (X.T (t, 1)) = nu X σ (twist σ t) by simp [nu]]
    exact ⟨nu_mem _ _ _, fun h hh => hinv h hh _ _⟩
  refine isRationalPoint_iff_mem.mp (Comparison.rational hX fun g hg => ?_)
  simpa only [mul_one] using (le hg).2 1 (one_mem _)

private lemma poly_ext {P Q : Polynomial ℂ}
    (h : ∀ t : ℂˣ, P.eval (t:ℂ) = Q.eval (t:ℂ)) : P=Q :=
  Polynomial.eq_of_infinite_eval_eq _ _ ((finite_singleton (0:ℂ)).infinite_compl.mono
    (fun z hz => h (.mk0 z hz)))

lemma HasDegree.unit {f g : ℂˣ → ℂ} (hf : HasDegree f d) (hg : HasDegree g e)
    (h : ∀ t, f t * g t = 1) (t) : f t = f 1 := by
  obtain ⟨P, _, hP⟩ := hf
  obtain ⟨Q, _, hQ⟩ := hg
  have : P*Q = 1 := poly_ext fun t => by
    rw [Polynomial.eval_mul, hP, hQ, h, Polynomial.eval_one]
  obtain ⟨c, _, rfl⟩ := Polynomial.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨Q, this⟩)
  rw [← hP, ← hP, Polynomial.eval_C, Polynomial.eval_C]

lemma unit_mem [RatGenMHS] [Comparison geo] (hX : geo X)
    (hp : Bound X d p) (hq : Bound X e q) (h : read X 1 p * read X 1 q = 1) :
    read X 1 p ∈ qbar := by
  have hc : read X 1 (p*q) = read X 1 1 := by simp [h]
  refine invariant_mem hX (fun g hg σ t => ?_)
  have hd := HasDegree.unit (hp 1 (one_mem _) g hg σ) (hq 1 (one_mem _) g hg σ)
    (fun z => by
      simpa using Comparison.eq hX hc (mul_mem (nu_mem X σ z) hg)) t
  simpa [nu_one (Comparison.at_sys hX).2.2] using hd

variable (geo) in
theorem unit_iff [RatGenMHS] [Closed geo] [Capture geo] [Comparison geo]
    (z : periodRing) :
    IsUnit z ↔ (z : ℂ) ∈ qbar ∧ z ≠ 0 := by
  constructor
  · intro hz
    obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hz
    obtain ⟨_, _, X, hX, _, hp, ep⟩ := exists_cost (geo := geo) z.prop
    obtain ⟨_, _, Y, hY, _, hq, eq⟩ := exists_cost (geo := geo) w.prop
    have hm : (z : ℂ) * (w : ℂ) = 1 := congrArg Subtype.val hw
    have h := unit_mem (Closed.sum hX hY) (hp.left _) (hq.right _) (by simpa [ep, eq])
    exact ⟨by simpa [ep] using h, hz.ne_zero⟩
  · rintro ⟨hz, hz'⟩
    let a : qbar := ⟨z, hz⟩
    have ha : algebraMap qbar periodRing a = z := Subtype.ext rfl
    have h : a ≠ 0 := fun e => hz' (by rw [← ha, e, map_zero])
    rw [← ha]
    exact h.isUnit.map _

/-! ## Polynomial deformation -/

/-- Along the canonical curve `μ(t)P⁻¹`, the period z evaluates to polynomial P. -/
def Exhibits (geo : HPred) (z : ℂ) (P : Polynomial ℂ) : Prop :=
  ∃ (m : FI) (X : HSys m) (_ : geo X) (p : Poly m),
    read X 1 p = z ∧ ∀ t : ℂˣ, read X (X.T (t, 1)) p = P.eval (t:ℂ)

variable {z w : ℂ} {P Q : Polynomial ℂ}

lemma Exhibits.eval_one [Comparison geo] (h : Exhibits geo z P) :
    P.eval 1 = z := by
  obtain ⟨m, X, hX, p, rfl, h⟩ := h
  obtain ⟨M, hM⟩ := (Comparison.at_sys hX).2.2
  simpa [show X.T (1, 1) = M.action 1 from hM.act _] using (h 1).symm

lemma Exhibits.ne_zero [Comparison geo] (h : Exhibits geo z P) (hz : z ≠ 0) : P ≠ 0 := by
  rw [← h.eval_one] at hz
  exact fun e => hz (by simp [e])

lemma Exhibits.unique [Closed geo] [Comparison geo]
    (h : Exhibits geo z P) (h' : Exhibits geo z Q) : P=Q := by
  obtain ⟨m, X, hX, p, e, h⟩ := h
  obtain ⟨n, Y, hY, q, e', h'⟩ := h'
  refine poly_ext fun t => ?_
  have : read (X.sum Y) 1 (left p) = read (X.sum Y) 1 (right q) := by simp [e, e']
  simpa [read_left, read_right, h, h'] using Comparison.eq (Closed.sum hX hY) this
    ((X.sum Y).T_mem_mt id (t, 1))

lemma Exhibits.mul [Closed geo] (h : Exhibits geo z P) (h' : Exhibits geo w Q) :
    Exhibits geo (z*w) (P*Q) := by
  obtain ⟨m, X, hX, p, e, h⟩ := h
  obtain ⟨n, Y, hY, q, e', h'⟩ := h'
  exact ⟨.of (m⊕n), _, Closed.sum hX hY, left p * right q,
    by simp [e, e'], by simp [read_left, read_right, h, h']⟩

def profile (geo : HPred) (z : ℂ) : Polynomial ℂ :=
  Classical.epsilon (Exhibits geo z)

lemma Exhibits.profile_eq [Closed geo] [Comparison geo]
    (h : Exhibits geo z P) : profile geo z = P :=
  Exhibits.unique (Classical.epsilon_spec ⟨P, h⟩) h

lemma exhibits_profile (geo : HPred) [Closed geo] [Capture geo]
    (hz : z ∈ periodRing) : Exhibits geo z (profile geo z) := by
  apply Classical.epsilon_spec
  obtain ⟨d, m, X, hX, p, hp, e⟩ := exists_cost (geo := geo) hz
  obtain ⟨P, _, hP⟩ := hp _ (one_mem _) _ (one_mem _) (.refl _)
  exact ⟨P, m, X, hX, p, e, fun t => by simpa [nu] using (hP t).symm⟩

lemma exhibits_pi {T : HSys Unit} (hT : geo T) (a : qbar)
    (period : (a:ℂ) * (T.P⁻¹).val () () = Real.pi)
    (act : ∀ t, (T.T (t, 1)).val () () = (t : ℂ)) :
    Exhibits geo Real.pi (Polynomial.X * Polynomial.C (Real.pi:ℂ)) := by
  refine ⟨.of Unit, T, hT, .C a * .X (false, (), ()), ?_, fun t => ?_⟩
  · simpa [read] using period
  · rw [← period]
    simp [read, Matrix.mul_apply, act]
    ring

theorem piCost [Closed geo] [Comparison geo] [Capture geo]
    (hpi : Exhibits geo Real.pi (Polynomial.X * Polynomial.C (Real.pi:ℂ))) :
    PiCost := by
  refine ⟨fun z => (profile geo z).natDegree, ?_, ?_⟩
  · intro x hx y hy hne
    have a := exhibits_profile geo hx
    have b := exhibits_profile geo hy
    simp only [(a.mul b).profile_eq]
    obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp hne
    exact Polynomial.natDegree_mul (a.ne_zero hx) (b.ne_zero hy)
  · have : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp [hpi.profile_eq, Polynomial.natDegree_mul, this]

variable (geo) in
theorem unitsResult [RatGenMHS] [Closed geo] [Comparison geo] [Capture geo]
    (h : PiCost) (hpi : PiPeriod) : UnitsResult := by
  refine ⟨unit_iff geo, hpi, fun hinv => ?_⟩
  obtain ⟨d, hd, de⟩ := h
  have h1 := hd 1 (one_mem _) 1 (one_mem _) (by simp)
  have : (Real.pi:ℂ) * (Real.pi:ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ (by exact_mod_cast Real.pi_ne_zero)
  have h2 := hd _ hpi _ hinv (this.symm ▸ one_ne_zero)
  rw [mul_one] at h1
  rw [this] at h2
  omega

end OAI.NumberTheory.Transcendence.KZ.Degree
