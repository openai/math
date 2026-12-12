module

public import OAI.NumberTheory.Transcendence.Geo.An.ChowExtend
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Equations for smooth cones

The high-degree equations on a slice can be lifted to equations
vanishing on the whole cone: divide as sections, polynomially extend
the quotient, and correct the given equation. By slicing through
any given point we can thus inductively characterize membership
and tangent vectors by equations. Noetherianity gives uniformity.
-/

@[expose] public section

noncomputable section

open Filter Topology Function

namespace OAI.NumberTheory.Transcendence.Analytic.Chow

variable {ι : Type} [Fintype ι]

local notation "V" => ι → ℂ
local notation "D" => (ι → ℂ) →L[ℂ] ℂ

variable {S T : Set (ι → ℂ)} {L : (ι → ℂ) →L[ℂ] ℂ}
variable {d : ℕ}

open MvPolynomial

local notation "R" => MvPolynomial ι ℂ


def Equations (S : Set V) (d : ℕ) (P : R) : Prop :=
  P.IsHomogeneous d ∧ ∀ x : S, P.eval x.val = 0

def diff (P : R) (v : V) : D :=
  fderiv ℂ (fun x ↦ P.eval x) v

variable {P Q : MvPolynomial ι ℂ} {v w : ι → ℂ}

theorem hasFDerivAt_eval (P : R) (v : V) :
    HasFDerivAt (fun x ↦ P.eval x) (diff P v) v :=
  (analyticAt_eval P v).differentiableAt.hasFDerivAt

theorem diff_add : diff (P + Q) v = diff P v + diff Q v := by
  unfold diff
  simp only [map_add]
  exact ((hasFDerivAt_eval ..).add (hasFDerivAt_eval ..)).fderiv

theorem diff_mul : diff (P * Q) v w = P.eval v * diff Q v w + Q.eval v * diff P v w := by
  simp only [diff, map_mul]
  exact DFunLike.congr_fun ((hasFDerivAt_eval P v).mul (hasFDerivAt_eval Q v)).fderiv w

private def jetIdeal (v w : V) : Ideal R where
  carrier := {P | P.eval v = 0 ∧ diff P v w = 0}
  zero_mem' := ⟨map_zero _, by simp [diff]⟩
  add_mem' {P Q} h k := ⟨by rw [map_add, h.1, k.1, zero_add], by
    rw [diff_add, add_apply, h.2, k.2, zero_add]⟩
  smul_mem' P Q h := by
    rw [smul_eq_mul]
    exact ⟨by rw [map_mul, h.1, mul_zero], by rw [diff_mul, h.1, h.2, zero_mul, mul_zero, zero_add]⟩

def Test (S : Set V) (d : ℕ) (v w : V) : Prop :=
  ∀ P, Equations S d P → P.eval v = 0 ∧ diff P v w = 0

theorem Test.down (h : Test S d v w) (hv : v ≠ 0) {m : ℕ} (hm : m ≤ d) :
    Test S m v w := by
  intro P hp
  obtain ⟨Q, hq, e⟩ := polynomial_value (d-m) _ hv 1
  obtain ⟨a, b⟩ := h (P * Q) ⟨by simpa only [Nat.add_sub_of_le hm] using hp.1.mul hq,
    fun x ↦ by rw [map_mul, hp.2, zero_mul]⟩
  rw [map_mul, e, mul_one] at a
  rw [diff_mul, a, zero_mul, zero_add, e, one_mul] at b
  exact ⟨a, b⟩

theorem stabilize_test (S : Set V) :
    ∀ᶠ n in atTop, ∀ v w : V, v ≠ 0 → Test S n v w → ∀ d, Test S d v w := by
  let I (n : ℕ) := Ideal.span {P : R | ∃ d ≤ n, Equations S d P}
  have mono : Monotone I := fun _ _ h ↦ Ideal.span_mono fun _ ⟨d, hd, hp⟩ ↦ ⟨d, hd.trans h, hp⟩
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := wellFounded_gt.has_min (Set.range I) (Set.range_nonempty _)
  filter_upwards [eventually_ge_atTop m] with n hn v w hv h d P hp
  have e : I m = I (max m d) := (mono (le_max_left ..)).eq_of_not_lt (hm _ ⟨_, rfl⟩)
  have hj : I m ≤ jetIdeal v w := Ideal.span_le.mpr fun _ ⟨i, hi, hp⟩ ↦ h.down hv (hi.trans hn) _ hp
  rw [e] at hj
  exact hj (Ideal.subset_span ⟨d, le_max_right .., hp⟩)

private theorem slice_test (h : Cone S) (g : Good S L) (hv : L v = 0)
    (hw : L w = 0 ∨ ∃ x : S, x.val = v ∧ ∀ᶠ y in 𝓝 x, L y.val = 0)
    (he : Extends S d) (ht : Test S (d+1) v w) :
    Test (slice S L) (d+1) v w := by
  intro P hp
  obtain ⟨q, eq, hz⟩ := h.divide g (polynomial S hp.1)
    (fun x hx ↦ hp.2 ⟨_, x.property, hx⟩)
  obtain ⟨Q, hQ, eQ⟩ := he q
  obtain ⟨M, hM, eM⟩ := linear_poly L
  let F := P - Q * M
  have hf : Equations S (d+1) F := by
    refine ⟨hp.1.sub (hQ.mul hM), fun x ↦ ?_⟩
    have ex : P.eval x.val = L x.val * q.val x :=
      congrFun (congrArg Subtype.val eq.symm) x
    rw [show F = P - Q * M from rfl, map_sub, map_mul, eM, eQ, ex, mul_comm, sub_self]
  obtain ⟨a, b⟩ := ht F hf
  rw [show P = F + Q * M from (sub_add_cancel ..).symm]
  rw [map_add, map_mul, a, diff_add, add_apply, diff_mul, b, eM, hv, mul_zero, zero_mul,
    zero_add, zero_add, add_zero]
  refine ⟨rfl, mul_eq_zero.mpr ?_⟩
  rcases hw with hw|⟨x, rfl, hx⟩
  · right
    unfold diff
    simp_rw [eM]
    rw [L.fderiv, hw]
  · exact Or.inl ((eQ x).trans (hz x hx))

theorem tangent_test (x : S) {w : V} (hw : w ∈ tangent x) (d : ℕ) :
    Test S d x.val w := by
  intro P hp
  obtain ⟨z, rfl⟩ := hw
  let f (y : V) := P.eval y
  have hh : HolAt f x.val := holAt_iff.mpr (analyticAt_eval ..)
  refine ⟨hp.2 x, ?_⟩
  change fderiv ℂ f x.val (derHol Subtype.val x z) = 0
  rw [← derHol_fun hh regAt_subtype_val,
    show (fun y : S ↦ f y.val) = (fun _ ↦ 0) by exact funext hp.2,
    derHol_const]
  rfl

private theorem thin_test (h : Cone S) (ht : Thin S) (hv : v ≠ 0) (hh : Test S 1 v w) :
    ∃ x : S, x.val = v ∧ w ∈ tangent x := by
  obtain ⟨x⟩ : Nonempty S := by
    by_contra e
    obtain ⟨P, hp, ep⟩ := polynomial_value 1 _ hv 1
    exact one_ne_zero (ep.symm.trans (hh P ⟨hp, fun x ↦ (e ⟨x⟩).elim⟩).1)
  obtain ⟨u, hu⟩ := ht
  have kills (L : D) (e : L u = 0) : L v = 0 ∧ L w = 0 := by
    obtain ⟨P, hp, ep⟩ := linear_poly L
    have he := hh P ⟨hp, fun y ↦ by
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hu y)
      rw [ep, ← ha, map_smul, e, smul_zero]⟩
    unfold diff at he
    simp_rw [ep] at he
    rwa [L.fderiv] at he
  have hm : v ∈ ℂ ∙ u := by
    by_contra e
    obtain ⟨_, hu, hv⟩ := separate e
    exact hv (kills _ hu).1
  have hw : w ∈ ℂ ∙ u := by
    by_contra e
    obtain ⟨_, hu, hw⟩ := separate e
    exact hw (kills _ hu).2
  rw [← h.span_eq x (hu x)] at hm
  obtain ⟨a, e⟩ := Submodule.mem_span_singleton.mp hm
  have ha : a ≠ 0 := by rintro rfl; exact hv (e.symm.trans (zero_smul ..))
  let y := h.scale a ha x
  rw [← h.span_eq y (hu y)] at hw
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨y, e, (tangent y).smul_mem _ (h.radial_tangent y).1⟩

private theorem all_tests (h : Cone S) (hv : v ≠ 0) (hh : ∀ d, Test S d v w) :
    ∃ x : S, x.val = v ∧ w ∈ tangent x := by
  induction hn : size S using Nat.strong_induction_on generalizing S w with
  | h n ih =>
    by_cases ht : Thin S
    · exact thin_test h ht hv (hh _)
    obtain ⟨L, e, g, hs⟩ := cone_slice h ht v
    obtain ⟨d, he, st⟩ := (h.extension_high.and
      ((tendsto_add_atTop_nat 1).eventually (stabilize_test (slice S L)))).exists
    have main (z : V)
        (hz : L z = 0 ∨ ∃ x : S, x.val = v ∧ ∀ᶠ y in 𝓝 x, L y.val = 0)
        (ht : Test S (d+1) v z) :
        ∃ x : S, x.val = v ∧ z ∈ tangent x := by
      obtain ⟨x, hx, hz⟩ := ih _ (hs.trans_eq hn) (h.of_good g)
        (st v z hv (slice_test h g e hz he ht)) rfl
      exact ⟨Set.inclusion slice_subset x, hx, tangent_mono slice_subset _ hz⟩
    obtain ⟨x, rfl, -⟩ := main 0 (.inl (map_zero _)) (fun P hp ↦ ⟨(hh _ P hp).1, map_zero _⟩)
    rcases g x e with ⟨z, hz, ne⟩|hx
    swap
    · exact main w (.inr ⟨x, rfl, hx⟩) (hh _)
    let a := (L w / L z) • z
    have ha := (tangent x).smul_mem (L w / L z) hz
    have hw : L (w - a) = 0 := by
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ ne, sub_self]
    have tb : Test S (d+1) x.val (w - a) := by
      intro P hp
      rw [map_sub, (hh _ P hp).2, (tangent_test x ha _ P hp).2]
      exact ⟨hp.2 x, sub_self _⟩
    obtain ⟨y, hy, hy'⟩ := main _ (.inl hw) tb
    obtain rfl : y = x := Subtype.ext hy
    exact ⟨y, rfl, sub_add_cancel w a ▸ (tangent y).add_mem hy' ha⟩

/-- Equations of any sufficiently high degree cut out the cone with its
tangent spaces. -/
theorem Cone.cuts_high (h : Cone S) :
    ∀ᶠ d in atTop, ∀ v w, v ≠ 0 →
      (Test S d v w ↔ ∃ x : S, x.val = v ∧ w ∈ tangent x) := by
  filter_upwards [stabilize_test S] with d hd v w hv
  refine ⟨fun hh ↦ all_tests h hv (hd v w hv hh), ?_⟩
  rintro ⟨x, rfl, hw⟩
  exact tangent_test x hw d

end OAI.NumberTheory.Transcendence.Analytic.Chow
