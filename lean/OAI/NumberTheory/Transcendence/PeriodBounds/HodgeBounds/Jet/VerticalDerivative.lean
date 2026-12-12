module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Bank
import OAI.Algebra.PowerSeries.Derivation
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Algebra
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.TaylorBasics
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.FrameProof
import OAI.NumberTheory.Transcendence.Groups.Affine.Null
import OAI.NumberTheory.Transcendence.Shared.Smooth
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import Mathlib.RingTheory.Smooth.Flat
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.ScalarChange
import OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Cauchy
import all OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Palette
import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Jets

-- Reuse private LoopPlot, including the bundled Taylor computation.


noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Vary

open OAI.Algebra.PowerSeries Matrix _root_.PowerSeries
open scoped Polynomial

/-- Normalized patch at b. -/
def shift {R : Type*} [CommRing R] [Algebra ℂ R]
    (b : ℂ) : R[X] →+* R⟦X⟧ :=
  Polynomial.eval₂RingHom C (X + C (algebraMap ℂ R b))

variable {R U V : Type*} [CommRing R] [Algebra ℂ R]

variable (D : Derivation ℂ R R)

structure Staff (L : ℕ) (H : R[X]) (V : Type*) where
  projection : Matrix V V R[X]
  connection : Matrix V V R[X]
  degree : H.natDegree ≤ L
  smallP : ∀ i j, (projection i j).natDegree ≤ L
  smallK : ∀ i j, (connection i j).natDegree ≤ L

variable {L : ℕ} {H : R[X]}

namespace Staff

structure Works [Fintype V] [Fintype U] [DecidableEq U]
    (s : Staff L H V) (b : ℂ)
    (F : Matrix U V R⟦X⟧) (G : Matrix V U R⟦X⟧) : Prop where
  split : F * G = 1
  proj : s.projection.map (shift b) = shift b H • (G * F)
  conn : s.connection.map (shift b) = shift b H • (G * F.map (coeffDeriv D))

end Staff

/-- Derivative, coefficientwise. Compare `Staves` derive. -/
def swell (P : R[X]) : R[X] :=
  ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.C (D (P.coeff i)) * Polynomial.X ^ i

lemma swell_degree (P : R[X]) : (swell D P).natDegree ≤ P.natDegree :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ (fun _ hi =>
    (Polynomial.natDegree_C_mul_X_pow_le ..).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

lemma shift_swell (b : ℂ) (P : R[X]) :
    shift b (swell D P) = coeffDeriv D (shift b P) := by
  let x : R⟦X⟧ := X + C (algebraMap ℂ R b)
  have dx : coeffDeriv D x = 0 := by simp [x, coeffDeriv_X, coeffDeriv_C]
  unfold swell shift
  simp only [Polynomial.coe_eval₂RingHom]
  change Polynomial.eval₂ C x _ = coeffDeriv D (P.eval₂ C x)
  rw [Polynomial.eval₂_finsetSum, Polynomial.eval₂_eq_sum_range]
  simp [Polynomial.eval₂_mul, (coeffDeriv D).leibniz, coeffDeriv_C, Derivation.leibniz_pow, dx]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma shift_zero (P : R[X]) : shift 0 P = P := by
  have h : shift 0 = (Polynomial.coeToPowerSeries.ringHom (R := R)) := by
    refine Polynomial.ringHom_ext (fun x => ?_) ?_
    · simp [shift]
    · simp [shift]
  rw [h]
  rfl

/-! ### Polynomial recurrence -/

private lemma deriv_mulVec [Fintype V] (F : Matrix U V R) (x : V → R) :
    D ∘ (F *ᵥ x) = F *ᵥ (D ∘ x) + F.map D *ᵥ x := by
  funext
  simp [mulVec, dotProduct, D.leibniz, Finset.sum_add_distrib, mul_comm]

omit [Algebra ℂ R] in
private lemma mulVec_degree [Fintype V] {F : Matrix U V R[X]} {x : V → R[X]} {d : ℕ}
    (hf : ∀ i j, (F i j).natDegree ≤ L) (hx : ∀ j, (x j).natDegree ≤ d)
    (i) : ((F *ᵥ x) i).natDegree ≤ L + d :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
    Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hf i j) (hx j))

namespace Staff

variable [Fintype V] (s : Staff L H V)

/-- One step of the polynomial recurrence.
Compared to `Staves` delta: transpose, and no factorials later. -/
private def advance (t : ℕ) (P : V → R[X]) : V → R[X] :=
  H • (swell D ∘ P) + s.connection *ᵥ P - (t * swell D H) • P

private lemma advance_degree (t : ℕ) {P : V → R[X]} {d : ℕ} (hp : ∀ i, (P i).natDegree ≤ d)
    (i : V) : (s.advance D t P i).natDegree ≤ L + d := by
  simp only [advance]
  refine (Polynomial.natDegree_sub_le ..).trans (max_le
    ((Polynomial.natDegree_add_le ..).trans (max_le ?_ (mulVec_degree s.smallK hp i))) ?_)
  · exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add s.degree
      ((swell_degree D _).trans (hp i)))
  · refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add ?_ (hp i))
    refine Polynomial.natDegree_mul_le.trans ?_
    simpa using (swell_degree D H).trans s.degree

variable {D s}

private lemma advance_patch [Fintype U] [DecidableEq U]
    {b : ℂ} {F : Matrix U V R⟦X⟧} {G : Matrix V U R⟦X⟧}
    (hw : s.Works D b F G)
    (t : ℕ) (P : V → R[X]) :
    F *ᵥ (shift b ∘ s.advance D t P) =
      shift b H • (coeffDeriv D ∘ (F *ᵥ (shift b ∘ P))) -
      (t * coeffDeriv D (shift b H)) • (F *ᵥ (shift b ∘ P)) := by
  have e : shift b ∘ s.advance D t P =
      shift b H • (coeffDeriv D ∘ (shift b ∘ P)) +
      s.connection.map (shift b) *ᵥ (shift b ∘ P) -
      (t * coeffDeriv D (shift b H)) • (shift b ∘ P) := by
    funext
    simp [advance, RingHom.map_mulVec, shift_swell]
  rw [e, mulVec_sub, mulVec_add, hw.conn, smul_mulVec, mulVec_smul, mulVec_smul,
    mulVec_smul, mulVec_mulVec, ← Matrix.mul_assoc, hw.split, Matrix.one_mul, ← smul_add,
    deriv_mulVec]

private lemma recurrence [Fintype U] [DecidableEq U] (s : Staff L H V)
    (D : Derivation ℂ R R)
    {P : V → R[X]} {d : ℕ} (hp : ∀ i, (P i).natDegree ≤ d) (t : ℕ) :
    ∃ Q : V → R[X], (∀ i, (Q i).natDegree ≤ d + t * L) ∧
      ∀ {b} {F : Matrix U V R⟦X⟧} {G}, s.Works D b F G →
        F *ᵥ (shift b ∘ Q) =
          (shift b H ^ t) • ((coeffDeriv D)^[t] ∘ (F *ᵥ (shift b ∘ P))) := by
  induction t with
  | zero => exact ⟨P, by simpa, by simp⟩
  | succ t ih =>
    obtain ⟨Q, degree, represents⟩ := ih
    refine ⟨s.advance D t Q, fun i => (s.advance_degree D t degree i).trans ?_, ?_⟩
    · rw [Nat.succ_mul]; omega
    intro b F G hw
    rw [advance_patch hw, represents hw]
    funext i
    simp only [Function.comp_apply, Function.iterate_succ_apply',
      Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Derivation.leibniz,
      Derivation.leibniz_pow, nsmul_eq_mul]
    cases t <;> simp only [Nat.succ_sub_one, Nat.cast_zero] <;> ring

private lemma project [Fintype U] [DecidableEq U] (s : Staff L H V)
    (D : Derivation ℂ R R)
    {P : V → R[X]} {d : ℕ} (hp : ∀ i, (P i).natDegree ≤ d) {t n : ℕ} (ht : t < n) :
    ∃ Q : V → R[X], (∀ i, (Q i).natDegree ≤ d + n * L) ∧
      ∀ {b} {F : Matrix U V R⟦X⟧} {G}, s.Works D b F G →
        shift b ∘ Q =
          G *ᵥ ((shift b H ^ n) • ((coeffDeriv D)^[t] ∘ (F *ᵥ (shift b ∘ P)))) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le ht
  obtain ⟨Q, degree, represents⟩ := s.recurrence (U := U) D hp t
  refine ⟨(H ^ r) • (s.projection *ᵥ Q), ?_, ?_⟩
  · intro i
    rw [Pi.smul_apply, smul_eq_mul]
    have dr : (H ^ r).natDegree ≤ r * L :=
      Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ s.degree)
    refine Polynomial.natDegree_mul_le.trans
      ((Nat.add_le_add dr (mulVec_degree s.smallP degree i)).trans ?_)
    rw [Nat.add_mul, Nat.succ_mul]
    omega
  · intro b F G hw
    have e : shift b ∘ (H ^ r • (s.projection *ᵥ Q)) =
        shift b H ^ r • (s.projection.map (shift b) *ᵥ (shift b ∘ Q)) := by
      funext
      simp [RingHom.map_mulVec]
    rw [e, hw.proj, smul_mulVec, ← mulVec_mulVec, represents hw,
      mulVec_smul, mulVec_smul, smul_smul, smul_smul,
      _root_.mul_assoc, ← pow_succ', ← pow_add, Nat.add_comm r]

end Staff

lemma coeff_vert (t : ℕ) (f : R⟦X⟧) (i : ℕ) :
    coeff i ((coeffDeriv D)^[t] f) = D^[t] (coeff i f) :=
  Function.Semiconj.iterate_right (fun g => OAI.Algebra.PowerSeries.coeff_coeffDeriv D g i) t f

/-- Reconstruct a vertical derivative (< n-th) from a polynomial with
a long gap. Only positive orders: the principal jet need not vanish. -/
lemma Staff.cutaway [Fintype U] [DecidableEq U] [Fintype V] {D : Derivation ℂ R R}
    {s : Staff L H V} {F₀ : Matrix U V R⟦X⟧} {G₀ : Matrix V U R⟦X⟧}
    (left : s.Works D 0 F₀ G₀)
    {P : V → R[X]} {d : ℕ} (hp : ∀ i, (P i).natDegree ≤ d)
    (stuck : ∀ i, ∀ j < d, D (coeff j ((F₀ *ᵥ (shift 0 ∘ P)) i)) = 0)
    {t n : ℕ} (pos : 0 < t) (ht : t < n) :
    ∃ Q : V → R[X], (∀ i, (Q i).natDegree ≤ d + n * L) ∧
      (∀ i, ∀ j < d, (Q i).coeff j = 0) ∧
      ∀ {b} {F₁ : Matrix U V R⟦X⟧} {G₁}, s.Works D b F₁ G₁ →
      F₁ *ᵥ (shift b ∘ Q) =
        (shift b H ^ n) • ((coeffDeriv D)^[t] ∘ (F₁ *ᵥ (shift b ∘ P))) := by
  obtain ⟨Q, degree, proj⟩ := s.project (U := U) D hp ht
  refine ⟨Q, degree, ?_, ?_⟩
  · intro i
    suffices X ^ d ∣ (shift 0 ∘ Q) i by
      simpa only [Function.comp_apply, shift_zero, X_pow_dvd_iff, Polynomial.coeff_coe] using this
    rw [proj left]
    refine Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right ?_ _
    rw [Pi.smul_apply, smul_eq_mul]
    refine dvd_mul_of_dvd_right ?_ _
    rw [X_pow_dvd_iff, Function.comp_apply]
    intro j hj
    rw [coeff_vert]
    cases t with
    | zero => contradiction
    | succ t =>
      rw [Function.iterate_succ_apply, stuck i j hj]
      exact Function.iterate_fixed (map_zero D) t
  · intro b F₁ G₁ right
    rw [proj right, mulVec_mulVec, right.split, one_mulVec]

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Vary

end

/-!
# LimitExistence: A uniform frame connection budget for one family

For a fixed frame kit on the torsor, independent of the permutation
action used to read it:

We can take a fixed power of the puncture polynomial as denominator
and fix a degree budget. For any step over the ring of variation, the
frame projection and connection are given by polynomial matrices over
this denominator, degree within budget. *Same matrices* on both patches.

Proof by deck averaging.

* `tariff`: an entry cost budget submodule; gives polynomial presentations after
  averaging. Any two fixed regular functions are cheap to pair: their product,
  and product with the other's vertical derivative, lie in this submodule for
  sufficiently large parameters (denominator exponent and degree budget).
  This uses the Kähler differential span by étaleness and that any invariant descends.
* Apply uniformly on the finite support of the frame kit. By bilinearity this
  works for any register action. Use deck laws to note averaging doesn't change
  what's being measured.
* `staffed`: the conclusion packaged for `Vertical`.

  Invariant descent math/code adapted from
`Groups.Group.Descent` (descent_aux).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Vary

open MarkedSystems

section
variable {R G : Type} [CommRing R] [Algebra ℚ R] [Algebra.Smooth ℚ R]
    [Group G] (S : Torsor R G)

open scoped TensorProduct Torsor

private lemma ff : Module.FaithfullyFlat R S := by
  have := isReduced_of_smooth ℚ R
  suffices FaithfulSMul R S from
    Module.FaithfullyFlat.of_comap_surjective (Algebra.IsIntegral.comap_surjective _ _)
  rw [faithfulSMul_iff_algebraMap_injective]
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  refine Groups.eq_zero_of_forall_algHom ℚ ℂ fun φ => ?_
  obtain ⟨x⟩ := S.nonempty φ.toRingHom
  change φ.toRingHom a = 0
  rw [← x.commutes, ha, map_zero]

public lemma descends (b : S) (h : ∀ g, S.act g b = b) :
    ∃ a, algebraMap R S a = b := by
  have := ff S
  have : Algebra.FiniteType ℚ S := .trans (S := R) inferInstance inferInstance
  have : Algebra.FiniteType ℚ (S.A ⊗[R] S.A) := .trans (S := S.A) inferInstance inferInstance
  have := isReduced_of_smooth ℚ R
  have := isReduced_of_smooth R S
  have := isReduced_of_smooth S (S.A ⊗[R] S.A)
  let i : S →ₐ[R] S.A ⊗[R] S.A := Algebra.TensorProduct.includeLeft
  let j : S →ₐ[R] S.A ⊗[R] S.A := Algebra.TensorProduct.includeRight
  apply (Algebra.IsEffective.of_faithfullyFlat R S b).mp
  apply Groups.eq_zero_of_forall_algHom ℚ ℂ
  intro φ
  change φ (i b - j b) = _
  rw [map_sub, sub_eq_zero]
  let run (k : S →ₐ[R] S.A ⊗[R] S.A) : Sol (φ.toRingHom.comp (algebraMap R _)) S :=
    ⟨φ.toRingHom.comp k, by simp⟩
  obtain ⟨g, e⟩ := (S.unique _ (run i) (run j)).exists
  change run i b = run j b
  rw [← e]
  change run i b = run i (S.act g⁻¹ b)
  rw [h]

private lemma descends_sum [Fintype G] (b : S) :
    ∃ a, algebraMap R S a = ∑ g : G, S.act g⁻¹ b := by
  apply descends
  intro h
  rw [map_sum]
  exact Fintype.sum_equiv (Equiv.mulRight h⁻¹) _ _ (by simp)

end

/-! ### Paying for averaged entries -/

open _root_.PowerSeries Filter OAI.Algebra.PowerSeries
open scoped Polynomial Torsor

variable {A R G : Type} [CommRing A] [CommRing R] [Group G]
    (B : PuncturedLineData A) (F : Torsor B.B G)

private abbrev Y (F : Torsor B.B G) (R : Type) [CommRing R] := F →+* R⟦X⟧

private def Line (ℓ : A[X] →+* R[X]) : Prop :=
  ∀ p, (ℓ p).natDegree ≤ p.natDegree

variable [Algebra ℂ R]

private def Seat (ℓ : A[X] →+* R[X]) (b : ℂ) (y : Y B F R) : Prop :=
  ∀ p : A[X], y (algebraMap B.B F (algebraMap _ B.B p)) = shift b (ℓ p)

section
variable {B F}

private lemma Seat.push {ℓ : A[X] →+* R[X]} {b : ℂ} {y : Y B F R}
    (h : Seat B F ℓ b y) (g : G) : Seat B F ℓ b (F.push g y) := fun p => by
  simp [h p]

variable (B F) [Fintype G]

private lemma shift_smul (b : ℂ) (c : ℂ) (p : R[X]) :
    shift b (c • p) = c • shift b p := by
  simp [Algebra.smul_def, IsScalarTower.algebraMap_eq ℂ R R[X], IsScalarTower.algebraMap_eq ℂ R R⟦X⟧, shift]

/-- Entry-cost: cleared polynomial description after deck averaging. -/
private def tariff (n : ℕ × ℕ) (ℓ : A[X] →+* R[X]) :
    Submodule ℂ (Y B F R → R⟦X⟧) where
  carrier := {z | ∃ p, p.natDegree ≤ n.2 ∧
    ∀ b y, Seat B F ℓ b y →
      shift b p = shift b (ℓ (B.divisor ^ n.1)) * ∑ g, z (F.push g y)}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := by
    rintro u v ⟨p,d,h⟩ ⟨q,e,k⟩
    refine ⟨p+q, (Polynomial.natDegree_add_le ..).trans (max_le d e), ?_⟩
    intro b y hy
    simp [h b y hy, k b y hy, Finset.sum_add_distrib, mul_add]
  smul_mem' := by
    rintro c z ⟨p,d,h⟩
    refine ⟨c • p, (Polynomial.natDegree_smul_le ..).trans d, ?_⟩
    intro b y hy
    simp [shift_smul, h b y hy, ← Finset.smul_sum]

private abbrev high : Filter (ℕ × ℕ) := atTop.curry atTop

private def Cheap (z : Y B F R → R⟦X⟧) : Prop :=
  ∀ᶠ n in high, ∀ ℓ, Line ℓ → z ∈ tariff B F n ℓ

variable [Algebra ℚ A] [Algebra.Smooth ℚ A]

/-- Pay for a regular function times a polynomial of bounded degree. -/
private lemma cheap_generator (f : F) (L : ℕ) (z : Y B F R → R⟦X⟧)
    (h : ∀ ℓ, Line ℓ → ∃ q, q.natDegree ≤ L ∧
      ∀ b y, Seat B F ℓ b y → z y = y f * shift b q) :
    Cheap B F z := by
  obtain ⟨a, ha⟩ := descends_sum F f
  have cap : ∀ᶠ n in atTop, ∃ p,
      algebraMap A[X] B.B p = algebraMap _ _ (B.divisor ^ n) * a := by
    obtain ⟨⟨p, _, k, rfl⟩, hp⟩ := IsLocalization.surj (Submonoid.powers B.divisor) a
    filter_upwards [eventually_ge_atTop k] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    refine ⟨p * B.divisor ^ m, ?_⟩
    change a * algebraMap _ _ (B.divisor ^ k) = algebraMap _ _ p at hp
    rw [pow_add, map_mul, map_mul, ← hp]; ring
  apply eventually_curry_iff.mpr
  filter_upwards [cap] with n hn
  obtain ⟨p,hp⟩ := hn
  filter_upwards [eventually_ge_atTop (p.natDegree + L)] with M hM ℓ hℓ
  obtain ⟨q,d,hq⟩ := h ℓ hℓ
  refine ⟨ℓ p * q, Polynomial.natDegree_mul_le.trans
    ((Nat.add_le_add (hℓ p) d).trans hM), ?_⟩
  intro b y hy
  simp_rw [fun g => hq b _ (hy.push g)]
  rw [map_mul, ← hy p, hp, map_mul, map_mul, hy _, ha, map_sum, ← Finset.sum_mul,
    mul_assoc]
  rfl

private lemma cheap_product (f t : F) : Cheap B F (R := R) (fun y => y f * y t) :=
  cheap_generator B F (f*t) 0 _ (fun _ _ => ⟨1, by simp, by simp⟩)

section
open KaehlerDifferential

omit [Algebra.Smooth ℚ A] [Fintype G] in
private lemma span_poly :
    Submodule.span F (Set.range (fun p : A[X] =>
      D ℚ F (algebraMap B.B F (algebraMap _ B.B p)))) = ⊤ := by
  let : Algebra A[X] F := Algebra.compHom F (algebraMap A[X] B.B)
  have : IsScalarTower A[X] B.B F := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.FormallyEtale A[X] B.B := .of_isLocalization (Submonoid.powers B.divisor)
  have : Algebra.FormallyEtale A[X] F := .comp _ B.B _
  have m : (KaehlerDifferential.map ℚ ℚ A[X] F) ∘ (D ℚ A[X]) = _ :=
    funext fun p => KaehlerDifferential.map_D ℚ ℚ A[X] F p
  change Submodule.span F (Set.range (fun p => D ℚ F (algebraMap A[X] F p))) = ⊤
  rw [← m, Set.range_comp, ← Submodule.span_span_of_tower A[X], ← Submodule.map_span,
    span_range_derivation, Submodule.map_top, ← LinearMap.range_liftBaseChange,
    LinearMap.range_eq_top]
  exact (isBaseChange_of_formallyEtale ℚ A[X] F).2

variable (d : Derivation ℂ R R)

omit [Algebra.Smooth ℚ A] [Fintype G] in
private lemma pull (y : Y B F R) :
    ∃ l : Ω[F⁄ℚ] →+ R⟦X⟧, (∀ (f : F) w, l (f • w) = y f * l w) ∧
      ∀ f, l (D ℚ F f) = coeffDeriv d (y f) := by
  let := y.toAlgebra
  let : Algebra ℚ R := Algebra.compHom R (algebraMap ℚ ℂ)
  let t := ((coeffDeriv d).restrictScalars ℚ).compAlgebraMap F
  let l := t.liftKaehlerDifferential
  refine ⟨l.toAddMonoidHom, fun f w => ?_, fun f => ?_⟩
  · change l _ = y f * l w
    rw [map_smul, Algebra.smul_def]; rfl
  · exact Derivation.liftKaehlerDifferential_comp_D t f

private lemma cheap_derivative (f t : F) :
    Cheap B F (fun y => y f * coeffDeriv d (y t)) := by
  choose l sm apply using pull B F d
  simp_rw [← apply]
  suffices ∀ w f, Cheap B F (fun y => y f * l y w) from this _ _
  intro w
  have mem := (span_poly B F).ge (show w ∈ _ from trivial)
  induction mem using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨p,rfl⟩ := hw
    intro f
    refine cheap_generator B F f p.natDegree _ fun ℓ hℓ =>
      ⟨swell d (ℓ p), (swell_degree ..).trans (hℓ p), fun b y hy => ?_⟩
    rw [apply, shift_swell, hy p]
  | zero =>
    intro f
    simp_rw [map_zero, mul_zero]
    exact Eventually.of_forall fun n ℓ _ => (tariff B F n ℓ).zero_mem
  | add v w _ _ iv iw =>
    intro f
    simp_rw [map_add, mul_add]
    exact ((iv f).and (iw f)).mono fun n h ℓ hℓ =>
      (tariff B F n ℓ).add_mem (h.1 ℓ hℓ) (h.2 ℓ hℓ)
  | smul c w _ ih =>
    intro f
    simp_rw [sm, ← mul_assoc, ← map_mul]
    exact ih (f*c)

end

end

/-! ### Register-uniform costs -/

section

variable {B F}

private def alphabet (S : Set F) : Submodule ℂ (Y B F R → R⟦X⟧) :=
  Submodule.span ℂ ((fun f y => y f) '' S)

variable [Fintype G]

private def Within (S : Set F) (T : Module.End ℂ R⟦X⟧)
    (n : ℕ × ℕ) (ℓ : A[X] →+* R[X]) : Prop :=
  ∀ z ∈ alphabet S, ∀ w ∈ alphabet S,
    (fun y => z y * T (w y)) ∈ tariff B F n ℓ

private lemma eventually_within {S : Set F} (hS : S.Finite) {T : Module.End ℂ R⟦X⟧}
    (h : ∀ f t, Cheap B F (fun y => y f * T (y t))) :
    ∀ᶠ n in high, ∀ ℓ, Line ℓ → Within S T n ℓ := by
  have h' : ∀ᶠ n in high, ∀ f ∈ S, ∀ t ∈ S, ∀ ℓ, Line ℓ →
      (fun y => y f * T (y t)) ∈ tariff B F n ℓ :=
    (eventually_all_finite hS).mpr fun f _ =>
      (eventually_all_finite hS).mpr fun t _ => h f t
  filter_upwards [h'] with n hn ℓ hℓ z hz w hw
  induction hz, hw using Submodule.span_induction₂ with
  | mem_mem z w hz hw =>
    obtain ⟨f,hf,rfl⟩ := hz
    obtain ⟨t,ht,rfl⟩ := hw
    exact hn _ hf _ ht _ hℓ
  | zero_left | zero_right =>
    simp
    exact (tariff B F n ℓ).zero_mem
  | add_left _ _ _ _ _ _ a b =>
    simp_rw [Pi.add_apply, add_mul]
    exact (tariff B F n ℓ).add_mem a b
  | add_right _ _ _ _ _ _ a b =>
    simp_rw [Pi.add_apply, map_add, mul_add]
    exact (tariff B F n ℓ).add_mem a b
  | smul_left c _ _ _ _ a =>
    simp_rw [Pi.smul_apply, smul_mul_assoc]
    exact (tariff B F n ℓ).smul_mem c a
  | smul_right c _ _ _ _ a =>
    simp_rw [Pi.smul_apply, map_smul, mul_smul_comm]
    exact (tariff B F n ℓ).smul_mem c a

variable (fr : Kit B F)

private def letters : Set F :=
  ⋃ i, ⋃ g, ({z | z ∈ (fr.F i g).map Prod.snd} ∪ {z | z ∈ (fr.F' i g).map Prod.snd})

private lemma letters_finite : (letters fr).Finite :=
  Set.finite_iUnion fun _ => Set.finite_iUnion fun _ =>
    (List.finite_toSet _).union (List.finite_toSet _)

/-- Evaluation on a seat, using coefficients constant for variation. -/
private def via (σ : qbar →+* ℂ) : qbar →+* R⟦X⟧ :=
  C.comp ((algebraMap ℂ R).comp σ)

variable (σ : qbar →+* ℂ)

private def bid (y : Y B F R) := price (via σ) y

omit [Fintype G] in
private lemma bid_mem {S : Set F} {v : List (qbar × F)}
    (hv : ∀ z ∈ v.map Prod.snd, z ∈ S) :
    (fun y : Y B F R => bid σ y v) ∈ alphabet S := by
  induction v with
  | nil => exact (alphabet S).zero_mem
  | cons a v ih =>
    have m : (fun y : Y B F R => y a.2) ∈ alphabet S :=
      Submodule.subset_span ⟨_, hv _ List.mem_cons_self, rfl⟩
    have eq : (fun y : Y B F R => bid σ y (a :: v)) =
        σ a.1 • (fun y : Y B F R => y a.2) + (fun y => bid σ y v) := by
      funext y
      simp [bid, via, price, Algebra.smul_def, IsScalarTower.algebraMap_eq ℂ R R⟦X⟧]
    rw [eq]
    exact (alphabet S).add_mem ((alphabet S).smul_mem _ m)
      (ih fun z hz => hv z (List.mem_cons_of_mem _ hz))

omit [Fintype G] in
private lemma fun_sum_mem {ι : Type*} [Fintype ι] (S : Submodule ℂ (Y B F R → R⟦X⟧))
    {x : ι → Y B F R → R⟦X⟧} (h : ∀ i, x i ∈ S) :
    (fun y => ∑ i, x i y) ∈ S := by
  simpa [← Finset.sum_apply] using S.sum_mem (t := Finset.univ) (fun i _ => h i)

variable {U : Type} [DecidableEq U] [Fintype U] (ρ : G →* Equiv.Perm U)
    {n : ℕ × ℕ} {ℓ : A[X] →+* R[X]} {T : Module.End ℂ R⟦X⟧}

private lemma priced (h : Within (letters fr) T n ℓ) (i j) :
    (fun y => (fr.col ρ (bid σ y) * (fr.row ρ (bid σ y)).map T) i j) ∈ tariff B F n ℓ := by
  simp only [Matrix.mul_apply, Matrix.map_apply]
  apply fun_sum_mem
  intro u
  apply h
  · simp only [Parts.col, Matrix.of_apply]
    apply fun_sum_mem
    intro g
    split
    · exact bid_mem σ fun _ hz => Set.mem_iUnion₂.mpr ⟨i.1,g,Or.inr hz⟩
    · exact Submodule.zero_mem _
  · simp only [Parts.row, Matrix.of_apply]
    apply fun_sum_mem
    intro g
    split
    · exact bid_mem σ fun _ hz => Set.mem_iUnion₂.mpr ⟨j.1,g,Or.inl hz⟩
    · exact Submodule.zero_mem _

private lemma cash {z : Y B F R → R⟦X⟧} (h : z ∈ tariff B F n ℓ) :
    ∃ p, p.natDegree ≤ n.2 ∧
      ∀ b y, Seat B F ℓ b y → (∀ g, z (F.push g y) = z y) →
        shift b p = shift b (ℓ (B.divisor ^ n.1)) * z y := by
  obtain ⟨p,d,h⟩ := (tariff B F n ℓ).smul_mem (Fintype.card G : ℂ)⁻¹ h
  refine ⟨p,d,fun b y hy inv => ?_⟩
  have ne : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := G)).ne'
  rw [h b y hy]
  simp_rw [Pi.smul_apply, inv]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, mul_inv_cancel₀ ne, one_smul]

variable [Algebra ℚ A] {a : A →+* qbar}

private lemma realize (hr : Ready B F fr a true)
    (h : Within (letters fr) T n ℓ) :
    ∃ M : Matrix (fr.I × U) (fr.I × U) R[X], (∀ i j, (M i j).natDegree ≤ n.2) ∧
    ∀ b y, Seat B F ℓ b y → LinesUp B F a true (via σ) y →
      M.map (shift b) = shift b (ℓ (B.divisor ^ n.1)) •
        (fr.col ρ (bid σ y) * (fr.row ρ (bid σ y)).map T) := by
  choose M d act using fun i j => cash (priced fr σ ρ h i j)
  refine ⟨.of M,d,fun b y hy fy => Matrix.ext fun i j => act i j b y hy fun g => ?_⟩
  have deck : fr.Deck g (bid σ y) (bid σ (F.push g y)) := (hr _ _ fy).2 g
  have e : (fr.row ρ (bid σ (F.push g y))).map T =
      (ρ g).pmat _ * (fr.row ρ (bid σ y)).map T := by
    rw [deck.row_eq ρ, Equiv.pmat_mul, Equiv.pmat_mul]
    rfl
  rw [e, ← Matrix.mul_assoc, deck.col_mul]

private lemma staffed_seats (hr : Ready B F fr a true) (d : Derivation ℂ R R)
    (dH : (ℓ (B.divisor ^ n.1)).natDegree ≤ n.2)
    (hp : Within (letters fr) LinearMap.id n ℓ)
    (hk : Within (letters fr) (coeffDeriv d).toLinearMap n ℓ) :
    ∃ s : Staff n.2 (ℓ (B.divisor ^ n.1)) (fr.I × U),
    ∀ b y, Seat B F ℓ b y → LinesUp B F a true (via σ) y →
      s.Works d b (fr.row ρ (bid σ y)) (fr.col ρ (bid σ y)) := by
  obtain ⟨P,dP,f⟩ := realize fr σ ρ hr hp
  obtain ⟨K,dK,g⟩ := realize fr σ ρ hr hk
  exact ⟨⟨P,K,dH,dP,dK⟩, fun b y hy fy =>
    ⟨(hr _ _ fy).1.mul ρ, f b y hy fy, g b y hy fy⟩⟩

end

/-! ### Application to a step -/

private lemma setup (p : F →+* R) (δ : R) :
    ∃ ℓ, Line ℓ ∧ ∀ (b : ℂ) (q : F →+* R),
      q.comp (origin B F) = p.comp (origin B F) →
      q (coord B F) = p (coord B F) + δ * algebraMap ℂ R b →
      Seat B F ℓ b (slide B F q δ) := by
  let r := p.comp (origin B F)
  let z := Polynomial.C (p (coord B F)) + Polynomial.C δ * Polynomial.X
  let ℓ := Polynomial.eval₂RingHom (Polynomial.C.comp r) z
  have seat (b : ℂ) (x : F →+* R) (hb : ∀ i, x (origin B F i) = r i)
      (hc : C (x (coord B F)) + C δ * X = shift b z) :
      Seat B F ℓ b (slide B F x δ) := by
    suffices (slide B F x δ).comp ((algebraMap B.B F).comp (algebraMap A[X] B.B))
      = (shift b).comp ℓ from DFunLike.congr_fun this
    apply Polynomial.ringHom_ext
    · intro i
      simp only [RingHom.comp_apply, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply]
      change slide B F x δ (origin B F i) = _
      rw [slide_origin, hb]
      simp [ℓ, shift, Polynomial.algebraMap_eq]
    · change slide B F x δ (coord B F) = _
      rw [slide_coord, hc]
      simp [ℓ]
  refine ⟨ℓ, ?_, ?_⟩
  · have dz : z.natDegree ≤ 1 := (Polynomial.natDegree_add_le ..).trans <|
      max_le (by simp) (by simpa using (Polynomial.natDegree_C_mul_X_pow_le δ 1))
    intro t
    have e : ℓ t = (t.map r).comp z := (Polynomial.eval₂_map ..).symm
    rw [e]
    exact Polynomial.natDegree_comp_le.trans
      ((Nat.mul_le_mul Polynomial.natDegree_map_le dz).trans (by simp))
  · intro b q base coordq
    apply seat b q (DFunLike.congr_fun base)
    simp [z, shift, coordq]; ring

variable [Algebra ℚ A] [Algebra.Smooth ℚ A] [Fintype G]

/-- Staff for any compatible step, with uniform budget and
the denominator coming from one fixed unit. -/
lemma staffed (fr : Kit B F) (d : Derivation ℂ R R) :
    ∃ (L : ℕ) (h : F), IsUnit h ∧
    ∀ (a : A →+* qbar), Ready B F fr a true →
    ∀ (σ : qbar →+* ℂ) {U : Type} [DecidableEq U] [Fintype U]
      (ρ : G →* Equiv.Perm U) (p : F →+* R) (δ : R),
    let σ' := (algebraMap ℂ R).comp σ
    LinesUp B F a true σ' p →
    ∃ (H : R[X]) (s : Staff L H (fr.I × U)),
    ∀ (b : ℂ) (q : F →+* R),
      q.comp (origin B F) = p.comp (origin B F) →
      q (coord B F) = p (coord B F) + δ * algebraMap ℂ R b →
      let g := cut B F σ' q δ
      shift b H = slide B F q δ h ∧
      s.Works d b (fr.row ρ g) (fr.col ρ g) := by
  have bound : ∀ᶠ n in high, (B.divisor ^ n.1).natDegree ≤ n.2 :=
    eventually_curry_iff.mpr <| Eventually.of_forall fun n =>
      eventually_ge_atTop (B.divisor ^ n).natDegree
  have P := eventually_within (R := R) (letters_finite fr) (T := LinearMap.id)
    (cheap_product B F)
  have K := eventually_within (letters_finite fr) (T := (coeffDeriv d).toLinearMap)
    (cheap_derivative B F d)
  obtain ⟨i, ev⟩ := (eventually_curry_iff.mp (bound.and (P.and K))).exists
  obtain ⟨j,bnd,hp,hk⟩ := ev.exists
  refine ⟨j, algebraMap B.B F (algebraMap _ B.B (B.divisor ^ i)), ?_, ?_⟩
  · rw [map_pow]
    exact ((IsLocalization.Away.algebraMap_isUnit B.divisor).pow _).map _
  intro a hr σ U _ _ ρ p δ σ' lp
  obtain ⟨ℓ,hℓ,seat⟩ := setup B F p δ
  obtain ⟨s,works⟩ := staffed_seats fr σ ρ hr d ((hℓ _).trans bnd) (hp ℓ hℓ) (hk ℓ hℓ)
  refine ⟨_,s,fun b q base cq => ?_⟩
  have sq := seat b q base cq
  have lq : LinesUp B F a true σ' q := fun i hi =>
    (DFunLike.congr_fun base i).trans (lp i hi)
  exact ⟨(sq _).symm, works _ _ sq (lq.slide δ)⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Vary

end

/-!
# Pickup: The fixed image space for positive orders

Apply `Vertical` and `LimitExistence`. Positive variations are recovered
by a fixed linear map from vectors of polynomials on a small
support (positions d through d + n L).

Uses JetMat; related jet computations in Lift.Peel (analytic),
`OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Key.Station.Jets` (shift displacement), etc.
Adapts germ calculation from `OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Core` jet_sheet.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Vary

open PowerSeries Matrix
open scoped Kronecker Polynomial

variable {U V : Type}

section
variable {R : Type} [CommRing R]

private def sample (d : ℕ) (f : U → R⟦X⟧) (i : U × Fin d) : R :=
  coeff i.2 (f i.1)

private lemma sample_mul [Fintype V] (d : ℕ) (F : Matrix U V R⟦X⟧)
    (f : V → R⟦X⟧) :
    sample d (F *ᵥ f) = jetMat d F *ᵥ sample d f := by
  funext i
  exact congrArg (fun M => M i ()) (jetCols_mul d F (.of fun j _ => f j))

variable [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
variable [Algebra ℂ R]

private lemma sample_shift (z : ℂ) {d : ℕ} (m : ℕ) (P : V → R[X])
    (h : ∀ i, (P i).natDegree < d) :
    sample m (shift z ∘ P) =
      ((1 : Matrix V V R) ⊗ₖ translateMat m d (algebraMap ℂ R z)) *ᵥ sample d (shift 0 ∘ P) := by
  have e : shift z = Polynomial.coeToPowerSeries.ringHom.comp
      (Polynomial.taylorAlgHom (algebraMap ℂ R z)).toRingHom := by
    refine Polynomial.ringHom_ext (fun x => ?_) ?_
    · simp [shift]
    · simp [shift]
  funext ⟨i,j⟩
  simp only [sample, mulVec, dotProduct, Function.comp_apply, shift_zero,
    Polynomial.coeff_coe, e]
  rw [Fintype.sum_prod_type_right]
  simpa [one_apply] using coeff_taylor_eq_sum_translateMat _ _ (algebraMap ℂ R z) _ (h i) j

private def mid (d m : ℕ) (z : ℂ) (G : Matrix V U R⟦X⟧) (F : Matrix U V R⟦X⟧) :=
  jetMat m F * ((1 ⊗ₖ translateMat m d (algebraMap ℂ R z)) * jetMat d G)

/-- Read a jet vector from a framed polynomial. -/
private lemma play {d : ℕ} (hd : 0 < d) (F₀ : Matrix U V R⟦X⟧)
    (A : Matrix V U R⟦X⟧) (split : F₀ * A = 1) (v : U × Fin d → R) :
    ∃ P : V → R[X], (∀ i, (P i).natDegree ≤ d) ∧
      sample d (F₀ *ᵥ (shift 0 ∘ P)) = v ∧
      ∀ (m : ℕ) (z : ℂ) (F₁ : Matrix U V R⟦X⟧),
        sample m (F₁ *ᵥ (shift z ∘ P)) = mid d m z A F₁ *ᵥ v := by
  let w := jetMat d A *ᵥ v
  let P' (i) := (Polynomial.degreeLTEquiv R d).symm (fun j => w (i,j))
  let P (i) := (P' i).val
  have left : sample d (shift 0 ∘ P) = jetMat d A *ᵥ v := by
    funext ⟨i,j⟩
    rw [sample, Function.comp_apply, shift_zero, Polynomial.coeff_coe]
    exact congrFun ((Polynomial.degreeLTEquiv R d).apply_symm_apply (fun j => w (i,j))) j
  have small (i) : (P i).natDegree < d := by
    by_cases h : P i = 0
    · simpa [h]
    exact (Polynomial.natDegree_lt_iff_degree_lt h).mpr
      (Polynomial.mem_degreeLT.mp (P' i).property)
  refine ⟨P, fun i => (small i).le, ?_, ?_⟩
  · rw [sample_mul, left, mulVec_mulVec, ← jetMat_mul, split, jetMat_one, one_mulVec]
  · intro m z F₁
    rw [sample_mul, sample_shift z m P small, left, mid, mulVec_mulVec, mulVec_mulVec,
      Matrix.mul_assoc]

end

/-! ### The small fixed subspace -/

open OAI.Algebra.PowerSeries
private def listen (d m w : ℕ) (z : ℂ) [Fintype V]
    (F : Matrix U V ℂ⟦X⟧) (e : ℂ⟦X⟧) :
    (V → Polynomial.degreeLT ℂ (w+1)) →ₗ[ℂ] (U × Fin m → ℂ) where
  toFun p := sample m
    (e • (F *ᵥ (shift z ∘ (fun i => Polynomial.X ^ d * (p i).val))))
  map_add' p q := by
    funext
    simp [sample, mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
  map_smul' c p := by
    funext
    simp [sample, mulVec, dotProduct, shift_smul, ← Finset.smul_sum]

private lemma of_gap {p : ℂ[X]} {d w : ℕ}
    (deg : p.natDegree ≤ d + w) (gap : ∀ i < d, p.coeff i = 0) :
    ∃ q : Polynomial.degreeLT ℂ (w+1), p = Polynomial.X ^ d * q.val := by
  obtain ⟨q,rfl⟩ := Polynomial.X_pow_dvd_iff.mpr gap
  refine ⟨⟨q,Polynomial.mem_degreeLT.mpr ?_⟩, rfl⟩
  by_cases h : q = 0
  · simp [h]
  rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) h,
    Polynomial.natDegree_X_pow] at deg
  exact (Polynomial.natDegree_lt_iff_degree_lt h).mp (by omega)

/-! ### Vertical derivatives and τ-coefficients -/

private abbrev Tau := ℂ⟦X⟧
private abbrev here : Tau⟦X⟧ →+* Tau := PowerSeries.map constantCoeff

private lemma at_zero (t : ℕ) (p : Tau) :
    constantCoeff ((derivative (R := ℂ))^[t] p) = t.factorial * coeff t p := by
  induction t generalizing p with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih, coeff_derivative, Nat.factorial_succ]
    push_cast; ring

private lemma here_shift (z : ℂ) (p : Tau[X]) :
    here (shift z p) = shift z (p.map constantCoeff) := by
  suffices here.comp (shift z) =
      (shift z).comp (Polynomial.mapRingHom constantCoeff) from
    DFunLike.congr_fun this p
  apply Polynomial.ringHom_ext <;> simp [shift, here]

private lemma raised (m t : ℕ) (f : U → Tau⟦X⟧) :
    sample m (here ∘ ((coeffDeriv (derivative (R := ℂ)))^[t] ∘ f)) =
      (t.factorial : ℂ) • (coeff t ∘ sample m f) := by
  funext i
  simp [sample, here, coeff_vert, at_zero]

private lemma pickup [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {L : ℕ} {H : Tau[X]} {s : Staff L H V}
    {F₀ : Matrix U V Tau⟦X⟧} {G₀ : Matrix V U Tau⟦X⟧}
    (left : s.Works (derivative (R := ℂ)) 0 F₀ G₀)
    (t n d : ℕ) (v : U × Fin d → ℂ) :
    ∃ p, ∀ {z} {F₁ : Matrix U V Tau⟦X⟧} {G₁}, s.Works (derivative (R := ℂ)) z F₁ G₁ →
      ∀ {e : ℂ⟦X⟧}, e * here (shift z H ^ n) = 1 → ∀ m, 0 < t → t < n →
      (mid d m z G₀ F₁).map (coeff t) *ᵥ v =
        listen d m (n * L) z (F₁.map here) e p := by
  by_cases h : 0 < t ∧ t < n
  swap
  · exact ⟨0, by intros; exact False.elim (h ⟨by assumption, by assumption⟩)⟩
  rcases d.eq_zero_or_pos with rfl | hd
  · have : v = 0 := Subsingleton.elim ..
    exact ⟨0, by simp [this]⟩
  obtain ⟨P,small,stuck,read⟩ := play hd F₀ G₀ left.split (C ∘ v)
  have rigid (i : U) (j : ℕ) (hj : j < d) :
      derivative (R := ℂ) (coeff j ((F₀ *ᵥ (shift 0 ∘ P)) i)) = 0 := by
    change derivative (R := ℂ) (sample d (F₀ *ᵥ _) (i,⟨j,hj⟩)) = 0
    rw [stuck, Function.comp_apply, derivative_C]
  obtain ⟨Q,degree,gap,sound⟩ := Staff.cutaway left small rigid h.1 h.2
  let q := fun i => (Q i).map constantCoeff
  choose p hp using fun i => of_gap (p := q i)
    (Polynomial.natDegree_map_le.trans (degree i))
    (fun j hj => by simp [q, Polynomial.coeff_map, gap i j hj])
  refine ⟨(t.factorial : ℂ)⁻¹ • p, ?_⟩
  intro z F₁ G₁ right e he m _ _
  have phrase :
      here ∘ ((coeffDeriv (derivative (R := ℂ)))^[t] ∘ (F₁ *ᵥ (shift z ∘ P))) =
        e • (F₁.map here *ᵥ (shift z ∘ q)) := by
    have f : shift z ∘ q = here ∘ (shift z ∘ Q) :=
      funext fun i => (here_shift _ _).symm
    rw [f]
    funext i
    rw [Pi.smul_apply, ← RingHom.map_mulVec, sound right, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, map_mul, ← _root_.mul_assoc, he, one_mul]
    rfl
  have col : (mid d m z G₀ F₁).map (coeff t) *ᵥ v =
      coeff t ∘ (mid d m z G₀ F₁ *ᵥ (C ∘ v)) := by
    funext i
    simp [mulVec, dotProduct]
  have nz : (t.factorial : ℂ) ≠ 0 := by exact_mod_cast t.factorial_ne_zero
  rw [col, ← read, map_smul, eq_inv_smul_iff₀ nz, ← raised, phrase, funext hp]
  rfl

open MarkedSystems

variable {A G : Type} [CommRing A] [Group G] [Fintype G]
    {B : PuncturedLineData A} {F : Torsor B.B G} (fr : Kit B F)
    [Fintype U] [DecidableEq U]

-- Jet coherence sounds: as Palette, batch by the analytic ring,
-- then evaluate at points and evaluate jets by Taylor. In particular
-- we reuse that file internally here; roll also adapts its rolls.
-- Compare other such proofs, e.g. Meromorphic.Core (also used below).
private def bar (σ : qbar →+* ℂ) (ρ : G →* Equiv.Perm U)
    (e : F) (d t w : ℕ) : Comb B F fr σ ρ e d t (w+1) where
  jet s z y m := listen d m w z (fr.row ρ (cut B F σ y s)) (slide B F y s e ^ (t+1))
  sounds s z y m q i sit base move := by
    have h : LoopPlot ((y 0).comp (origin B F)) y 0 :=
      ⟨base, sit, (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).congr
        (Filter.EventuallyEq.symm move)⟩
    let Z : analyticAtSubalgebra 0 := ⟨_, analyticAt_const (v := z) |>.add analyticAt_id⟩
    let P j := Polynomial.X ^ d * (q j).val
    let f := h.bundled e ^ (t+1) *
      (fr.row ρ (h.batch σ) *ᵥ (Polynomial.aeval Z ∘ P)) i.1
    have go {R : Type} [CommRing R] [Algebra ℂ R]
        (φ : analyticAtSubalgebra 0 →ₐ[ℂ] R) (v)
        (hv : ∀ l, φ.toRingHom (h.batch σ l) = v l) :
        φ f = φ (h.bundled e) ^ (t+1) *
          (fr.row ρ v *ᵥ (Polynomial.aeval (φ Z) ∘ P)) i.1 := by
      dsimp only [f]
      rw [map_mul, map_pow]
      congr 1
      change φ.toRingHom _ = _
      rw [RingHom.map_mulVec, fr.row_map ρ _ hv]
      rw [Polynomial.aeval_algHom]
      rfl
    have val : f.val = fun x => (z+x)^d * (y x e ^ (t+1) *
        (fr.row ρ (price σ (y x)) *ᵥ (fun j => (q j).val.eval (z+x))) i.1) := by
      funext x
      let φ := (Pi.evalAlgHom ℂ (fun _ => ℂ) x).comp (analyticAtSubalgebra 0).val
      change φ f = _
      rw [go φ _ (h.see σ x)]
      have eval : Polynomial.aeval (φ Z) ∘ P =
          (z+x)^d • (fun j => (q j).val.eval (z+x)) := by
        rw [Polynomial.coe_aeval_eq_eval, show φ Z = z+x from rfl]
        funext; simp [P]
      rw [eval, mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]
      rfl
    have key : taylorSeriesHom 0 (h.bundled e) = slide B F (y 0) s e :=
      DFunLike.congr_fun (h.rolls move) _
    have roll : taylorSeriesHom 0 Z = X + C z := by
      change taylorSeries 0 ((fun _ => z) + id) = _
      rw [taylorSeries_add analyticAt_const analyticAt_id,
        taylorSeries_const, taylorSeries_id, map_zero, add_zero, add_comm]
    rw [← val]
    suffices coeff i.2.val (taylorSeriesHom 0 f) = tcoeff f.val 0 i.2.val by
      rw [← this, go _ _ (h.coat move σ), key, roll]
      rfl
    rw [taylorSeriesHom_apply, coeff_taylorSeries, tcoeff, smul_eq_mul, div_eq_inv_mul]

/-! ### Lift analytic variations -/

open OAI.NumberTheory.Transcendence.Schanuel
open scoped _root_.Topology Matrix.Norms.L2Operator

private lemma sweep_map {R S : Type} [CommRing R] [CommRing S]
    (σ : qbar →+* R) (ρ : G →* Equiv.Perm U)
    (x : F →+* R) (s : R) (d : ℕ) (z : R) (y : F →+* R) (m : ℕ)
    (φ : R →+* S) :
    (sweep B F fr σ ρ x s d z y m).map φ =
      sweep B F fr (φ.comp σ) ρ (φ.comp x) (φ s) d (φ z) (φ.comp y) m := by
  have h := (Lift.weave_map φ d m z 1 (fr.col ρ (cut B F σ x s))
    (fr.row ρ (cut B F σ y s))).symm
  rw [fr.col_map _ _ (cut_map B F σ _ _ φ), fr.row_map _ _ (cut_map B F σ _ _ φ)] at h
  simp only [Lift.weave, map_one, Lift.turn_one, Matrix.mul_assoc] at h
  exact h

private lemma transmit {a b c : Type} [Fintype a] [Fintype b] [Fintype c]
    [DecidableEq c]
    {f : ℂ → Matrix b c ℂ} (h : AnalyticAt ℂ f 0)
    (P : Matrix a b ℂ) (i : ℕ) :
    AnalyticAt ℂ (fun τ => P * f τ) 0 ∧
      tcoeff (fun τ => P * f τ) 0 i = P * tcoeff f 0 i := by
  let g : Matrix b c ℂ →L[ℂ] Matrix a c ℂ :=
    (show Matrix b c ℂ →ₗ[ℂ] Matrix a c ℂ from
      { toFun := fun X => P * X
        map_add' := Matrix.mul_add _
        map_smul' := fun _ _ => Matrix.mul_smul .. }).toContinuousLinearMap
  have an : AnalyticAt ℂ (fun τ => P * f τ) 0 := (g.analyticAt _).comp h
  refine ⟨an, Matrix.ext fun u v => ?_⟩
  rw [Meromorphic.tcoeff_apply an]
  exact (Meromorphic.map_tcoeff h
    ((Matrix.entryLinearMap ℂ ℂ u v).toContinuousLinearMap.comp g) i).symm

private lemma vary [Algebra ℚ A] (ρ : G →* Equiv.Perm U)
    {b : A →+* qbar} {σ : qbar →+* ℂ}
    {x : ℂ → F →+* ℂ} {s : ℂ → ℂ}
    (ax : ∀ u, AnalyticAt ℂ (fun τ => x τ u) 0)
    (as' : AnalyticAt ℂ s 0)
    (base : ∀ᶠ τ in 𝓝 0, LinesUp B F b true σ (x τ)) :
    ∃ (p : F →+* Tau) (δ : Tau),
      LinesUp B F b true (C.comp σ) p ∧ constantCoeff δ = s 0 ∧
      ∀ (z : ℂ) (y : ℂ → F →+* ℂ),
        (∀ u, AnalyticAt ℂ (fun τ => y τ u) 0) →
        (∀ᶠ τ in 𝓝 0,
          (y τ).comp (origin B F) = (x τ).comp (origin B F) ∧
            y τ (coord B F) = x τ (coord B F) + s τ * z) →
        ∃ q : F →+* Tau,
          constantCoeff.comp q = y 0 ∧ q.comp (origin B F) = p.comp (origin B F) ∧
          q (coord B F) = p (coord B F) + δ * C z ∧
          ∀ d m,
            let f := fun τ => sweep B F fr σ ρ (x τ) (s τ) d z (y τ) m
            AnalyticAt ℂ f 0 ∧
            ∀ i, tcoeff f 0 i =
              (sweep B F fr (C.comp σ) ρ p δ d (C z) q m).map (coeff i) := by
  let R := analyticAtSubalgebra (0 : ℂ)
  let g := taylorSeriesHom (0 : ℂ)
  let P : F →+* R := (RingHom.pi x).codRestrict _ ax
  let S : R := ⟨s,as'⟩
  let j := algebraMap ℂ R
  have eq (z) : C z = g.toRingHom (j z) := (g.commutes z).symm
  rw [show C.comp σ = g.toRingHom.comp (j.comp σ) from RingHom.ext fun _ => eq _]
  refine ⟨g.toRingHom.comp P, g.toRingHom S, fun u hu => ?_,
    constantCoeff_taylorSeries 0 s, fun z y ay link => ?_⟩
  · exact taylorSeries_congr (base.mono fun τ ht => ht u hu)
  let Q : F →+* R := (RingHom.pi y).codRestrict _ ay
  rw [eq z]
  refine ⟨g.toRingHom.comp Q,
    RingHom.ext (fun u => constantCoeff_taylorSeries 0 (fun τ => y τ u)), ?_, ?_, ?_⟩
  · exact RingHom.ext fun u =>
      taylorSeries_congr (link.mono fun τ ht => DFunLike.congr_fun ht.1 u)
  · rw [RingHom.comp_apply, RingHom.comp_apply, ← map_mul, ← map_add]
    exact taylorSeries_congr (link.mono fun τ ht => ht.2)
  intro d m f
  let M := sweep B F fr (j.comp σ) ρ P S d (j z) Q m
  have val (i k) : (fun τ => f τ i k) = (M i k).val := by
    funext τ
    let φ := (Pi.evalRingHom _ τ).comp R.val.toRingHom
    exact congrArg (fun N => N i k) (sweep_map fr (j.comp σ) ρ P S d (j z) Q m φ).symm
  have an : AnalyticAt ℂ f 0 := Leakage.analyticAt_l2.mpr fun i k =>
    val i k ▸ (M i k).property
  refine ⟨an, fun i => ?_⟩
  rw [← sweep_map]
  exact Matrix.ext fun u v => by
    rw [Meromorphic.tcoeff_apply an, val]
    rfl

private theorem bank : Bank := by
  intro A G _ _ _ _ _ B F fr
  obtain ⟨L,h,unit,budget⟩ := staffed B F fr (derivative (R := ℂ))
  obtain ⟨e,ee⟩ := isUnit_iff_exists_inv'.mp unit
  refine ⟨Fintype.card fr.I * (L+1),e, ?_⟩
  intro b hr σ U _ _ ρ d t
  let n := t + 1
  have : Module.Finite ℂ ↥(Polynomial.degreeLT ℂ (n*L+1)) :=
    Module.Finite.equiv (Polynomial.degreeLTEquiv ℂ (n*L+1)).symm
  refine ⟨_, bar fr σ ρ e d t (n*L), inferInstance, ?_, ?_⟩
  · simp only [Module.finrank_pi_fintype, (Polynomial.degreeLTEquiv ℂ (n*L+1)).finrank_eq]
    simp
    rw [Nat.add_comm 1 t, mul_assoc (Fintype.card fr.I) (L+1)]
    have size : n * L + 1 ≤ (L+1) * n := by rw [mul_comm (L+1), mul_add, mul_one]; omega
    exact (Nat.mul_le_mul_left _ size).trans (by rw [mul_right_comm])
  intro x s ax an base i v
  obtain ⟨p,δ,line,c0,lift⟩ := vary fr ρ ax an base
  obtain ⟨H,S,works⟩ := budget b hr σ ρ p δ line
  obtain ⟨word,sound⟩ := pickup (works 0 p rfl (by simp)).2 i n d v
  refine ⟨word,?_⟩
  intro z y ay link m W _ _ P
  obtain ⟨q,eq,pq,cq,read⟩ := lift z y ay link
  obtain ⟨key,right⟩ := works z q pq cq
  let g := slide B F (y 0) (s 0)
  have pow : g e ^ n * here (shift z H ^ n) = 1 := by
    rw [key, map_pow, ← RingHom.comp_apply, here, slide_map, eq, c0]
    change g e ^ n * g h ^ n = 1
    rw [← mul_pow, ← map_mul, ee, map_one, one_pow]
  have rollback : constantCoeff.comp ((algebraMap ℂ Tau).comp σ) = σ :=
    RingHom.ext fun _ => constantCoeff_C _
  have pitch :
      (fr.row ρ (cut B F ((algebraMap ℂ Tau).comp σ) q δ)).map here =
        fr.row ρ (cut B F σ (y 0) (s 0)) :=
    fr.row_map _ _ fun j => by rw [here, cut_map, rollback, eq, c0]
  dsimp only
  obtain ⟨ana,tay⟩ := transmit (read d m).1 P i
  refine ⟨ana, fun hi => ?_⟩
  rw [tay, (read d m).2, ← mulVec_mulVec]
  have w := sound right pow m hi.1 (Nat.lt_succ_of_le hi.2)
  rw [pitch] at w
  exact congrArg (P.mulVec) w

private lemma rank_part {ι : Type} [Fintype ι] (S : Finset ℕ)
    {g : ℕ → Matrix ι ι ℂ} {W : Submodule ℂ (ι → ℂ)}
    (h : ∀ i ∈ S, ∀ v, g i *ᵥ v ∈ W) (z : ℂ) :
    (∑ i ∈ S, z^i • g i).rank ≤ Module.finrank ℂ W := by
  apply Submodule.finrank_mono
  rintro _ ⟨v,rfl⟩
  rw [mulVecLin_apply, sum_mulVec]
  exact W.sum_mem fun i hi => by rw [smul_mulVec]; exact W.smul_mem _ (h i hi v)

private theorem main : Thin := by
  intro A G _ _ _ _ _ B F fr
  obtain ⟨L,e,chorus⟩ := bank B F fr
  refine ⟨L,?_⟩
  intro b hr σ U _ _ ρ d m t p₀ q₀
  obtain ⟨w,c,fin,size,song⟩ := chorus b hr σ ρ d t
  let P := (1 : Matrix U U ℂ) ⊗ₖ translateMat d m (-1)
  let f := P.mulVecLin.comp (c.jet (q₀ (coord B F) - p₀ (coord B F)) 1 q₀ m)
  have rk := (LinearMap.finrank_range_le f).trans size
  refine ⟨_,rk,?_⟩
  intro p q ap aq ep eq base T
  let s := fun τ => q τ (coord B F) - p τ (coord B F)
  have ax : AnalyticAt ℂ s 0 := (aq _).sub (ap _)
  have link : ∀ᶠ τ in 𝓝 0,
      (q τ).comp (origin B F) = (p τ).comp (origin B F) ∧
      q τ (coord B F) = p τ (coord B F) + s τ * 1 :=
    base.mono fun τ h => ⟨RingHom.ext fun a => (h.2 a).symm, by simp [s]⟩
  have part := song p s ap ax (base.mono fun _ h => h.1)
  obtain ⟨_,play₀⟩ := part 0 0
  have an : AnalyticAt ℂ T 0 := (play₀ 1 q aq link m P).1
  suffices ∀ i ∈ Set.Icc 1 t, ∀ v, tcoeff T 0 i *ᵥ v ∈ f.range from
    ⟨an,this,fun z => (rank_part (Finset.Icc 1 t)
      (fun i hi => this i (Finset.mem_Icc.mp hi)) z).trans rk⟩
  intro i hi v
  obtain ⟨word,play⟩ := part i v
  refine ⟨word,?_⟩
  have h : tcoeff T 0 i *ᵥ v = P *ᵥ c.jet (s 0) 1 (q 0) m word :=
    (play 1 q aq link m P).2 hi
  rw [h, show s 0 = q₀ (coord B F) - p₀ (coord B F) from by simp [s, ep, eq], eq]
  rfl

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Vary

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

public theorem Bank.of_prerequisites : Bank := Vary.bank
public theorem Thin.of_prerequisites : Thin := Vary.main

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet
