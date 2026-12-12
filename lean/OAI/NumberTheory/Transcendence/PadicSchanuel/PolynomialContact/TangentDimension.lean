module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.PolynomialContact.Statement
import OAI.NumberTheory.Transcendence.PadicSchanuel.GrowthScale.PowerBounds
import OAI.NumberTheory.Transcendence.Shared.Rank
import OAI.NumberTheory.Transcendence.Shared.FieldDerivation

/-!
# Bounding tangent dimension by polynomial contact

Work over the ultraproduct of the fields of the approximants. The tangent
tests use integer polynomials whose complexity is controlled along the
ultrafilter. Their common kernel is tangent to the fixed algebraic locus.
The map `delta`, given by `dlog y - dz`, sends that kernel into the kernel
of the relation rows. A derivation moving an exponential coordinate and
annihilating the integer sequences yields the strict dimension bound by
transversality. Finite dimensionality then gives the required finite system
of equations.

The derivation argument adapts the one used for complex Schanuel in
`OAI.NumberTheory.Transcendence.Schanuel.Approximation`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.PolynomialContact

open MvPolynomial Filter OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open scoped MvPolynomialNorm

variable {n : ℕ}

/-! ## The transversality argument -/

section

variable {K : Type} [Field K]
  (J : Finset (Fin n)) (r : ↥(Jᶜ) → Fin n → K)
  (hp : ∀ j, r j j ≠ 0) (hd : ∀ j k : ↥(Jᶜ), j ≠ k → r j k = 0)
include hp hd

lemma unique {v w : Fin n → K} (hv : ∀ j, r j ⬝ᵥ v = 0) (hw : ∀ j, r j ⬝ᵥ w = 0)
    (hvw : ∀ k : J, v k = w k) : v = w := by
  funext k
  by_cases h : k ∈ J
  · exact hvw ⟨k, h⟩
  let j : ↥(Jᶜ) := ⟨k, Finset.mem_compl.mpr h⟩
  apply sub_eq_zero.mp
  refine (mul_eq_zero.mp ?_).resolve_left (hp j)
  have : r j ⬝ᵥ (v - w) = 0 := by rw [dotProduct_sub, hv, hw, sub_self]
  rw [dotProduct, Fintype.sum_eq_single k] at this
  · exact this
  intro k' hne
  by_cases h' : k' ∈ J
  · rw [Pi.sub_apply, show v k' = _ from hvw ⟨k', h'⟩, sub_self, mul_zero]
  apply mul_eq_zero_of_left
  exact hd j ⟨k', Finset.mem_compl.mpr h'⟩ (fun e => hne (congrArg Subtype.val e.symm))

/-- A space of tangents containing the direction of the derivation maps into
the kernel of the relation rows. Transversality makes the map injective
and supplies an element outside its image, giving the strict dimension bound. -/
lemma dimension [CharZero K]
    {x : Coord n → K} (hx : Transverse x)
    (D : Derivation ℚ K K) (hm : ∃ k, D (x (.inl k)) ≠ 0)
    (hr : ∀ j k, D (r j k) = 0)
    (V : Submodule K (Coord n → K)) (move : D ∘ x ∈ V)
    (tan : ∀ v ∈ V, IsTangent x v)
    (dir : ∀ v ∈ V, ∀ j, r j ⬝ᵥ delta x v = 0) :
    Module.finrank K V < J.card := by
  let f : V →ₗ[K] (J → K) := {
    toFun v k := delta x v k
    map_add' v w := by ext; simp [delta, add_div, add_sub_add_comm]
    map_smul' a v := by ext; simp [delta, mul_div_assoc, mul_sub]
  }
  have inj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr fun v hv => Subtype.ext ?_
    refine hx.inj _ (tan v v.prop) (unique J r hp hd (dir _ v.prop) (by simp) ?_)
    exact congrFun hv
  obtain ⟨w, hw, miss⟩ := hx.miss D hm r hr (dir _ move)
  have ne : f.range ≠ ⊤ := by
    intro e
    obtain ⟨v, hv⟩ := LinearMap.range_eq_top.mp e (fun k => w k)
    exact miss v (tan v v.prop) (unique J r hp hd (dir _ v.prop) hw (congrFun hv))
  simpa only [LinearMap.finrank_range_of_inj inj, Module.finrank_pi, Fintype.card_coe] using
    Submodule.finrank_lt ne

end

/-! ## Extracting finitely many tangent equations -/

lemma finite_system {K σ T : Type} [Field K] [Fintype σ] (g : T → σ → K) :
    ∃ (w : ℕ) (t : Fin w → T), ∀ v,
      v ∈ (Matrix.of (g ∘ t)).mulVecLin.ker ↔ ∀ s, g s ⬝ᵥ v = 0 := by
  let V (w : ℕ) (t : Fin w → T) := (Matrix.of (g ∘ t)).mulVecLin.ker
  let S := {X | ∃ w t, V w t = X}
  obtain ⟨_, ⟨w, t, rfl⟩, h⟩ := Submodule.finrank_strictMono.wellFoundedLT.exists_minimal
    S ⟨_, 0, Fin.elim0, rfl⟩
  refine ⟨w, t, fun v => ⟨fun hv s => ?_, fun h => LinearMap.mem_ker.mpr
    (funext fun i => h (t i))⟩⟩
  let t' : Fin (w+1) → T := Fin.cons s t
  have le : V _ t' ≤ V w t := by
    intro u hu
    refine LinearMap.mem_ker.mpr (funext fun i => ?_)
    exact congrFun (LinearMap.mem_ker.mp hu) i.succ
  exact congrFun (LinearMap.mem_ker.mp (h ⟨_, t', rfl⟩ le hv)) 0

variable {I : Type}

lemma eventually_rank_ge_of_matrixGerm {m k : Type} [Fintype m] [Fintype k] {L : Type} [Field L]
    (u : Ultrafilter I) (A : I → Matrix m k L) {r : ℕ}
    (h : r ≤ (matrixGerm u A).rank) :
    ∀ᶠ i in u, r ≤ (A i).rank := by
  obtain ⟨f, g, h⟩ := (Matrix.le_rank_iff_minor ..).mp h
  let N := Matrix.of fun j l i => A i (f j) (g l)
  have : ∀ᶠ i in u, N.det i ≠ 0 := by
    refine Ultrafilter.eventually_not.mpr fun h' => h <|
      ((Germ.coeRingHom (R := L) u.toFilter).map_det N).symm.trans (Germ.coe_eq.mpr h')
  filter_upwards [this] with i hi
  exact (Matrix.le_rank_iff_minor ..).mpr
    ⟨f, g, fun e => hi (((Pi.evalRingHom (fun _ => L) i).map_det N).trans e)⟩

-- The coefficient norm itself can have subpower growth for these tests.
structure Test (c : GrowthScale I) (b : I → Coord n → ℂ) where
  f : I → MvPolynomial (Coord n) ℤ
  degree : c.Sub (fun i => ((f i).totalDegree : ℝ))
  size : c.Sub (fun i => ‖f i‖)
  vanish : ∀ᶠ i in c.U, aeval (b i) (f i) = 0

variable {c : GrowthScale I} {b : I → Coord n → ℂ}

def Test.gradient (s : Test c b) (j : Coord n) : UltraGerm c.U ℂ :=
  seqGerm c.U (fun i => aeval (b i) (pderiv j (s.f i)))

/-- Tangency to every test polynomial. -/
def SatisfiesTangentTests (c : GrowthScale I) (b : I → Coord n → ℂ) (v : Coord n → UltraGerm c.U ℂ) : Prop :=
  ∀ s : Test c b, s.gradient ⬝ᵥ v = 0

/-- If the common tangent space in the ultraproduct has dimension less than `h`,
a finite collection of the equations gives the required Jacobian rank bound
eventually along the ultrafilter. -/
lemma exists_boundedJacobianSystem {h : ℕ} (dim : ∀ V : Submodule (UltraGerm c.U ℂ) (Coord n → UltraGerm c.U ℂ),
    (∀ v, v ∈ V ↔ SatisfiesTangentTests c b v) → Module.finrank (UltraGerm c.U ℂ) V < h) :
    Nonempty (BoundedJacobianSystem c h b) := by
  obtain ⟨w, t, ht⟩ := finite_system (fun s : Test c b => s.gradient)
  let f i j := (t j).f i
  let A i := BoundedJacobianSystem.jacobian (f i) (b i)
  let B := matrixGerm c.U A
  have d := dim B.mulVecLin.ker ht
  have d' : Fintype.card (Coord n) ≤ B.rank + (h-1) := by
    rw [← Module.finrank_pi (UltraGerm c.U ℂ), ← B.mulVecLin.finrank_range_add_finrank_ker]
    exact Nat.add_le_add_left (by omega) _
  refine ⟨{
    w := w
    f := f
    degree j := (t j).degree
    size j := ?_
    vanish := eventually_all.mpr fun j => (t j).vanish
    high := (eventually_rank_ge_of_matrixGerm c.U A le_rfl).mono fun _ hi => d'.trans (Nat.add_le_add_right hi _)
  }⟩
  refine (t j).size.of_le (.of_forall fun i => ⟨Real.log_nonneg
    (le_add_of_nonneg_right (norm_nonneg _)), ?_⟩)
  exact (Real.log_le_sub_one_of_pos (by positivity)).trans (add_sub_cancel_left ..).le

/-! ## Tangent to the fixed algebraic locus -/

def vec {σ : Type} (c : GrowthScale I) (x : I → σ → ℂ) (j : σ) : UltraGerm c.U ℂ :=
  seqGerm c.U (fun i => x i j)

lemma vec_surj {σ : Type} : Function.Surjective (vec (σ := σ) c) :=
  fun v => ⟨fun i j => (Quotient.out (v j)) i, funext fun _ => Quotient.out_eq _⟩

lemma vec_dot {σ : Type} [Fintype σ] {x y : I → σ → ℂ} :
    vec c x ⬝ᵥ vec c y = 0 ↔ ∀ᶠ i in c.U, x i ⬝ᵥ y i = 0 := by
  change (∑ j, Germ.coeRingHom c.U.toFilter (fun i => x i j * y i j)) = 0 ↔ _
  rw [← map_sum]
  refine Germ.coe_eq.trans ?_
  simp only [EventuallyEq, Finset.sum_apply, dotProduct]

lemma eval_fixed (c : GrowthScale I) (b : I → Coord n → ℂ) (P : MvPolynomial (Coord n) ℤ) :
    aeval (vec c b) P = seqGerm c.U (fun i => aeval (b i) P) := by
  induction P using MvPolynomial.induction_on with
  | C => simp
  | add _ _ hp hq => simp only [map_add, hp, hq]; rfl
  | mul_X _ _ hp => simp only [map_mul, hp, aeval_X]; rfl

lemma eval_iff {P : MvPolynomial (Coord n) ℤ} :
    aeval (vec c b) P = 0 ↔ ∀ᶠ i in c.U, aeval (b i) P = 0 := by
  rw [eval_fixed]
  exact Germ.coe_eq

lemma SatisfiesTangentTests.tangent {v} (hv : SatisfiesTangentTests c b v) :
    IsTangent (vec c b) v := by
  intro P hp
  simp only [eval_fixed]
  exact hv ⟨fun _ => P, c.sub_const _, c.sub_const _, eval_iff.mp hp⟩

lemma satisfiesTangentTests_vec {v} :
    SatisfiesTangentTests c b (vec c v) ↔
      ∀ s : Test c b, ∀ᶠ i in c.U, (∑ j, aeval (b i) (pderiv j (s.f i)) * v i j) = 0 :=
  forall_congr' fun s => vec_dot (x := fun i j => aeval (b i) (pderiv j (s.f i)))

/-! ## A derivation passing all tangent tests -/

local instance (u : Ultrafilter I) : CharZero (UltraGerm u ℂ) :=
  charZero_of_injective_ringHom (constGerm u).injective

-- Use the canonical field algebra.
local instance (u : Ultrafilter I) : Module ℚ (UltraGerm u ℂ) := Algebra.toModule

def motion (u : Ultrafilter I) (D : I → Derivation ℚ ℂ ℂ) :
    Derivation ℚ (UltraGerm u ℂ) (UltraGerm u ℂ) :=
  let f : UltraGerm u ℂ →+ UltraGerm u ℂ := {
    toFun := Germ.map₂ (fun i x => D i x) (seqGerm u id)
    map_zero' := Germ.coe_eq.mpr (.of_forall (fun i => map_zero (D i)))
    map_add' x y := by
      induction x, y using Germ.inductionOn₂
      exact Germ.coe_eq.mpr (.of_forall (fun i => map_add (D i) ..))
  }
  Derivation.mk' { f with map_smul' := map_rat_smul f } (by
    intro x y
    induction x, y using Germ.inductionOn₂
    exact Germ.coe_eq.mpr (.of_forall (fun i => (D i).leibniz ..)))

lemma chain (D : Derivation ℚ ℂ ℂ) (x : Coord n → ℂ) (P : MvPolynomial (Coord n) ℤ) :
    ∑ j, aeval x (pderiv j P) * D (x j) = D (aeval x P) := by
  induction P using MvPolynomial.induction_on with
  | C => simp
  | add _ _ hp hq => simp only [map_add, add_mul, Finset.sum_add_distrib, hp, hq]
  | mul_X _ _ hp =>
    simp [Derivation.leibniz, pderiv_X, Pi.single_apply, apply_ite, add_mul,
      Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hp]

/-- A derivation moving one coordinate and annihilating the integer sequences. -/
lemma move {k} (hk : ∀ᶠ i in c.U, Transcendental ℚ (b i k)) :
    ∃ D : Derivation ℚ (UltraGerm c.U ℂ) (UltraGerm c.U ℂ), D (vec c b k) ≠ 0 ∧
      (∀ q : I → ℤ, D (seqGerm c.U (fun i => (q i : ℂ))) = 0) ∧
      SatisfiesTangentTests c b (D ∘ vec c b) := by
  have existsD (i : I) (hi : Transcendental ℚ (b i k)) :
      ∃ D : Derivation ℚ ℂ ℂ, D (b i k) ≠ 0 :=
    not_forall.mp fun h => hi (FieldDerivation.isAlgebraic_iff_deriv_zero.mpr h)
  choose! D hD using existsD
  refine ⟨motion c.U D, ?_, ?_, ?_⟩
  · change seqGerm c.U (fun i => D i (b i k)) ≠ 0
    intro e
    obtain ⟨i, hi, hi'⟩ := (hk.and (Germ.coe_eq.mp e)).exists
    exact hD i hi hi'
  · exact fun q => Germ.coe_eq.mpr (.of_forall fun i => (D i).map_intCast (q i))
  · change SatisfiesTangentTests c b (vec c (fun i j => D i (b i j)))
    refine satisfiesTangentTests_vec.mpr fun s => s.vanish.mono fun i hi => ?_
    rw [chain, hi, map_zero]

/-! ## Equations from a relation row -/

def exponent (q : Fin n → ℤ) : Coord n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (fun k => (q k).toNat) (fun _ => 0))

def term (q : Fin n → ℤ) : MvPolynomial (Coord n) ℤ :=
  monomial (exponent q) 1

lemma eval_term {x : Coord n → ℂ} (q : Fin n → ℤ) :
    aeval x (term q) = ∏ k, x (.inl k) ^ (q k).toNat := by
  rw [term, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp),
    Fintype.prod_sum_type]
  simp [exponent]

lemma cut {x : Coord n → ℂ} (hx : ∀ j, x j ≠ 0)
    {q : Fin n → ℤ} (hq : ∏ k, x (.inl k) ^ q k = 1) :
    aeval x (term q) = aeval x (term (-q)) := by
  rw [eval_term, eval_term, ← one_mul (∏ k, x (.inl k) ^ ((-q) k).toNat),
    ← hq, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hx _), Pi.neg_apply]
  congr 1
  omega

lemma slope {x : Coord n → ℂ} (hx : ∀ j, x j ≠ 0)
    {q : Fin n → ℤ} (hq : ∏ k, x (.inl k) ^ q k = 1)
    {v : Coord n → ℂ} (hv : ∑ j, aeval x (pderiv j (term q - term (-q))) * v j = 0) :
    ∑ k, (q k : ℂ) * (v (.inl k) / x (.inl k)) = 0 := by
  have part j t :
      aeval x (pderiv j (term t)) = exponent t j * aeval x (term t) / x j := by
    rw [eq_div_iff (hx j), mul_comm, ← aeval_X (R := ℤ) x j, ← map_mul, term,
      X_mul_pderiv_monomial, map_nsmul, nsmul_eq_mul]
  have sub k : ((q k).toNat : ℂ) - ((-q k).toNat : ℂ) = q k := by
    exact_mod_cast show ((q k).toNat : ℤ) - ((-q k).toNat : ℤ) = q k by omega
  simp only [map_sub, part, ← cut hx hq, ← sub_div, ← sub_mul, Fintype.sum_sum_type] at hv
  simp [exponent, sub] at hv
  have ne : aeval x (term q) ≠ 0 := by
    rw [eval_term]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (hx _)
  apply (mul_eq_zero.mp ?_).resolve_left ne
  rw [Finset.mul_sum, ← hv]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma cut_degree (q : Fin n → ℤ) :
    ((term q - term (-q)).totalDegree : ℝ) ≤ ∑ k, ‖q k‖ := by
  have one (t : Fin n → ℤ) : ((term t).totalDegree : ℝ) ≤ ∑ k, ‖t k‖ := by
    rw [term, totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (by simp),
      Fintype.sum_sum_type]
    simp [exponent]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Int.norm_eq_abs]
    exact_mod_cast show ((t k).toNat : ℤ) ≤ |t k| by
      rw [abs_eq_max_neg]; omega
  refine (Nat.cast_le.mpr (totalDegree_sub ..)).trans ?_
  rw [Nat.cast_max]
  exact max_le (one q) (by simpa using one (-q))

def linear (q : Fin n → ℤ) : MvPolynomial (Coord n) ℤ :=
  ∑ k, C (q k) * (X (.inr k) - 1)

lemma linear_degree (q : Fin n → ℤ) : ((linear q).totalDegree : ℝ) ≤ 1 := by
  norm_cast
  refine totalDegree_finsetSum_le fun _ _ => (totalDegree_mul ..).trans ?_
  rw [totalDegree_C, zero_add]
  exact (totalDegree_sub ..).trans (by simp)

lemma linear_size (q : Fin n → ℤ) : ‖linear q‖ ≤ (∑ k, ‖q k‖) * 2 := by
  rw [Finset.sum_mul]
  refine norm_sum_le_of_le _ (fun _ _ => (norm_mul_le ..).trans ?_)
  rw [norm_C]
  exact mul_le_mul_of_nonneg_left
    ((norm_sub_le ..).trans (by rw [norm_one, norm_X]; norm_num)) (norm_nonneg _)

lemma linear_slope {x v : Coord n → ℂ} {q : Fin n → ℤ}
    (hv : ∑ j, aeval x (pderiv j (linear q)) * v j = 0) :
    ∑ k, (q k : ℂ) * v (.inr k) = 0 := by
  simpa [linear, Fintype.sum_sum_type, pderiv_X, Pi.single_apply, apply_ite] using hv

/-- The two test equations associated with a relation row force
the image under `delta` of a common tangent to lie in that row's kernel. -/
lemma Rows.direction {J r} (hr : Rows c b J r)
    (hb : ∀ᶠ i in c.U, ∀ j, b i j ≠ 0) {v} (hv : SatisfiesTangentTests c b v) (j) :
    vec c (fun i k => (r i j k : ℂ)) ⬝ᵥ delta (vec c b) v = 0 := by
  obtain ⟨w, rfl⟩ := vec_surj v
  rw [satisfiesTangentTests_vec] at hv
  have hs : c.Sub (fun i => ∑ k, ‖r i j k‖) :=
    GrowthScale.rate_sum fun k _ => (hr.small j k).norm
  let y : Test c b := {
    f i := term (r i j) - term (-r i j)
    degree := hs.of_le (.of_forall fun _ => ⟨Nat.cast_nonneg _, cut_degree _⟩)
    size := (c.sub_const 2).of_le (.of_forall fun _ =>
      ⟨norm_nonneg _, (norm_sub_le ..).trans (by norm_num [term, norm_monomial])⟩)
    vanish := (hb.and hr.y).mono fun i h => by rw [map_sub, cut h.1 (h.2 j), sub_self]
  }
  let z : Test c b := {
    f i := linear (r i j)
    degree := (c.sub_const 1).of_le (.of_forall fun _ => ⟨Nat.cast_nonneg _, linear_degree _⟩)
    size := (hs.mul_const 2).of_le (.of_forall fun _ => ⟨norm_nonneg _, linear_size _⟩)
    vanish := hr.z.mono fun i h => by simpa [linear] using h j
  }
  refine (vec_dot (y := fun i => delta (b i) (w i))).mpr ?_
  filter_upwards [hb, hr.y, hv y, hv z] with i hb hr hy hz
  simp only [dotProduct, delta, mul_sub, Finset.sum_sub_distrib]
  rw [slope hb (hr j) hy, linear_slope hz, sub_self]

/-! ## The contact estimate -/

public theorem holds : PolynomialContact := by
  rintro I c p n _ z hz b hb same ⟨k, hk⟩ J r hr
  have hx : Transverse (vec c b) := hz.transverse _ fun P =>
    eval_iff.trans ((eventually_congr (same P)).trans eventually_const)
  obtain ⟨D, hD, kill, straight⟩ := move hk
  apply exists_boundedJacobianSystem
  intro V hV
  refine dimension J (fun j => vec c (fun i l => (r i j l : ℂ))) ?_ ?_
    hx D ⟨k, hD⟩ (fun j l => kill (fun i => r i j l)) V ((hV _).mpr straight)
    (fun v hv => ((hV v).mp hv).tangent)
    (fun v hv => hr.direction hb ((hV v).mp hv))
  · intro j e
    obtain ⟨i, hi, hi'⟩ := (hr.pivot.and (Germ.coe_eq.mp e)).exists
    exact Int.cast_ne_zero.mpr (hi j) hi'
  · intro j l h
    exact Germ.coe_eq.mpr (hr.diagonal.mono fun _ hi => Int.cast_eq_zero.mpr (hi j l h))

end OAI.NumberTheory.Transcendence.PadicSchanuel.PolynomialContact
