module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.SystemsCalc
import OAI.NumberTheory.Transcendence.Shared.SpecCycle
public import OAI.NumberTheory.Transcendence.Arith.Geometry.Hermite


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.Test

open Arith.Local Set Module
open scoped Topology

section

variable {G F : Type*} [Group G] [Field F]

/-- Right translation -/
def right (g : G) : (G → F) →ₗ[F] (G → F) where
  toFun f x := f (x * g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma right_apply (g : G) (f : G → F) (x : G) :
    right g f x = f (x * g) := rfl

def transSpan (f : G → F) : Submodule F (G → F) :=
  Submodule.span F (range fun g => right g f)

/-- Orbit-rank bound. -/
def Low (f : G → F) (d : ℕ) : Prop :=
  FiniteDimensional F (transSpan f) ∧ finrank F (transSpan f) ≤ d

lemma right_mem_transSpan (f : G → F) (g : G) : right g f ∈ transSpan f :=
  Submodule.subset_span ⟨g, rfl⟩

lemma Low.of_mem {f : G → F} {d : ℕ} (U : Submodule F (G → F))
    [FiniteDimensional F U] (h : finrank F U ≤ d) (hf : ∀ g, right g f ∈ U) : Low f d := by
  have hle : transSpan f ≤ U := Submodule.span_le.mpr (by rintro _ ⟨g, rfl⟩; exact hf g)
  exact ⟨Submodule.finiteDimensional_of_le hle, (Submodule.finrank_mono hle).trans h⟩

lemma Low.smul {f : G → F} {d : ℕ} (h : Low f d) (c : F) : Low (c • f) d := by
  have := h.1
  refine Low.of_mem _ h.2 fun g => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (right_mem_transSpan _ _)

lemma Low.sub {f g : G → F} {d e : ℕ} (hf : Low f d) (hg : Low g e) :
    Low (f - g) (d + e) := by
  have := hf.1
  have := hg.1
  apply Low.of_mem (transSpan f ⊔ transSpan g)
  · apply le_trans _ (add_le_add hf.2 hg.2)
    rw [← Submodule.finrank_sup_add_finrank_inf_eq]
    exact Nat.le_add_right ..
  · intro x
    rw [map_sub]
    exact sub_mem (Submodule.mem_sup_left (right_mem_transSpan _ _))
      (Submodule.mem_sup_right (right_mem_transSpan _ _))

end

section

variable {X F : Type*} [TopologicalSpace X] [CompactSpace X] [NormedField F]

private lemma norming {f : X → F} (hf : Continuous f) (h : f ≠ 0) :
    ∃ (c : F) (x : X), (c • f) x = 1 ∧ ∀ y, ‖(c • f) y‖ ≤ 1 := by
  obtain ⟨z, hz⟩ : ∃ z, f z ≠ 0 := by
    by_contra! hn
    exact h (funext hn)
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn ⟨z, trivial⟩ hf.norm.continuousOn
  have pos : 0 < ‖f x‖ := lt_of_lt_of_le (norm_pos_iff.mpr hz) (hx trivial)
  refine ⟨(f x)⁻¹, x, inv_mul_cancel₀ (norm_pos_iff.mp pos), fun y => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, inv_mul_le_iff₀ pos, mul_one]
  exact hx trivial

open IsUltrametricDist

variable [IsUltrametricDist F]

/-- Pick norm-determining sample points for a nonarchimedean function space U. -/
private lemma samples (d : ℕ) (U : Submodule F (X → F)) [FiniteDimensional F U]
    (hd : finrank F U ≤ d) (hc : ∀ f ∈ U, Continuous f) :
    ∃ s : Finset X, s.card ≤ d ∧ ∀ f ∈ U, (∀ x ∈ s, ‖f x‖ < 1) → ∀ x, ‖f x‖ < 1 := by
  classical
  induction d using Nat.strong_induction_on generalizing U with | h d ih =>
  by_cases hu : U = ⊥
  · subst U
    exact ⟨∅, by simp⟩
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hu
  obtain ⟨c, x, he, hb⟩ := norming (hc v hv) hv0
  let V := U ⊓ LinearMap.ker (LinearMap.proj x)
  have lt : V < U := by
    refine lt_of_le_not_ge inf_le_left fun h => ?_
    have : (c • v) x = 0 := (h (U.smul_mem c hv)).2
    exact one_ne_zero (he.symm.trans this)
  have := Submodule.finiteDimensional_of_le lt.le
  have rd := (Submodule.finrank_lt_finrank_of_lt lt).trans_le hd
  obtain ⟨s, hs, H⟩ := ih _ rd V le_rfl (fun f hf => hc f hf.1)
  refine ⟨insert x s, (Finset.card_insert_le ..).trans (by omega), fun f hf hf' y => ?_⟩
  let g := f x • (c • v)
  have hg (z) : ‖g z‖ < 1 := by
    rw [show g z = f x * (c • v) z from rfl, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hb z)).trans_lt (hf' x (by simp))
  have key : f - g ∈ V := by
    refine ⟨sub_mem hf (U.smul_mem _ (U.smul_mem _ hv)), ?_⟩
    change f x - f x * (c • v) x = 0
    rw [he, mul_one, sub_self]
  rw [← sub_add_cancel f g, Pi.add_apply]
  refine (norm_add_le_max ..).trans_lt (max_lt (H _ key ?_ y) (hg y))
  intro z hz
  rw [Pi.sub_apply, sub_eq_add_neg]
  exact (norm_add_le_max ..).trans_lt
    (max_lt (hf' z (Finset.mem_insert_of_mem hz)) (by simpa using hg z))

end

section

variable {G : Type*} [Group G] {ℓ : Nat.Primes}

/-- Stabilizer of reduction. -/
private def stab (f : G → ℚ_[ℓ]) : Subgroup G where
  carrier := {g | ∀ x, dist (f x) (f (x * g)) < 1}
  one_mem' := by intro x; simp
  mul_mem' := by
    intro a b ha hb x
    rw [← mul_assoc]
    exact (_root_.dist_triangle_max _ (f (x * a)) _).trans_lt (max_lt (ha _) (hb _))
  inv_mem' := by
    intro a ha x
    rw [dist_comm]
    simpa using ha (x * a⁻¹)

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

private lemma small_stab {f : G → ℚ_[ℓ]} (hc : Continuous f)
    (hb : ∀ g, ‖f g‖ ≤ 1) {d : ℕ} (h : Low f d) :
    IsOpen (stab f : Set G) ∧ (stab f).index ≤ ℓ.val ^ d := by
  have := h.1
  have hc' : ∀ f' ∈ transSpan f, Continuous f' := by
    intro f' hf
    induction hf using Submodule.span_induction with
    | mem _ hh =>
      obtain ⟨g, rfl⟩ := hh
      exact hc.comp (continuous_id.mul continuous_const)
    | zero => exact continuous_const
    | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
    | smul _ _ _ h => exact continuous_const.smul h
  obtain ⟨s, hs, hd⟩ := samples d _ h.2 hc'
  have key (a b : G) (hab : ∀ x ∈ s, ‖f (x * a) - f (x * b)‖ < 1) : a⁻¹ * b ∈ stab f := by
    intro x
    simpa [dist_eq_norm, ← mul_assoc] using
      hd _ (sub_mem (right_mem_transSpan f a) (right_mem_transSpan f b)) hab (x * a⁻¹)
  constructor
  · refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
    have : ∀ᶠ g in 𝓝 (1 : G), ∀ x ∈ (s : Set G), ‖f (x * 1) - f (x * g)‖ < 1 := by
      rw [Filter.eventually_all_finite s.finite_toSet]
      intro x _
      exact (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
    filter_upwards [this] with g hg
    simpa using key 1 g hg
  · let z (x) : ℤ_[ℓ] := ⟨f x, hb x⟩
    let encode (a : G ⧸ stab f) (x : s) := PadicInt.toZMod (z (x.val * Quotient.out a))
    have inj : Function.Injective encode := by
      intro a b hab
      rw [← Quotient.out_eq a, ← Quotient.out_eq b]
      refine QuotientGroup.eq.mpr (key _ _ (fun x hx => ?_))
      change ‖z _ - z _‖ < 1
      rw [PadicInt.norm_lt_one_iff_dvd, ← Ideal.mem_span_singleton,
        ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
        RingHom.mem_ker, map_sub, sub_eq_zero]
      exact congrFun hab ⟨x, hx⟩
    refine (Nat.card_le_card_of_injective _ inj).trans ?_
    rw [Nat.card_fun, Nat.card_eq_fintype_card, ZMod.card,
        Nat.card_eq_fintype_card, Fintype.card_coe]
    exact Nat.pow_le_pow_right ℓ.property.pos hs

/-- I-invariance for functions. -/
def invSub (I : Set G) : Submodule ℚ_[ℓ] (G → ℚ_[ℓ]) where
  carrier := {f | Continuous f ∧ ∀ i ∈ I, ∀ x, f (x * i) = f x}
  zero_mem' := ⟨continuous_const, fun _ _ _ => rfl⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, fun i hi x => congrArg₂ (·+·) (hf.2 i hi x) (hg.2 i hi x)⟩
  smul_mem' c _ hf := ⟨continuous_const.smul hf.1, fun i hi x => congrArg (c • ·) (hf.2 i hi x)⟩

def Testable (ℓ : Nat.Primes) (I D : Set G) : Prop :=
  ∀ d, ∃ s : Finset D, ∀ f : G → ℚ_[ℓ], f ∈ invSub I → Low f d → (∀ g ∈ s, f g = 0) → f = 0

theorem testable (ℓ : Nat.Primes) (I D : Set G) (hD : Dense D)
    (hm : ∀ d, {H : Subgroup G | IsOpen (H : Set G) ∧ H.index ≤ d ∧ I ⊆ ↑H}.Finite) :
    Testable ℓ I D := by
  intro d
  let S := {H : Subgroup G | IsOpen (H : Set G) ∧ H.index ≤ ℓ.val ^ d ∧ I ⊆ ↑H}
  let U : Set G := ⋂ H ∈ S, (H : Set G)
  have openU : IsOpen U := (hm _).isOpen_biInter fun _ h => h.1
  have oneU : (1 : G) ∈ U := mem_iInter₂.mpr fun H _ => H.one_mem
  let V (g : D) := (fun x => x⁻¹ * g.val) ⁻¹' U
  have cover : univ ⊆ ⋃ g, V g := by
    intro x _
    obtain ⟨g, hg, hgD⟩ := hD.inter_open_nonempty ((x⁻¹ * ·) ⁻¹' U)
      (openU.preimage (by fun_prop)) ⟨x, by simpa⟩
    exact mem_iUnion.mpr ⟨⟨g, hgD⟩, hg⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V
    (fun _ => openU.preimage (by fun_prop)) cover
  refine ⟨s, fun f hf hr htest => ?_⟩
  by_contra hn
  obtain ⟨c, x, hx, hb⟩ := norming hf.1 hn
  have hc := (invSub I).smul_mem c hf
  obtain ⟨ho, hi⟩ := small_stab hc.1 hb (hr.smul c)
  have hstab : stab (c • f) ∈ S :=
    ⟨ho, hi, fun i hi y => by rw [hc.2 i hi y]; simp⟩
  obtain ⟨g, hg, hgx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  have hh : x⁻¹ * g.val ∈ stab (c • f) :=
    mem_iInter₂.mp (show x⁻¹ * g.val ∈ U from hgx) _ hstab
  have := hh x
  rw [hx, mul_inv_cancel_left, Pi.smul_apply, htest g hg, smul_zero] at this
  simp at this

omit [IsTopologicalGroup G] [CompactSpace G] in
lemma Testable.fd {I D : Set G} (h : Testable ℓ I D) (U : Submodule ℚ_[ℓ] (G → ℚ_[ℓ]))
    (hu : U ≤ invSub I) (d) (hd : ∀ f ∈ U, Low f d) :
    FiniteDimensional ℚ_[ℓ] U := by
  obtain ⟨s, hs⟩ := h d
  let φ : U →ₗ[ℚ_[ℓ]] (s → ℚ_[ℓ]) :=
    { toFun := fun f g => f.val g.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine .of_injective φ ((injective_iff_map_eq_zero φ).mpr fun f hf => ?_)
  exact Subtype.ext (hs _ (hu f.prop) (hd _ f.prop) fun g hg => congrFun hf ⟨g, hg⟩)

omit [IsTopologicalGroup G] [CompactSpace G] in
lemma Testable.finite {I D : Set G} (h : Testable ℓ I D)
    (u : Set (G → ℚ_[ℓ])) (d) (hu : ∀ f ∈ u, f ∈ invSub I ∧ Low f d)
    (ht : ∀ g ∈ D, ((· g) '' u).Finite) :
    u.Finite := by
  obtain ⟨s, hs⟩ := h (d + d)
  apply Set.Finite.of_finite_image (f := fun f (g : s) => f g.val)
  · apply (Set.Finite.pi' (fun g : s => ht _ g.val.prop)).subset
    rintro _ ⟨f, hf, rfl⟩ g
    exact ⟨f, hf, rfl⟩
  · intro f hf g hg he
    obtain ⟨hf₁, hf₂⟩ := hu f hf
    obtain ⟨hg₁, hg₂⟩ := hu g hg
    exact sub_eq_zero.mp (hs _ (sub_mem hf₁ hg₁) (hf₂.sub hg₂)
      fun x hx => sub_eq_zero.mpr (congrFun he ⟨x, hx⟩))

end

section

variable {K : IntermediateField ℚ ℂ}

/-- Geometric Frobenii at good pointed places. -/
def frobenii (S : Ramification K) : Set (GK K) :=
  {g | ∃ p ι, ¬ S.bad p ι ∧ IsGeoFrobK K ι g}

theorem numberField [NumberField K] [Arith.Hermite] [FrobeniusDensity]
    (ℓ : Nat.Primes) (S : Ramification K) :
    Testable ℓ S.inertia (frobenii S) := by
  apply testable
  · refine (FrobeniusDensity.dense K _ S.bounded).mono ?_
    rintro g ⟨p, hp, ι, -, hg⟩
    exact ⟨p, ι, hp ι, hg⟩
  · intro d
    obtain ⟨b, hb⟩ := ((Filter.eventually_cofinite.mp S.bounded).image (·.val)).exists_le
    apply (Arith.Hermite.finite K b d).subset
    rintro H ⟨ho, hi, hh⟩
    refine ⟨ho, hi, fun p hp ι g hg => hh ⟨p, ι, fun h => ?_, g, hg, rfl⟩⟩
    exact hp.not_ge (hb _ ⟨p, fun h' => h' ι h, rfl⟩)

end

/-! ## Joint coefficient theorem -/

open Matrix Groups

variable {G : Type} [Group G] [TopologicalSpace G] {ℓ : Nat.Primes} {I D : Set G}

/-- Bundle a continuous representation, trivial on I. -/
structure Rep (ℓ : Nat.Primes) (I : Set G) where
  n : FI
  mat : G →* Matrix n n ℚ_[ℓ]
  cont : Continuous mat
  trivial : ∀ g ∈ I, mat g = 1

namespace Rep

variable (X : Rep ℓ I)

def tr (g : G) : ℚ_[ℓ] := (X.mat g).trace

lemma tr_mem : X.tr ∈ invSub I :=
  ⟨X.cont.matrix_trace, fun g hg x => by simp [tr, X.trivial g hg]⟩

lemma tr_low {d : ℕ} (h : Fintype.card X.n ≤ d) : Low X.tr (d * d) := by
  let φ : Matrix X.n X.n ℚ_[ℓ] →ₗ[ℚ_[ℓ]] (G → ℚ_[ℓ]) :=
    LinearMap.pi fun g => (traceLinearMap ..).comp (LinearMap.mulLeft ℚ_[ℓ] (X.mat g))
  apply Low.of_mem φ.range
  · apply φ.finrank_range_le.trans
    simpa [finrank_matrix] using Nat.mul_le_mul h h
  · intro g
    refine ⟨X.mat g, funext fun x => ?_⟩
    change (X.mat x * X.mat g).trace = (X.mat (x * g)).trace
    rw [map_mul]

def alg : MonoidAlgebra ℚ_[ℓ] G →ₐ[ℚ_[ℓ]] Matrix X.n X.n ℚ_[ℓ] :=
  MonoidAlgebra.lift _ _ _ X.mat

lemma alg_of (g : G) : X.alg (MonoidAlgebra.of _ _ g) = X.mat g := by simp [alg]

lemma nil {Y : Rep ℓ I} (h : X.tr = Y.tr) {a} (ha : Y.alg a = 0) :
    IsNilpotent (X.alg a) := by
  rw [SpecCycle.matrix_nilpotent_iff_trace_pow]
  have e (b) : (X.alg b).trace = (Y.alg b).trace := by
    induction b using MonoidAlgebra.induction_on with
    | of g => rw [alg_of, alg_of]; exact congrFun h g
    | add _ _ hb hc => simp [hb, hc]
    | smul _ _ hb => simp [hb]
  intro i
  rw [← map_pow, e, map_pow, ha, zero_pow (Nat.succ_ne_zero _), trace_zero]

def cyclic (v : X.n → ℚ_[ℓ]) : Submodule ℚ_[ℓ] (X.n → ℚ_[ℓ]) :=
  LinearMap.range ((toLin'.toLinearMap.flip v).comp X.alg.toLinearMap)

lemma mem_cyclic (v w : X.n → ℚ_[ℓ]) : w ∈ X.cyclic v ↔ ∃ a, X.alg a *ᵥ v = w := Iff.rfl

lemma cyclic_self (v : X.n → ℚ_[ℓ]) : v ∈ X.cyclic v :=
  (mem_cyclic ..).mpr ⟨1, by simp⟩

lemma cyclic_lt {Y : Rep ℓ I} (h : X.tr = Y.tr) {a} (ha : Y.alg a = 0)
    {v : X.n → ℚ_[ℓ]} (hv : v ≠ 0) :
    X.cyclic (X.alg a *ᵥ v) < X.cyclic v := by
  refine lt_of_le_not_ge ?_ fun hge => ?_
  · intro w hw
    obtain ⟨b, rfl⟩ := (mem_cyclic ..).mp hw
    exact (mem_cyclic ..).mpr ⟨b * a, by simp⟩
  obtain ⟨b, hb⟩ := (mem_cyclic ..).mp (hge (X.cyclic_self v))
  rw [mulVec_mulVec, ← map_mul] at hb
  have key (k : ℕ) : X.alg (b * a) ^ k *ᵥ v = v := by
    induction k with
    | zero => simp
    | succ _ ih => rw [pow_succ, ← mulVec_mulVec, hb, ih]
  obtain ⟨k, hk⟩ := X.nil h (a := b * a) (by simp [ha])
  exact hv (by simpa only [hk, zero_mulVec] using (key k).symm)

/-- Matrix coefficient -/
def coeff (i : X.n) : (X.n → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] G → ℚ_[ℓ] :=
  LinearMap.pi fun g => (LinearMap.proj i).comp (X.mat g).mulVecLin

@[simp] lemma coeff_apply (i v g) : X.coeff i v g = (X.mat g *ᵥ v) i := rfl

lemma coeff_mem (i v) : X.coeff i v ∈ invSub I :=
  ⟨(continuous_apply i).comp (X.cont.matrix_mulVec continuous_const),
    fun g hg x => by simp [X.trivial g hg]⟩

/-- Action of group algebra by translation. -/
def op : MonoidAlgebra ℚ_[ℓ] G →ₐ[ℚ_[ℓ]] Module.End ℚ_[ℓ] (G → ℚ_[ℓ]) :=
  MonoidAlgebra.lift _ _ _
    { toFun := right
      map_one' := by ext; simp
      map_mul' := by intro _ _; ext; simp [mul_assoc] }

omit [TopologicalSpace G] in
lemma op_of (g : G) :
    op (MonoidAlgebra.of ℚ_[ℓ] G g) = right g := by simp [op]

lemma op_coeff (a i v) : op a (X.coeff i v) = X.coeff i (X.alg a *ᵥ v) := by
  induction a using MonoidAlgebra.induction_on with
  | of g => rw [op_of, alg_of]; ext; simp
  | add _ _ hb hc => simp [add_mulVec, hb, hc]
  | smul _ _ hb => simp [smul_mulVec, hb]

/-- Joint coefficient space for the trace of X. -/
def joint (k : ℕ) : Submodule ℚ_[ℓ] (G → ℚ_[ℓ]) :=
  Submodule.span ℚ_[ℓ] {f | ∃ Y : Rep ℓ I, Y.tr = X.tr ∧ ∃ i v,
    finrank ℚ_[ℓ] (Y.cyclic v) < k ∧ f = Y.coeff i v}

lemma joint_le (k) : X.joint k ≤ invSub I := by
  apply Submodule.span_le.mpr
  rintro _ ⟨Y, -, i, v, -, rfl⟩
  exact Y.coeff_mem i v

lemma joint_step {k f} (hf : f ∈ X.joint (k+1)) {a} (ha : X.alg a = 0) :
    op a f ∈ X.joint k := by
  induction hf using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  | smul _ _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h
  | mem _ hf =>
    obtain ⟨Y, hy, i, v, hk, rfl⟩ := hf
    by_cases hv : v = 0
    · subst v; simp
    rw [op_coeff]
    refine Submodule.subset_span ⟨Y, hy, i, _, ?_, rfl⟩
    exact (Submodule.finrank_lt_finrank_of_lt (Y.cyclic_lt hy ha hv)).trans_le
      (Nat.lt_succ_iff.mp hk)

/-- Finiteness via function-rank bound induced by joint_step. -/
lemma joint_fd (h : Testable ℓ I D) (k) : FiniteDimensional ℚ_[ℓ] (X.joint k) := by
  induction k with
  | zero =>
    have : X.joint 0 = ⊥ := by simp [joint]
    rw [this]
    infer_instance
  | succ k ih =>
    let L := X.alg.toLinearMap
    refine h.fd _ (X.joint_le _) (finrank ℚ_[ℓ] L.range + finrank ℚ_[ℓ] (X.joint k)) fun f hf => ?_
    obtain ⟨s, hs⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
    let φ := (op.toLinearMap.flip f).comp s
    apply Low.of_mem (φ.range ⊔ X.joint k)
    · apply le_trans _ (add_le_add φ.finrank_range_le le_rfl)
      rw [← Submodule.finrank_sup_add_finrank_inf_eq]
      exact Nat.le_add_right ..
    intro g
    let a := MonoidAlgebra.of ℚ_[ℓ] G g
    let b := L.rangeRestrict a
    have ha : X.alg (a - s b) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val (LinearMap.congr_fun hs.symm b)
    rw [← op_of]
    change op a f ∈ _
    rw [← add_sub_cancel (s b) a, map_add, LinearMap.add_apply]
    exact add_mem (Submodule.mem_sup_left ⟨b, rfl⟩)
      (Submodule.mem_sup_right (X.joint_step hf ha))

lemma mat_joint {Y : Rep ℓ I} (hy : Y.tr = X.tr) {d : ℕ} (hd : Fintype.card Y.n ≤ d) (i j) :
    (fun g => Y.mat g i j) ∈ X.joint (d+1) := by
  refine Submodule.subset_span ⟨Y, hy, i, Pi.single j 1, ?_, ?_⟩
  · apply Nat.lt_succ_of_le
    refine (Submodule.finrank_le _).trans ?_
    simpa
  · ext
    simp

end Rep

theorem joint_coefficients (h : Testable ℓ I D) (s : Set (Rep ℓ I)) (d : ℕ)
    (hd : ∀ X ∈ s, Fintype.card X.n ≤ d)
    (ht : ∀ g ∈ D, ((fun X : Rep ℓ I => X.tr g) '' s).Finite) :
    ∃ U : Submodule ℚ_[ℓ] (G → ℚ_[ℓ]), FiniteDimensional ℚ_[ℓ] U ∧
      ∀ X ∈ s, ∀ i j, (fun g => X.mat g i j) ∈ U := by
  have hfin : (Rep.tr '' s).Finite := by
    apply h.finite _ (d * d)
    · rintro _ ⟨X, hX, rfl⟩
      exact ⟨X.tr_mem, X.tr_low (hd X hX)⟩
    · intro g hg
      rw [← image_comp]
      exact ht g hg
  have := hfin.fintype
  choose Y _ hY using (fun t : Rep.tr '' s => show ∃ X ∈ s, X.tr = t.val from t.prop)
  have := fun t => (Y t).joint_fd h (d+1)
  refine ⟨⨆ t, (Y t).joint (d+1), Submodule.finiteDimensional_iSup _, fun X hX i j => ?_⟩
  let t : Rep.tr '' s := ⟨X.tr, X, hX, rfl⟩
  exact (le_iSup (fun t => (Y t).joint (d+1)) t) ((Y t).mat_joint (hY t).symm (hd X hX) i j)

end OAI.NumberTheory.Transcendence.MumfordTate.H.Test

namespace OAI.NumberTheory.Transcendence.MumfordTate.H

open Matrix Groups Test Arith.Local

/-- Apply joint coefficient finiteness, then allow complex coefficients. -/
theorem CoefficientBound.assemblyStep [Arith.Hermite] [FrobeniusDensity] :
    CoefficientBound := by
  intro K _ P h ℓ S Θ N
  let s := {X : Rep ℓ S.inertia | Fintype.card X.n ≤ N ∧
    ∀ p ι, ¬ S.bad p ι → ∀ g, IsGeoFrobK K ι g → X.tr g ∈ Θ p ι g}
  obtain ⟨U, hfin, hu⟩ := joint_coefficients (Test.numberField ℓ S) s N (fun _ hx => hx.1)
    (by
      rintro g ⟨p, ι, hi, hg⟩
      apply (Θ p ι g).finite_toSet.subset
      rintro _ ⟨X, hx, rfl⟩
      exact hx.2 p ι hi g hg)
  let b := Module.finBasis ℚ_[ℓ] U
  let v := fun i g => stdEmb ℓ.val ((b i).val g)
  let V := Submodule.span ℂ (Set.range v)
  refine ⟨V, ?_, ?_⟩
  · exact FiniteDimensional.span_of_finite _ (Set.finite_range _)
  intro n _ _ hn X hx
  have e : X.Etale := (h.compare hx.1.1).etale
  let Y : Rep ℓ S.inertia :=
    { n := FI.of n
      mat := (Units.coeHom _).comp (e.rhoAdicHom ℓ).toMonoidHom
      cont := Units.continuous_val.comp (e.continuous_rhoAdic ℓ)
      trivial := by
        intro g hg
        have : X.rhoAdic ℓ g = 1 := X.rhoAdic_eq_of_map (by rw [map_one, hx.1.2 g hg])
        exact congrArg Units.val this }
  refine ⟨hx.1, fun i j => ?_⟩
  let f : U := ⟨_, hu Y ⟨hn, hx.2⟩ i j⟩
  have key : (fun g => (X.rho ℓ g).val i j) =
      ∑ k, stdEmb ℓ.val (b.repr f k) • v k := by
    funext g
    rw [← e.map_rhoAdic ℓ g]
    change stdEmb ℓ.val (f.val g) = _
    conv_lhs => rw [← b.sum_repr f]
    simp [v, -Module.Basis.sum_repr]
  rw [key]
  exact Submodule.sum_mem _ fun k _ => V.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩)

end OAI.NumberTheory.Transcendence.MumfordTate.H
