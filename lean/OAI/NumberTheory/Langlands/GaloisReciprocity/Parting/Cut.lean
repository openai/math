module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Cutting one finite extension to split all Schur classes at once

Group theory for the blocks lemma (Paper 8). Given finite quotient A of a profinite
group Γ, we want a finite refinement B → A at which all circle-valued cocycles of
subgroups of A become coboundaries. Assume they become coboundaries on the corresponding
subgroups of Γ. We can also impose unramifiedness at a prescribed conjugation-stable
set (killed by the quotient) provided our cochains are trivial there (for normalized
cocycles).
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Parting

open Function

universe u

variable {A : Type*} [Group A]

/-- Circle-valued 2-cocycle for trivial action. -/
@[expose]
def Law (c : A → A → Circle) : Prop :=
  ∀ x y z, c x y * c (x * y) z = c y z * c x (y * z)

variable (A) in
/-- Enough representatives of Schur classes. -/
@[expose]
def Mini : Type _ :=
  {c : A → A → Circle //
    Law c ∧ c 1 1 = 1 ∧ ∀ x y, c x y ^ Nat.card A = 1}

instance [Finite A] : Finite (Mini A) := by
  let f := fun x : Circle => x ^ Nat.card A
  have : NeZero (Nat.card A) := ⟨Nat.card_pos.ne'⟩
  have hc : IsCoveringMap f :=
    (Circle.isQuotientCoveringMap_npow _).isCoveringMap _ _
  have := (hc 1).1
  have := isCompact_iff_compactSpace.mp
    ((isClosed_singleton (x := 1)).preimage hc.continuous).isCompact
  have : Finite (f ⁻¹' {1}) := finite_of_compact_of_discrete
  refine Finite.of_injective
    (fun c x y => (⟨c.1 x y, c.2.2.2 x y⟩ : f ⁻¹' {1})) ?_
  intro c d h
  exact Subtype.ext (funext fun x => funext fun y =>
    congrArg Subtype.val (congrFun (congrFun h x) y))

lemma Law.mul_one {c : A → A → Circle} (h : Law c) (x) : c x 1 = c 1 1 := by
  simpa using h x 1 1

lemma Law.one_mul {c : A → A → Circle} (h : Law c) (x) : c 1 x = c 1 1 := by
  simpa using (h 1 1 x).symm

lemma reduce [Finite A] {c : A → A → Circle} (h : Law c) :
    ∃ (d : Mini A) (a : A → Circle), ∀ x y,
      d.1 x y * (a x * a y) = c x y * a (x * y) := by
  let := Fintype.ofFinite A
  have hall (x : A) : ∃ r : Circle, r ^ Nat.card A = ∏ z, c x z := by
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective (∏ z, c x z)
    have hn : (Nat.card A : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    exact ⟨Circle.exp (θ / Nat.card A), by
      rwa [← Circle.exp_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hn]⟩
  have hr (x : A) : ∃ r : Circle,
      r ^ Nat.card A = ∏ z, c x z ∧ (x = 1 → r = c 1 1) := by
    obtain rfl | hx := eq_or_ne x 1
    · refine ⟨_, ?_, fun _ => rfl⟩
      rw [Nat.card_eq_fintype_card]
      simpa using (Finset.prod_congr (s₁ := Finset.univ) rfl
        (fun z _ => h.one_mul z)).symm
    obtain ⟨r, hr⟩ := hall x
    exact ⟨r, hr, fun e => (hx e).elim⟩
  choose a ha h1 using hr
  let d (x y : A) := c x y * a (x * y) / (a x * a y)
  refine ⟨⟨d, ?_, ?_, ?_⟩, a, fun _ _ => div_mul_cancel _ _⟩
  · intro x y z
    unfold d
    rw [← mul_div_mul_comm, ← mul_div_mul_comm, mul_mul_mul_comm (c x y),
      h, mul_assoc x]
    rw [div_eq_div_iff_mul_eq_mul]
    generalize a (x * (y * z)) = q
    ac_rfl
  · simp [d, h1 1 rfl]
  · intro x y
    have hp := Finset.prod_congr (s₁ := Finset.univ) rfl (fun z _ => h x y z)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, ← Nat.card_eq_fintype_card] at hp
    unfold d
    rw [div_pow, mul_pow, mul_pow, ha, ha, ha, hp]
    have he : ∏ z, c x (y * z) = ∏ z, c x z := Equiv.prod_comp (Equiv.mulLeft y) (c x)
    rw [he, mul_comm, div_self']

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ]

private lemma kernel [IsTopologicalGroup Γ] [CompactSpace Γ]
    {T : Set Γ} (hT : ∀ g x, x ∈ T → g * x * g⁻¹ ∈ T)
    {H : Subgroup Γ} (hH : IsOpen (H : Set Γ)) (hsub : T ⊆ H)
    {ι : Type*} [Finite ι] (χ : ι → H →* Circle)
    (lc : ∀ i, IsLocallyConstant (χ i))
    (triv : ∀ i (x : H), (x : Γ) ∈ T → χ i x = 1) :
    ∃ K : Subgroup Γ, K.Normal ∧ IsOpen (K : Set Γ) ∧ K ≤ H ∧ T ⊆ K ∧
      ∀ i (x : H), (x : Γ) ∈ K → χ i x = 1 := by
  let M := ⨅ i, (χ i).ker
  have ho : IsOpen (M : Set H) := by
    unfold M
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun i => lc i {1}
  let V : OpenSubgroup Γ :=
    ⟨M.map H.subtype, hH.isOpenEmbedding_subtypeVal.isOpenMap _ ho⟩
  have hs : T ⊆ V := fun x hx =>
    ⟨⟨x, hsub hx⟩, Subgroup.mem_iInf.mpr (fun i => triv i _ hx), rfl⟩
  refine ⟨V.normalCore, inferInstance, ?_, V.normalCore_le.trans (Subgroup.map_subtype_le M),
    fun x hx _ => hs (hT _ _ hx), ?_⟩
  · clear_value V
    have : V.toSubgroup.FiniteIndex := V.finiteIndex_of_finite_quotient
    exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ (V.normalCore_isClosed V.isClosed)
  · rintro i ⟨x, hx⟩ h
    obtain ⟨y, hy, rfl⟩ := V.normalCore_le h
    exact Subgroup.mem_iInf.mp hy i

variable {B : Type*} [Group B]

/-- Restricted projection from subgroup comap. -/
@[expose]
def restrict (R : Subgroup A) (i : B →* A) : R.comap i →* R :=
  (i.comp (R.comap i).subtype).codRestrict R (fun x => x.2)

@[expose]
def Solution (c : A → A → Circle) (f : B →* A) (b : B → Circle) : Prop :=
  ∀ x y, b x * b y = c (f x) (f y) * b (x * y)

@[expose]
def Splits (i : B →* A) : Prop :=
  ∀ (R : Subgroup A) (c : R → R → Circle), Law c →
    ∃ b, Solution c (restrict R i) b

lemma splits_of_small [Finite A] (i : B →* A)
    (h : ∀ (R : Subgroup A) (d : Mini R), ∃ b, Solution d.1 (restrict R i) b) :
    Splits i := by
  intro R c hc
  obtain ⟨d, a, ha⟩ := reduce hc
  obtain ⟨b, hb⟩ := h R d
  refine ⟨fun x => b x * a (restrict R i x), fun x y => ?_⟩
  beta_reduce
  rw [mul_mul_mul_comm, hb, mul_right_comm, ha, map_mul, mul_assoc,
    mul_comm (a (_ * _))]

lemma Solution.one {c : A → A → Circle} {f : B →* A} {b}
    (h : Solution c f b) : b 1 = c 1 1 := by
  simpa using h 1 1

lemma Solution.mul_ker {c : A → A → Circle} {f : B →* A} {b}
    (h : Solution c f b) (hc : Law c) (hn : c 1 1 = 1) (x y) (hy : f y = 1) :
    b (x * y) = b x * b y := by rw [h, hy, hc.mul_one, hn, one_mul]

lemma Solution.descend {G : Type*} [Group G] {c : A → A → Circle} {f : G →* A} {b}
    (h : Solution c f b) (hc : Law c) (hn : c 1 1 = 1)
    (p : G →* B) (sur : Surjective p)
    (i : B →* A) (comm : ∀ x, i (p x) = f x)
    (triv : ∀ x, p x = 1 → b x = 1) :
    ∃ b', Solution c i b' := by
  choose s hs using show Surjective p from sur
  have eqn (x) : b (s (p x)) = b x := by
    have h0 : p (x⁻¹ * s (p x)) = 1 := by simp [hs]
    have h1 : f (x⁻¹ * s (p x)) = 1 := by rw [← comm, h0, map_one]
    simpa [triv _ h0] using h.mul_ker hc hn x _ h1
  refine ⟨fun y => b (s y), ?_⟩
  rintro x y
  obtain ⟨x, rfl⟩ := sur x
  obtain ⟨y, rfl⟩ := sur y
  beta_reduce
  rw [comm, comm, ← map_mul, eqn, eqn, eqn, h]

omit [TopologicalSpace Γ] in
lemma Solution.descend_res {R : Subgroup A} {c : R → R → Circle} {f : Γ →* A} {b}
    (h : Solution c (restrict R f) b) (hc : Law c) (hn : c 1 1 = 1)
    (p : Γ →* B) (sur : Surjective p)
    (i : B →* A) (comm : ∀ x, i (p x) = f x)
    (triv : ∀ x : R.comap f, p x = 1 → b x = 1) :
    ∃ b', Solution c (restrict R i) b' := by
  let p' : R.comap f →* R.comap i :=
    (p.comp (R.comap f).subtype).codRestrict _ fun x =>
      show i (p x) ∈ R from (comm x).symm ▸ x.2
  apply h.descend hc hn p' _ _ (fun x => Subtype.ext (comm x))
  · exact fun x hx => triv x (congrArg Subtype.val hx)
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := sur y
    exact ⟨⟨x, show f x ∈ R from (comm x) ▸ hy⟩, rfl⟩

/-- Cut at one finite quotient splitting all projective obstructions.
First one open normal subgroup K keeps all the cochains needed for
the `Mini` cocycles; then this finite collection suffices for all cocycles. -/
theorem simultaneous [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [IsTopologicalGroup Γ] [CompactSpace Γ]
    (f : Γ →* A) (hf : Continuous f)
    (T : Set Γ) (hT : ∀ g x, x ∈ T → g * x * g⁻¹ ∈ T)
    (hsub : T ⊆ f.ker)
    (handle : ∀ (R : Subgroup A) (d : Mini R),
      ∃ b, Solution d.1 (restrict R f) b ∧ IsLocallyConstant b ∧
        ∀ x : R.comap f, (x : Γ) ∈ T → b x = 1) :
    ∃ (B : Type u) (_ : Finite B) (_ : Group B) (_ : TopologicalSpace B)
      (_ : DiscreteTopology B) (p : Γ →* B) (i : B →* A),
      Continuous p ∧ Surjective p ∧ (∀ x, i (p x) = f x) ∧ T ⊆ p.ker ∧ Splits i := by
  choose b hb lc tr using handle
  let j (R : Subgroup A) : f.ker →* R.comap f :=
    Subgroup.inclusion fun x (hx : f x = 1) => show f x ∈ R from hx.symm ▸ R.one_mem
  let χ (i : (R : Subgroup A) × Mini R) : f.ker →* Circle :=
    { toFun := b i.1 i.2 ∘ j i.1
      map_one' := ((hb _ _).one.trans i.2.2.2.1)
      map_mul' := fun x y =>
        (hb i.1 i.2).mul_ker i.2.2.1 i.2.2.2.1 (j _ x) (j _ y) (Subtype.ext y.2) }
  let : Finite (Subgroup A) := Finite.of_injective _ SetLike.coe_injective
  obtain ⟨K, hN, hK, kle, TK, triv⟩ := kernel hT ((isOpen_discrete {1}).preimage hf) hsub χ
    (fun i => (lc i.1 i.2).comp_continuous
      (show Continuous (j i.1) from continuous_subtype_val.subtype_mk _))
    (fun i x hx => tr i.1 i.2 (j _ x) hx)
  have := QuotientGroup.discreteTopology_iff.mpr hK
  refine ⟨Γ ⧸ K, finite_of_compact_of_discrete, inferInstance, inferInstance, inferInstance,
    QuotientGroup.mk' K, QuotientGroup.lift _ f kle,
    QuotientGroup.continuous_mk, QuotientGroup.mk'_surjective K,
    QuotientGroup.lift_mk' _ kle,
    fun x hx => (QuotientGroup.eq_one_iff x).mpr (TK hx),
    splits_of_small _ ?_⟩
  intro R d
  apply (hb R d).descend_res d.2.1 d.2.2.1
    (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K) _ (QuotientGroup.lift_mk' _ kle)
  intro x hx
  have hk := (QuotientGroup.eq_one_iff (N := K) x.val).mp hx
  exact triv ⟨R, d⟩ ⟨x, kle hk⟩ hk

section Cochains
variable {c : A → A → Circle} {f : B →* A} {b : B → Circle}

lemma Solution.comp {G : Type*} [Group G] (h : Solution c f b)
    (p : G →* B) (i : G →* A) (comm : ∀ x, f (p x) = i x) :
    Solution c i (b ∘ p) := by
  intro x y
  simp only [comp_apply, map_mul, h _ _, comm]

lemma Solution.twist (h : Solution c f b) (χ : B →* Circle) :
    Solution c f (fun x => b x / χ x) := by
  intro x y
  beta_reduce
  rw [← mul_div_mul_comm, h, map_mul, mul_div_assoc]

lemma Solution.conj (h : Solution c f b) (hc : Law c) (hn : c 1 1 = 1)
    (g x) (hx : f x = 1) : b (g * x * g⁻¹) = b x := by
  have h1 := h (g * x * g⁻¹) g
  rw [inv_mul_cancel_right, h.mul_ker hc hn g x hx, map_mul, map_mul,
    map_inv, hx, mul_one, mul_inv_cancel, hc.one_mul, hn, one_mul,
    mul_comm (b g), mul_left_inj] at h1
  exact h1

/-- Extend a splitting's value on the kernel of a retraction
to a character. -/
lemma Solution.extend [TopologicalSpace B] (h : Solution c f b)
    (hn : c 1 1 = 1) (lc : IsLocallyConstant b)
    (u : B →* B) (hu : Continuous u) (compat : ∀ x, f (u x) = f x) :
    ∃ χ : B →* Circle, IsLocallyConstant χ ∧ ∀ x, u x = 1 → χ x = b x := by
  let χ : B →* Circle :=
    { toFun := fun x => b x / b (u x)
      map_one' := by rw [map_one, div_self']
      map_mul' := by
        intro x y
        rw [← mul_div_mul_comm, h, h (u x), compat, compat,
          mul_div_mul_left_eq_div, map_mul] }
  refine ⟨χ, lc.div (lc.comp_continuous hu), ?_⟩
  intro x hx
  change b x / _ = _
  rw [hx, h.one, hn, div_one]

end Cochains

end OAI.NumberTheory.Langlands.GaloisReciprocity.Parting
