module

public import OAI.Yamabe.TorusCap.FlagSide
public import OAI.Yamabe.TorusCap.EulerProblem
import OAI.Yamabe.Monopole.QuaternionLieAdjoint
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
Combining Euler comparisons gives the Euler coefficient of the full boundary flag.
-/

namespace OAI

noncomputable section
namespace Yamabe.TorusCap.FlagComparison

open Yamabe.Manifolds Yamabe.Monopole Yamabe.Gauge
open Topology Set Function Filter
open scoped ComplexConjugate ContDiff Quaternion

/-! ## Topology and split exact sequences -/

section

/-- If some compact set in the identity path component suffices locally
around the identity, some such set suffices to lift the entire connected
compact group. -/
theorem compact_lift_local
    {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    [PreconnectedSpace H] [CompactSpace H]
    (f : G →* H)
    (u : Set G) (hu : IsCompact u) (hp : ∀ g ∈ u, Joined (1 : G) g)
    (hf : f '' u ∈ 𝓝 1) :
    ∃ K : Set G, IsCompact K ∧ (∀ g ∈ K, Joined (1 : G) g) ∧ ∀ y : H, y ∈ f '' K := by
  have loc (x : H) : ∀ᶠ y in 𝓝 x, x⁻¹ * y ∈ f '' u := by
    have h : Tendsto (fun y => x⁻¹ * y) (𝓝 x) (𝓝 (x⁻¹ * x)) :=
      (continuous_const.mul continuous_id').continuousAt
    rw [inv_mul_cancel] at h
    exact h hf
  have all_lift (x : H) : ∃ g : G, Joined (1 : G) g ∧ f g = x := by
    rw [show x = 1⁻¹ * x by simp]
    refine isPreconnected_univ.induction₂ (fun x y => ∃ g : G, Joined (1 : G) g ∧ f g = x⁻¹ * y)
      ?_ ?_ ?_ (mem_univ _) (mem_univ _)
    · intro x hx
      filter_upwards [(loc x).filter_mono nhdsWithin_le_nhds] with y hy
      obtain ⟨g, hg, hfg⟩ := hy
      exact ⟨g, hp _ hg, hfg⟩
    · rintro x y z _ _ _ ⟨g, hg, hfg⟩ ⟨k, hk, hfk⟩
      exact ⟨g * k, by simpa using hg.mul hk, by simp [hfg, hfk, mul_assoc]⟩
    · rintro x y _ _ ⟨g, hg, hfg⟩
      exact ⟨g⁻¹, by simpa using hg.inv, by simp [hfg]⟩
  simp_rw [show ∀ K, (∀ y : H, y ∈ f '' K) ↔ univ ⊆ f '' K by
    simp [Set.subset_def]]
  refine isCompact_univ.induction_on (p := fun t =>
    ∃ K : Set G, IsCompact K ∧ (∀ g ∈ K, Joined (1 : G) g) ∧ t ⊆ f '' K)
    ⟨∅, isCompact_empty, by simp⟩ ?_ ?_ ?_
  · rintro _ _ h ⟨K, hK, hP, hS⟩
    exact ⟨K, hK, hP, h.trans hS⟩
  · rintro _ _ ⟨K, hK, hP, hS⟩ ⟨L, hL, hQ, hT⟩
    exact ⟨K ∪ L, hK.union hL,
      fun _ h => h.elim (hP _) (hQ _),
      by rw [image_union]; exact union_subset_union hS hT⟩
  · intro x hx
    obtain ⟨g, hg, hfg⟩ := all_lift x
    refine ⟨{y | x⁻¹ * y ∈ f '' u}, (loc x).filter_mono nhdsWithin_le_nhds, (fun k => g * k) '' u,
      hu.image (continuous_const.mul continuous_id'), ?_, ?_⟩
    · rintro _ ⟨k, hk, rfl⟩
      simpa using hg.mul (hp _ hk)
    · rintro _ ⟨k, hk, hfk⟩
      exact ⟨g * k, ⟨k, hk, rfl⟩, by simp [hfg, hfk]⟩

section
variable {A B V : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem right_inv (p : B →L[ℝ] V) (hp : Surjective p) :
    ∃ j : V →L[ℝ] B, ∀ v, p (j v) = v := by
  obtain ⟨j, hj⟩ := p.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hp)
  exact ⟨j.toContinuousLinearMap, fun v => DFunLike.congr_fun hj v⟩

/-- A short exact sequence of Banach spaces with finite-dimensional
quotient splits. Here we want a left inverse to the inclusion: adjoin
a section of the quotient to make an isomorphism and invert that. -/
theorem split_exact [CompleteSpace A] [CompleteSpace B]
    (i : A →L[ℝ] B) (p : B →L[ℝ] V)
    (hi : Injective i) (hex : ∀ b, b ∈ Set.range i ↔ p b = 0)
    (hp : Surjective p) :
    ∃ r : B →L[ℝ] A, LeftInverse r i := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨j, hj⟩ := right_inv p hp
  let m := i.coprod j
  have hp' (z) : p (m z) = z.2 := by
    rw [show m z = i z.1 + j z.2 from rfl,
      map_add, hj, (hex _).mp (mem_range_self _), zero_add]
  have hm_i : Injective m := by
    rintro ⟨a, v⟩ ⟨b, w⟩ h
    have : v = w := by simpa [hp'] using congrArg p h
    subst w
    change i a + j v = i b + j v at h
    rw [hi (add_right_cancel h)]
  have hm_s : Surjective m := by
    intro b
    obtain ⟨a, ha⟩ := (hex (b - j (p b))).mpr (by rw [map_sub, hj, sub_self])
    exact ⟨(a, p b), show i a + j (p b) = b by rw [ha, sub_add_cancel]⟩
  let e : (A × V) ≃L[ℝ] B := ContinuousLinearEquiv.ofBijective m
    (LinearMap.ker_eq_bot.mpr hm_i)
    (LinearMap.range_eq_top.mpr hm_s)
  refine ⟨ContinuousLinearMap.fst ℝ _ _ ∘L e.symm.toContinuousLinearMap, ?_⟩
  intro a
  have h : e (a, 0) = i a := (show i a + j 0 = i a by rw [map_zero, add_zero])
  change (e.symm (i a)).1 = a
  rw [← h, e.symm_apply_apply]

end

section
variable {D E V : Type*} [Group D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Given an action preserving `ker p`, obtain the action downstairs on the
quotient with explicit formula (so we can deduce continuity from
continuity of the given action). -/
theorem desc_quot
    (a : D →* (E ≃L[ℝ] E))
    (p : E →L[ℝ] V) (hp : Surjective p)
    (hk : ∀ d x, p x = 0 → p (a d x) = 0) :
    ∃ (b : D → (V ≃L[ℝ] V)) (r : V →L[ℝ] E), b 1 = 1 ∧
      (∀ d, (b d).symm = b d⁻¹) ∧
      (∀ d, (b d : V →L[ℝ] V) = p ∘L (a d : E →L[ℝ] E) ∘L r) ∧
      ∀ d x, p (a d x) = b d (p x) := by
  obtain ⟨r, hr⟩ := right_inv p hp
  let f (d : D) : V →L[ℝ] V := p ∘L (a d : E →L[ℝ] E) ∘L r
  have hf (d x) : p (a d x) = f d (p x) := by
    change p (a d x) = p (a d (r (p x)))
    rw [← sub_eq_zero, ← map_sub, ← map_sub]
    exact hk _ _ (by rw [map_sub, hr, sub_self])
  have inv (d d' : D) (h : d * d' = 1) : LeftInverse (f d) (f d') := by
    intro v
    obtain ⟨x, rfl⟩ := hp v
    rw [← hf, ← hf]
    change p ((a d * a d') x) = p x
    rw [← map_mul, h, map_one]
    rfl
  let b d := ContinuousLinearEquiv.equivOfInverse (f d) (f d⁻¹)
    (inv _ _ (inv_mul_cancel d)) (inv _ _ (mul_inv_cancel d))
  refine ⟨b, r, ?_, fun _ => ContinuousLinearEquiv.ext rfl, fun _ => rfl, hf⟩
  ext v
  change p (a 1 (r v)) = v
  rw [map_one]
  exact hr v

end

end

/-! ## Pullback to the exterior (possibly infinite-dimensional) groups

Everything in this section works for abstract boundary groups C, D.
-/

section

variable
    {G H : Type}
    [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
    {C D : Type}
    [Group C] [TopologicalSpace C] [Space C] [LieGroup C]
    [Group D] [TopologicalSpace D] [Space D] [LieGroup D]

/-- Pullback square: along πb from G to C, the subgroup D (included by d)
pulls back to H; write τ for the map from H to D. We ask for infinitesimal
surjectivity of πb. -/
structure Square
    (πb : G →G C) (inc : H →G G) (τ : H →G D) (d : D →G C) : Prop where
  emb : IsEmbedding inc
  range_inc (g : G) : g ∈ range inc ↔ πb g ∈ range d
  surjective : Surjective πb.dLie
  comm (h : H) : d (τ h) = πb (inc h)
  injective : Injective d

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Leaner Euler certificate on C in place of G. We ask the differential
at pole representatives to be the quotient row q on the nose. The
representation is still specified on H, with equivariance
and triviality on the kernel. -/
structure FieldTest
    (τ : H →G D) (d : D →G C) (σ : SmoothRepresentation H V) (Index : Type) where
  q : Lie C →L[ℝ] V
  surjective : Surjective q
  exact (ξ : Lie C) : q ξ = 0 ↔ ξ ∈ range d.dLie
  rep_kernel (h : H) : τ h = 1 → σ.lin h = 1
  f : C → V
  sm : Smooth ⊤ f
  equiv (h : H) (x : C) : f (d (τ h) * x) = σ.lin h (f x)
  root : Index → C
  zeros (x : C) : f x = 0 ↔ ∃ i, x * (root i)⁻¹ ∈ range d
  unique (x : C) (i j : Index) :
    x * (root i)⁻¹ ∈ range d → x * (root j)⁻¹ ∈ range d → i = j
  deriv (i : Index) (ξ : Lie C) :
    HasDerivAt (fun t : ℝ => f (Lie.exp C (t • ξ) * root i)) (q ξ) 0

theorem map_joined {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) {x y : X}
    (h : Joined x y) : Joined (f x) (f y) :=
  ⟨h.somePath.map hf⟩

/-- Onto at the Lie algebra level suffices to get a compact set of lifts,
via a linear right inverse and exponentials. -/
theorem compact_lift [CompactSpace C] [PreconnectedSpace C]
    [FiniteDimensional ℝ (Lie C)]
    (f : G →G C) (hf : Surjective f.dLie) :
    ∃ K : Set G, IsCompact K ∧ (∀ g ∈ K, Joined (1 : G) g) ∧ ∀ y : C, y ∈ f '' K := by
  obtain ⟨r, hr⟩ := right_inv _ hf
  have := FiniteDimensional.proper_real (Lie C)
  have cont : Continuous (Lie.exp G ∘ r) :=
    (Lie.continuous_exp G).comp r.continuous
  refine compact_lift_local f.toMonoidHom _
    ((isCompact_closedBall (0 : Lie C) 1).image cont) ?_ ?_
  · rintro _ ⟨x, -, rfl⟩
    simpa using map_joined cont (PathConnectedSpace.joined (0 : Lie C) x)
  · have ht : Tendsto (Lie.log C) (𝓝 1) (𝓝 0) := by
      simpa [ContinuousAt] using Lie.continuousAt_log C
    filter_upwards [Lie.exp_log_ee C,
      ht (Metric.closedBall_mem_nhds (0 : Lie C) (show (0 : ℝ) < 1 by simp))]
      with y hy hy'
    exact ⟨_, ⟨Lie.log C y, hy', rfl⟩,
      show f (Lie.exp G _) = y by rw [f.map_exp, hr, hy]⟩

/-- Since inc is a topological embedding, use logs near 1 to recognize
elements in the image of its differential. -/
theorem tangent_lift
    (inc : H →G G) (hemb : IsEmbedding inc) (ξ : Lie G)
    (hh : ∀ t : ℝ, Lie.exp G (t • ξ) ∈ range inc) :
    ξ ∈ range inc.dLie := by
  choose k hk using hh
  have ht : Tendsto (fun t : ℝ => t • ξ) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => t • ξ) by fun_prop).tendsto 0
  have hk' : Tendsto k (𝓝 0) (𝓝 1) := by
    rw [hemb.tendsto_nhds_iff, map_one, show inc ∘ k = Lie.exp G ∘ (fun t => t • ξ) from funext hk]
    simpa using ((Lie.continuous_exp G).tendsto 0).comp ht
  have hl : ∀ᶠ t in 𝓝 (0 : ℝ), inc.dLie (Lie.log H (k t)) = t • ξ := by
    filter_upwards [hk'.eventually inc.map_log_ee, ht.eventually (Lie.log_exp_ee G)]
      with t h h'
    rw [hk, h'] at h
    exact h
  have hl' := hl.filter_mono (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  obtain ⟨t, ht', ht0⟩ := (hl'.and eventually_mem_nhdsWithin).exists
  exact ⟨t⁻¹ • Lie.log H (k t), by rw [map_smul, ht', inv_smul_smul₀ (show t ≠ 0 from ht0)]⟩

variable {πb : G →G C} {inc : H →G G} {τ : H →G D} {d : D →G C}
    (sq : Square πb inc τ d)

include sq

theorem tangent_comm (ξ : Lie H) :
    d.dLie (τ.dLie ξ) = πb.dLie (inc.dLie ξ) := by
  have h : d.comp τ = πb.comp inc := by
    ext h
    exact sq.comm h
  have h' := congrArg SmoothGroupHom.dLie h
  rw [SmoothGroupHom.dLie_comp, SmoothGroupHom.dLie_comp] at h'
  exact DFunLike.congr_fun h' ξ

/-- We again have a pullback square on Lie algebras. -/
theorem tangent_exact (ξ : Lie G) :
    πb.dLie ξ ∈ range d.dLie ↔ ξ ∈ range inc.dLie := by
  constructor
  · rintro ⟨η, hη⟩
    apply tangent_lift inc sq.emb
    intro t
    rw [sq.range_inc, πb.map_exp, map_smul, ← hη]
    exact ⟨Lie.exp D (t • η), by rw [d.map_exp, map_smul]⟩
  · rintro ⟨ξ, rfl⟩
    exact ⟨_, tangent_comm sq ξ⟩

theorem tangent_surjective : Surjective τ.dLie := by
  intro η
  obtain ⟨ξ, hξ⟩ := sq.surjective (d.dLie η)
  obtain ⟨ξ, rfl⟩ := (tangent_exact sq ξ).mp ⟨η, hξ.symm⟩
  exact ⟨ξ, d.injective_dLie sq.injective ((tangent_comm sq ξ).trans hξ)⟩

variable [FiniteDimensional ℝ V]
    {σ : SmoothRepresentation H V} {Index : Type} (T : FieldTest τ d σ Index)

/-- Infinitesimal version of the pullback of the field test:
on Lie G, q pulled back along πb gives the quotient by Lie H. -/
theorem transfer_split :
    SplitQuot inc.dLie (T.q ∘L πb.dLie) := by
  let p := T.q ∘L πb.dLie
  have ex (ξ) : p ξ = 0 ↔ ξ ∈ range inc.dLie :=
    (T.exact _).trans (tangent_exact sq ξ)
  have hp : Surjective p := T.surjective.comp sq.surjective
  refine ⟨split_exact inc.dLie p (inc.injective_dLie sq.emb.injective) ?_ hp, ex, hp⟩
  exact fun ξ => (ex ξ).symm

variable [CompactSpace D] [PreconnectedSpace D] [FiniteDimensional ℝ (Lie D)]

/-- On V, adjoint quotient action and representation are
orientation-compatible since both give elements joined to the identity. -/
theorem transfer_sign (h : H) :
    ∃ u : V ≃L[ℝ] V, Joined (σ.lin h) u ∧ ∀ ξ : Lie G,
      T.q (πb.dLie (Lie.Ad G (inc h) ξ)) = u (T.q (πb.dLie ξ)) := by
  -- Join to the identity upstairs after changing by a kernel factor.
  obtain ⟨K, -, conn, hK⟩ := compact_lift τ (tangent_surjective sq)
  obtain ⟨h', hh', eq⟩ := hK (τ h)
  have rep : Joined (σ.lin h) 1 := by
    have heq : σ.lin h = σ.lin h' := by
      have hk : τ (h * h'⁻¹) = 1 := by simp [eq]
      simpa [mul_inv_eq_one] using T.rep_kernel _ hk
    rw [heq]
    simpa using map_joined σ.lin.continuous (conn _ hh').symm
  have diag : Joined (1 : D) (τ h) := by
    simpa [eq] using map_joined τ.continuous (conn _ hh')
  -- Descend the D-action (by Ad) on Lie C through the quotient.
  let a := (Lie.Ad C).comp d
  have hk (x : D) (ξ : Lie C) (hξ : T.q ξ = 0) : T.q (a x ξ) = 0 := by
    obtain ⟨ξ, rfl⟩ := (T.exact _).mp hξ
    exact (T.exact _).mpr ⟨Lie.Ad D x ξ, d.dLie_Ad x ξ⟩
  obtain ⟨b, r, b1, bi, br, hb⟩ := desc_quot a.toMonoidHom T.q T.surjective hk
  have bc : Continuous b := by
    have hf : Continuous (fun x => (b x : V →L[ℝ] V)) := by
      simp_rw [br]
      exact continuous_const.clm_comp
        ((continuous_cle_coe.comp a.continuous).clm_comp continuous_const)
    apply isEmbedding_clePair.isInducing.continuous_iff.mpr
    apply hf.prodMk
    simp_rw [bi]
    exact hf.comp continuous_inv
  refine ⟨b (τ h), rep.trans ?_, ?_⟩
  · exact b1 ▸ map_joined bc diag
  · intro ξ
    rw [πb.dLie_Ad, ← sq.comm]
    exact hb _ _

omit sq [LieGroup H] [FiniteDimensional ℝ V]
  [CompactSpace D] [PreconnectedSpace D] [FiniteDimensional ℝ (Lie D)] in
theorem transfer_deriv
    (i : Index) (g : G) (hg : πb g = T.root i) (ξ : Lie G) :
    fderiv ℝ (fun v => T.f (πb (Lie.exp G v * g))) 0 ξ = T.q (πb.dLie ξ) := by
  let f (v : Lie G) := T.f (πb (Lie.exp G v * g))
  have sm : Smooth ⊤ f :=
    T.sm.comp (πb.smooth.comp ((Lie.smooth_exp G).gmul smooth_const))
  have df := ((smooth_iff.mp sm).differentiable (by simp) 0).hasFDerivAt
  have dt : HasDerivAt (fun t : ℝ => t • ξ) ξ 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const ξ
  have df' : HasFDerivAt f (fderiv ℝ f 0) ((0 : ℝ) • ξ) := by simpa using df
  have h := df'.comp_hasDerivAt _ dt
  have h' : HasDerivAt (f ∘ fun t : ℝ => t • ξ) (T.q (πb.dLie ξ)) 0 := by
    simpa only [Function.comp_def, f, map_mul, πb.map_exp, map_smul, hg]
      using T.deriv i (πb.dLie ξ)
  exact h.unique h'

variable [CompactSpace C] [PreconnectedSpace C] [FiniteDimensional ℝ (Lie C)]
    [T2Space C]
include T

/-- Pull the boundary test back to G via πb. Cosets correspond;
we can use any lifts of the listed zero representatives. The differential at each such lift
is exactly the quotient projection in right trivialization. -/
theorem transfer {N : ℕ} (e : Fin N ≃ Index) :
    ∃ E : EulerProblem inc σ N, E.p = T.q ∘L πb.dLie := by
  obtain ⟨K, hK, conn, lift⟩ := compact_lift πb sq.surjective
  have coset (g k : G) :
      πb g * (πb k)⁻¹ ∈ range d ↔ ∃ h, g = inc h * k := by
    rw [← map_inv, ← map_mul, ← sq.range_inc]
    exact exists_congr (fun h => eq_mul_inv_iff_mul_eq.trans eq_comm)
  have cover (g : G) : ∃ h : H, ∃ k ∈ K, g = inc h * k := by
    obtain ⟨k, hk, eq⟩ := lift (πb g)
    obtain ⟨h, hh⟩ := (coset g k).mp (by simpa [eq] using (mem_range_self (f := d) 1))
    exact ⟨h, k, hk, hh⟩
  have roots (i : Fin N) : ∃ g, πb g = T.root (e i) := by
    obtain ⟨g, -, hg⟩ := lift (T.root (e i))
    exact ⟨g, hg⟩
  choose root hr using roots
  refine ⟨{
    embed := ⟨sq.emb, ?_⟩
    p := T.q ∘L πb.dLie
    split := transfer_split sq T
    cocompact := ⟨K, hK, cover⟩
    components := ?_
    sign := transfer_sign sq T
    s := T.f ∘ πb
    sm := T.sm.comp πb.smooth
    equiv := ?_
    root := root
    roots := ?_
    unique := ?_
    ds := ?_
  }, rfl⟩
  · rw [show range inc = πb ⁻¹' range d from Set.ext sq.range_inc]
    exact (isCompact_range d.continuous).isClosed.preimage πb.continuous
  · intro g
    obtain ⟨h, k, hk, rfl⟩ := cover g
    exact ⟨h, by simpa using (Joined.refl (inc h)).mul (conn _ hk).symm⟩
  · intro h g
    simp only [Function.comp_apply, map_mul, ← sq.comm, T.equiv]
  · intro g
    rw [Function.comp_apply, T.zeros, ← e.exists_congr_right]
    simp_rw [← hr, coset]
  · intro i j h eq
    apply e.injective
    apply T.unique (πb (root i))
    · rw [← hr, coset]
      exact ⟨1, by simp⟩
    · rw [← hr, coset]
      exact ⟨h, eq⟩
  · intro i
    exact ⟨1, Joined.refl _, transfer_deriv T (e i) (root i) (hr i)⟩

end

/-! ## Explicit weight sections on coordinate space -/

section

/-! Explicit weight sections for the two relevant magnitudes in one
Sp(1) factor. Input z, w means the quaternion z+w j. For weight two
multiply zw by a nonvanishing correction (interpolating between 1 and −1)
so in right trivialization the differential at 1 and j is the same. -/

def phase (w : ℂ) : ℂ :=
  (1 - conj w * w + Complex.I * (conj w * w)) ^ 2

theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_one : phase 1 = -1 := by simp [phase]

theorem phase_unit (d : Circle) (w : ℂ) : phase (d * w) = phase w := by
  simp only [phase, ← Complex.normSq_eq_conj_mul_self]
  simp [Complex.normSq_eq_norm_sq]

theorem phase_ne_zero (w : ℂ) : phase w ≠ 0 := by
  apply pow_ne_zero
  rw [← Complex.normSq_eq_conj_mul_self]
  intro h
  have hi : Complex.normSq w = 0 := by simpa using congrArg Complex.im h
  simp [hi] at h

theorem phase_smooth : ContDiff ℝ ∞ phase := by
  unfold phase
  simp_rw [← Complex.conjCLE_apply]
  fun_prop

def sgn (k : ℤ) : ℂ ≃L[ℝ] ℂ :=
  if k < 0 then Complex.conjCLE else ContinuousLinearEquiv.refl ℝ ℂ

theorem sgn_unit (k : ℤ) (d : Circle) (z : ℂ) :
    sgn k ((d : ℂ) ^ k.natAbs * z) = ((d ^ k : Circle) : ℂ) * sgn k z := by
  cases k with
  | ofNat n => simp [sgn, show ¬ (n : ℤ) < 0 by omega]
  | negSucc n =>
    simp [sgn]
    left
    rw [← Circle.coe_inv_eq_conj]
    simp

def poly (k : ℤ) (z : ℂ) : ℂ := sgn k (z ^ k.natAbs)

theorem poly_unit (k : ℤ) (d : Circle) (z : ℂ) :
    poly k (d * z) = ((d ^ k : Circle) : ℂ) * poly k z := by
  simp only [poly, mul_pow]
  exact sgn_unit k d _

theorem poly_one (k : ℤ) : poly k 1 = 1 := by simp [poly, sgn]; split <;> simp

theorem poly_ne (k : ℤ) {z : ℂ} (h : k ≠ 0 → z ≠ 0) : poly k z ≠ 0 := by
  unfold poly
  by_cases hk : k = 0
  · simp [hk]
  · simp [pow_ne_zero _ (h hk)]

theorem poly_smooth (k : ℤ) : ContDiff ℝ ∞ (poly k) := by unfold poly; fun_prop

def atom (k : ℤ) (p : ℂ × ℂ) : ℂ :=
  sgn k (if k.natAbs = 2 then p.1 * p.2 * phase p.2 else p.2)

theorem atom_zero (k : ℤ) (z w : ℂ) :
    atom k (z, w) = 0 ↔ w = 0 ∨ k.natAbs = 2 ∧ z = 0 := by
  by_cases h : k.natAbs = 2 <;> simp [atom, h, phase_ne_zero, or_comm]

theorem atom_smooth (k : ℤ) : ContDiff ℝ ∞ (atom k) := by
  unfold atom
  have := phase_smooth
  by_cases h : k.natAbs = 2 <;> simp [h] <;> fun_prop

theorem atom_unit (k : ℤ) (h : k.natAbs = 1 ∨ k.natAbs = 2)
    (d : Circle) (z w : ℂ) :
    atom k (d * z, d * w) = ((d ^ k : Circle) : ℂ) * atom k (z, w) := by
  unfold atom
  rw [← sgn_unit]
  congr 1
  rcases h with h | h <;> simp [h, phase_unit]
  ring

/-- At the identity, the derivative picks out w′; at j (for magnitude two)
it picks out −z′. Both up to conjugation according to weight sign. When
moving by the same curve on the left, these are the same (multiplying
on the right by j sends z+w j to −w+z j). -/
theorem atom_deriv (k : ℤ) (z w : ℝ → ℂ) (z' w' v : ℂ)
    (hz : HasDerivAt z z' 0)
    (hw : HasDerivAt w w' 0)
    (h : (z 0 = 1 ∧ w 0 = 0 ∧ w' = v) ∨
          (z 0 = 0 ∧ w 0 = 1 ∧ z' = -v ∧ k.natAbs = 2)) :
    HasDerivAt (fun t => atom k (z t, w t)) (sgn k v) 0 := by
  unfold atom
  apply (sgn k).hasFDerivAt.comp_hasDerivAt
  change HasDerivAt (fun t => if k.natAbs = 2 then z t * w t * phase (w t) else w t) v 0
  by_cases h2 : k.natAbs = 2
  · simp only [ite_eq_left h2]
    have hd := (hz.mul hw).mul
      ((phase_smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ hw)
    rcases h with h | h <;> simpa [h, phase_one, phase_zero] using! hd
  · simp [h2] at h ⊢
    rwa [← h.2.2]

/-!
Combine across factors. `Q` is bare quaternionic coordinates in every
factor, including the final factor (where we will plug in a circle
element, i.e., z of unit norm and w zero). Rows indexed by the active
set s. Each row has weight ±m on its own factor, zero on the other
active factors (and at this step we don't constrain the
remaining weights). Use `atom` on the row's own factor; multiply by
powers or conjugated powers for the remaining weights.
-/

abbrev Q := Fin 4 → ℂ × ℂ

variable {s : Finset (Fin 3)}

def ax (i : s) : Fin 4 := i.val.castSucc

structure Pattern (s : Finset (Fin 3)) (m : ℕ) where
  k : s → Fin 4 → ℤ
  hm : m = 1 ∨ m = 2
  abs (i : s) : (k i (ax i)).natAbs = m
  sparse (i j : s) : j ≠ i → k i (ax j) = 0

variable {m : ℕ}

namespace Pattern

variable (P : Pattern s m)

def other (i : s) (q : Q) : ℂ :=
  ∏ j ∈ Finset.univ.erase (ax i), poly (P.k i j) (q j).1

def sec (q : Q) (i : s) : ℂ :=
  P.other i q * atom (P.k i (ax i)) (q (ax i))

theorem smooth_other (i : s) : ContDiff ℝ ∞ (P.other i) := by
  unfold other
  have := poly_smooth
  fun_prop

theorem smooth_sec : ContDiff ℝ ∞ P.sec := by
  rw [contDiff_pi]
  intro i
  unfold sec
  refine (P.smooth_other i).mul ?_
  exact (atom_smooth _).comp (by fun_prop)

theorem sec_diag (q q' : Q) (d : Fin 4 → Circle)
    (h : ∀ j, q' j = ((d j : ℂ) * (q j).1, (d j : ℂ) * (q j).2))
    (i : s) :
    P.sec q' i = ((∏ j, d j ^ (P.k i j) : Circle) : ℂ) * P.sec q i := by
  have hm' : (P.k i (ax i)).natAbs = 1 ∨ (P.k i (ax i)).natAbs = 2 := by
    rw [P.abs]; exact P.hm
  unfold sec other
  simp only [h, poly_unit, atom_unit _ hm', Prod.mk.eta, Finset.prod_mul_distrib]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (ax i))]
  rw [Circle.coe_mul, show ∀ t : Finset (Fin 4), ∀ f : Fin 4 → Circle,
    ((∏ j ∈ t, f j : Circle) : ℂ) = ∏ j ∈ t, (f j : ℂ) from fun t f => map_prod Circle.coeHom f t]
  ring

theorem other_ne (i : s) (q : Q)
    (hna : ∀ j ∉ Set.range (@ax s), (q j).1 ≠ 0) :
    P.other i q ≠ 0 := by
  unfold other
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  apply poly_ne
  intro hk
  apply hna
  rintro ⟨j, rfl⟩
  exact hk (P.sparse i j (ne_of_apply_ne _ (Finset.mem_erase.mp hj).1))

theorem other_one (i : s) (q : Q)
    (hna : ∀ j ∉ Set.range (@ax s), (q j).1 = 1) :
    P.other i q = 1 := by
  unfold other
  apply Finset.prod_eq_one
  intro j hj
  by_cases h : j ∈ Set.range (@ax s)
  · obtain ⟨j, rfl⟩ := h
    rw [P.sparse i j (ne_of_apply_ne _ (Finset.mem_erase.mp hj).1)]
    simp [poly, sgn]
  · rw [hna _ h, poly_one]

end Pattern

def pole (n : ℕ) (u : ℂ × ℂ) : Prop :=
  if n = 0 then u.2 = 0 else u.1 = 0

theorem pole_unique (hm : m = 1 ∨ m = 2) (n n' : Fin m)
    (u : ℂ × ℂ) (hu : u ≠ 0)
    (h : pole n.val u) (h' : pole n'.val u) :
    n = n' := by
  simp only [pole] at h h'
  split at h <;> split at h' <;> try omega
  all_goals exfalso; apply hu; ext <;> assumption

theorem pole_some (hm : m = 1 ∨ m = 2) (u : ℂ × ℂ) :
    (∃ n : Fin m, pole n.val u) ↔ u.2 = 0 ∨ m = 2 ∧ u.1 = 0 := by
  rcases hm with rfl | rfl <;> simp [pole, Fin.exists_fin_succ]

/-- First-derivative data to feed into `atom_deriv`: curve q through 1 or j
with off-diagonal velocity v in right trivialization. -/
def PoleCurve (n : ℕ) (q : ℝ → ℂ × ℂ) (v : ℂ) : Prop :=
  ∃ z' w',
    HasDerivAt (fun t => (q t).1) z' 0 ∧
    HasDerivAt (fun t => (q t).2) w' 0 ∧
    if n = 0 then (q 0).1 = 1 ∧ (q 0).2 = 0 ∧ w' = v
             else (q 0).1 = 0 ∧ (q 0).2 = 1 ∧ z' = -v

namespace Pattern

variable (P : Pattern s m)

theorem sec_zero (q : Q)
    (hna : ∀ j ∉ Set.range (@ax s), (q j).1 ≠ 0) :
    P.sec q = 0 ↔ ∃ r : s → Fin m, ∀ i, pole (r i).val (q (ax i)) := by
  rw [← Classical.skolem (p := fun (i : s) (n : Fin m) => pole n.val (q (ax i))), funext_iff]
  apply forall_congr'
  intro i
  unfold sec
  rw [Pi.zero_apply, mul_eq_zero, or_iff_right (P.other_ne _ _ hna), pole_some P.hm]
  simpa [P.abs] using (atom_zero (P.k i (ax i)) (q (ax i)).1 (q (ax i)).2)

theorem sec_deriv (q : ℝ → Q) (r : s → Fin m) (v : s → ℂ)
    (hq : DifferentiableAt ℝ q 0)
    (hna : ∀ j ∉ Set.range (@ax s), (q 0 j).1 = 1)
    (hp : ∀ i, PoleCurve (r i).val (fun t => q t (ax i)) (v i)) :
    HasDerivAt (fun t => P.sec (q t)) (fun i => sgn (P.k i (ax i)) (v i)) 0 := by
  rw [hasDerivAt_pi]
  intro i
  obtain ⟨z', w', hz, hw, h⟩ := hp i
  have hm' (hr : (r i).val ≠ 0) : (P.k i (ax i)).natAbs = 2 := by
    rw [P.abs]
    have := P.hm
    omega
  have da : HasDerivAt (fun t => atom (P.k i (ax i)) (q t (ax i))) (sgn (P.k i (ax i)) (v i)) 0 := by
    refine atom_deriv _ (fun t => (q t (ax i)).1) (fun t => (q t (ax i)).2) _ _ _ hz hw ?_
    split at h
    · exact .inl h
    · exact .inr ⟨h.1, h.2.1, h.2.2, hm' ‹_›⟩
  have a0 : atom (P.k i (ax i)) (q 0 (ax i)) = 0 := by
    apply (atom_zero _ (q 0 (ax i)).1 (q 0 (ax i)).2).mpr
    split at h
    · exact .inl h.2.1
    · exact .inr ⟨hm' ‹_›, h.1⟩
  have db : DifferentiableAt ℝ (fun t => P.other i (q t)) 0 :=
    ((P.smooth_other i).differentiable (by simp) _).comp _ hq
  simpa [a0, P.other_one i _ hna] using! db.hasDerivAt.mul da

end Pattern

end

/-! ## The product quaternion group -/

section

variable {s : Finset (Fin 3)} {m : ℕ}

def coords (g : CoveringGaugeGroup) : Q :=
  Fin.snoc (fun i => ((CoveringGaugeGroup.pr i g).a, (CoveringGaugeGroup.pr i g).b))
    ((CoveringGaugeGroup.last g : ℂ), 0)

theorem coords_cast (g : CoveringGaugeGroup) (i : Fin 3) :
    coords g i.castSucc = ((CoveringGaugeGroup.pr i g).a, (CoveringGaugeGroup.pr i g).b) :=
  Fin.snoc_castSucc ..

theorem coords_last (g : CoveringGaugeGroup) :
    coords g (Fin.last 3) = ((CoveringGaugeGroup.last g : ℂ), 0) :=
  Fin.snoc_last ..

theorem coords_diag (g : CoveringGaugeGroup) (d : DiagonalTorus) (i : Fin 4) :
    coords (DiagonalTorus.lift d * g) i =
      ((d i : ℂ) * (coords g i).1, (d i : ℂ) * (coords g i).2) := by
  cases i using Fin.lastCases
  · rw [coords_last, coords_last, map_mul, DiagonalTorus.last_lift]
    simp
  · rw [coords_cast, coords_cast, map_mul, DiagonalTorus.pr_lift]
    simp [Sp1.a_mul, Sp1.b_mul]

theorem coords_inactive (g : CoveringGaugeGroup) (hg : g ∈ LiftedCentralizer s)
    (i : Fin 4) (hi : i ∉ range (@ax s)) : (coords g i).1 ≠ 0 := by
  cases i using Fin.lastCases with
  | last => rw [coords_last]; simp
  | cast j =>
    obtain ⟨d, hd⟩ := (mem_CenLift.mp hg) j
      (fun h => hi ⟨⟨_, h⟩, rfl⟩)
    rw [coords_cast, ← hd]
    simp

/-- Factor-wise representative for a pole: 1 or j. -/
def pick (n : ℕ) : Sp1 := if n = 0 then 1 else Sp1.j

theorem pick_pole (q : Sp1) (n : ℕ) :
    pole n (q.a, q.b) ↔ q * (pick n)⁻¹ ∈ Sp1.diag.range := by
  rw [Sp1.mem_diag_iff]
  by_cases h : n = 0 <;> simp [pick, pole, h, Sp1.b_mul]

/-- Representatives for each pole pattern in the product. -/
def tip (r : s → Fin m) : CoveringGaugeGroup :=
  CoveringGaugeGroup.mk (fun i => if h : i ∈ s then pick (r ⟨i, h⟩).val else 1) 1

theorem tip_pr (r : s → Fin m) (i : s) :
    CoveringGaugeGroup.pr i (tip r) = pick (r i).val := by simp [tip, i.property]

theorem tip_pr_out (r : s → Fin m) (i : Fin 3) (hi : i ∉ s) :
    CoveringGaugeGroup.pr i (tip r) = 1 := by simp [tip, hi]

theorem tip_mem (r : s → Fin m) : tip r ∈ LiftedCentralizer s := by
  rw [mem_CenLift]
  intro i hi
  rw [tip_pr_out r i hi]; exact one_mem _

theorem tip_inactive (r : s → Fin m)
    (i : Fin 4) (hi : i ∉ range (@ax s)) : (coords (tip r) i).1 = 1 := by
  cases i using Fin.lastCases with
  | last => rw [coords_last]; rfl
  | cast j =>
    rw [coords_cast, tip_pr_out r j (fun h => hi ⟨⟨_, h⟩, rfl⟩)]
    rfl

theorem tip_poles (r : s → Fin m) (g : CoveringGaugeGroup) (hg : g ∈ LiftedCentralizer s) :
    (∀ i, pole (r i).val (coords g (ax i))) ↔ g * (tip r)⁻¹ ∈ LiftedCentralizer ∅ := by
  have eq (i : s) : pole (r i).val (coords g (ax i)) ↔
      CoveringGaugeGroup.pr i (g * (tip r)⁻¹) ∈ Sp1.diag.range := by
    rw [ax, coords_cast, pick_pole, map_mul, map_inv, tip_pr]
  rw [mem_CenLift]
  constructor
  · intro h j _
    by_cases hj : j ∈ s
    · exact (eq ⟨_, hj⟩).mp (h _)
    · exact mem_CenLift.mp (mul_mem hg (inv_mem (tip_mem r))) j hj
  · intro h i
    exact (eq i).mpr (h i (by simp))

theorem tip_unique (hm : m = 1 ∨ m = 2) (g : CoveringGaugeGroup) (hg : g ∈ LiftedCentralizer s)
    (r r' : s → Fin m)
    (h : g * (tip r)⁻¹ ∈ LiftedCentralizer ∅) (h' : g * (tip r')⁻¹ ∈ LiftedCentralizer ∅) :
    r = r' := by
  funext i
  apply pole_unique hm _ _ _ _ ((tip_poles _ _ hg).mpr h i)
    ((tip_poles _ _ hg).mpr h' i)
  rw [ax, coords_cast]
  generalize CoveringGaugeGroup.pr i g = q
  intro hq
  have ha : q.a = 0 := congrArg Prod.fst hq
  have hb : q.b = 0 := congrArg Prod.snd hq
  simpa [ha, hb] using q.ab_normSq

namespace Pattern

variable (P : Pattern s m)

/-- Polynomial field on the product group. -/
def F (g : CoveringGaugeGroup) : s → ℂ :=
  P.sec (coords g)

theorem F_diag (d : DiagonalTorus) (g : CoveringGaugeGroup) (i : s) :
    P.F (DiagonalTorus.lift d * g) i = (DiagonalTorus.pairing (P.k i) d : ℂ) * P.F g i := by
  rw [DiagonalTorus.pairing_apply]
  exact P.sec_diag _ _ d (coords_diag g d) i

theorem F_zero (g : CoveringGaugeGroup) (hg : g ∈ LiftedCentralizer s) :
    P.F g = 0 ↔ ∃ r : s → Fin m, g * (tip r)⁻¹ ∈ LiftedCentralizer ∅ := by
  rw [F, P.sec_zero _ (coords_inactive g hg)]
  exact exists_congr (fun r => tip_poles r g hg)

end Pattern

/-- Infinitesimal w-component in factor i. -/
def off (i : Fin 3) : GaugeAlgebra →L[ℝ] ℂ :=
  Sp1.qb ∘L ImaginaryQuaternion.quat ∘L GaugeAlgebra.pr i

theorem off_central (ξ : GaugeAlgebra) :
    ξ ∈ CentralizerAlgebra s ↔ ∀ i ∉ s, off i ξ = 0 := by
  rw [mem_CenLie]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  rw [Complex.ext_iff]
  change _ ↔ ξ (.inl (i, 2)) = 0 ∧ ξ (.inl (i, 1)) = 0
  constructor
  · intro h
    exact ⟨h _ (by decide), h _ (by decide)⟩
  · rintro ⟨h, k⟩ j hj
    fin_cases j
    · contradiction
    · exact k
    · exact h

theorem off_surjective (v : Fin 3 → ℂ) : ∃ ξ, ∀ i, off i ξ = v i := by
  refine ⟨GaugeAlgebra.mk (fun i => ImaginaryQuaternion.mk 0 (v i).im (v i).re) 0, ?_⟩
  intro i
  exact Complex.ext rfl rfl

namespace Pattern

variable (P : Pattern s m)

/-- The signed (possibly conjugated) row differential. -/
def wind : GaugeAlgebra →L[ℝ] (s → ℂ) :=
  ContinuousLinearMap.pi fun i =>
    (sgn (P.k i (ax i))).toContinuousLinearMap ∘L off i

theorem wind_apply (ξ : GaugeAlgebra) (i : s) :
    P.wind ξ i = sgn (P.k i (ax i)) (off i ξ) := rfl

/-- Effect on the differential of multiplying the raising-root coordinate
by i: a quarter turn whose sign is determined by the character. -/
theorem wind_quarter (ξ η : GaugeAlgebra) (i : s)
    (h : GaugeAlgebra.root (.inl (i, 1)) η = Complex.I * GaugeAlgebra.root (.inl (i, 1)) ξ) :
    P.wind η i =
      (if P.k i (ax i) < 0 then -Complex.I else Complex.I) * P.wind ξ i := by
  have hoff : off i η = Complex.I * off i ξ := by
    rw [GaugeAlgebra.root_inl, GaugeAlgebra.root_inl, ImaginaryQuaternion.root_one_qb, ImaginaryQuaternion.root_one_qb, ← mul_div_assoc,
      mul_left_comm Complex.I] at h
    have hr : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
    exact mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) ((div_left_inj' hr).mp h)
  rw [wind_apply, wind_apply, hoff]
  unfold sgn
  split <;> simp

theorem wind_ker (ξ : GaugeAlgebra) (hξ : ξ ∈ CentralizerAlgebra s) :
    P.wind ξ = 0 ↔ ξ ∈ CentralizerAlgebra ∅ := by
  rw [off_central] at hξ ⊢
  simp only [funext_iff, wind_apply, Pi.zero_apply, ContinuousLinearEquiv.map_eq_zero_iff]
  constructor
  · intro h i _
    by_cases hi : i ∈ s
    · exact h ⟨i, hi⟩
    · exact hξ i hi
  · exact fun h i => h i (by simp)

theorem wind_surjective (v : s → ℂ) : ∃ ξ ∈ CentralizerAlgebra s, P.wind ξ = v := by
  let u (i : s) := (sgn (P.k i (ax i))).symm (v i)
  obtain ⟨ξ, hξ⟩ := off_surjective (fun i => if h : i ∈ s then u ⟨i, h⟩ else 0)
  refine ⟨ξ, (off_central ξ).mpr ?_, ?_⟩
  · intro i hi
    simp [hξ, hi]
  · funext i
    simp [wind_apply, hξ, i.property, u]

end Pattern

end

/-! ## Smoothness and pole differentials -/

section

theorem smooth_coords : Smooth ⊤ coords := by
  apply smooth_pi.mpr
  intro i
  cases i using Fin.lastCases with
  | last =>
    simp_rw [coords_last]
    exact (CircleLie.smooth_coe.comp CoveringGaugeGroup.smooth_last).prodMk smooth_const
  | cast j =>
    simp_rw [coords_cast]
    have h := Sp1.smooth_coe.comp (CoveringGaugeGroup.smooth_pr j)
    exact ((Smooth.of_contDiff Sp1.qa.contDiff).comp h).prodMk
      ((Smooth.of_contDiff Sp1.qb.contDiff).comp h)

theorem curve_pick (x : ImaginaryQuaternion) (n : ℕ) :
    PoleCurve n
      (fun t =>
        let q := Lie.exp Sp1 (t • x) * pick n
        (q.a, q.b))
      (Sp1.qb (ImaginaryQuaternion.quat x)) := by
  let q (t : ℝ) := Lie.exp Sp1 (t • x) * pick n
  have hd : HasDerivAt (fun t : ℝ => (q t : ℍ)) (ImaginaryQuaternion.quat x * pick n) 0 :=
    (Sp1.exp_deriv x).mul_const _
  refine ⟨_, _, Sp1.qa.hasFDerivAt.comp_hasDerivAt _ hd,
    Sp1.qb.hasFDerivAt.comp_hasDerivAt _ hd, ?_⟩
  by_cases h : n = 0
  · simp [pick, h]
  · simp [pick, h, Sp1.qa_mul, -Sp1.coe_j]

namespace Pattern
variable {s : Finset (Fin 3)} {m : ℕ} (P : Pattern s m)

theorem smooth_F : Smooth ⊤ P.F :=
  (Smooth.of_contDiff P.smooth_sec).comp smooth_coords

theorem F_deriv (r : s → Fin m) (ξ : GaugeAlgebra) :
    HasDerivAt (fun t : ℝ => P.F (Lie.exp CoveringGaugeGroup (t • ξ) * tip r)) (P.wind ξ) 0 := by
  refine P.sec_deriv (fun t : ℝ => coords (Lie.exp CoveringGaugeGroup (t • ξ) * tip r)) r
    (fun i => off i ξ) ?_ ?_ ?_
  · have h : Smooth ⊤ (fun t : ℝ => t • ξ) := Smooth.of_contDiff (by fun_prop)
    exact (smooth_coords.comp (((Lie.smooth_exp CoveringGaugeGroup).comp h).gmul smooth_const)).contDiff
      |>.differentiable (by simp) 0
  · intro j hj
    simpa using tip_inactive r j hj
  · intro i
    simp_rw [ax, coords_cast, map_mul, tip_pr, CoveringGaugeGroup.pr_exp, map_smul]
    exact curve_pick _ _

end Pattern

end

/-! ## Descent to effective group; conclusion -/

section

section
variable {s : Finset (Fin 3)}

def diagIncl (s : Finset (Fin 3)) : CentralizerGroup ∅ →G CentralizerGroup s :=
  CentralizerGroup.incl (Finset.empty_subset s)

theorem sub_injective : Injective (CentralizerGroup.sub s) := CentralizerGroup.val_injective

theorem proj_mem {g : CoveringGaugeGroup} :
    GaugeGroup.proj g ∈ Centralizer s ↔ g ∈ LiftedCentralizer s :=
  Centralizer.proj_mem s g

theorem diagIncl_sub (x : CentralizerGroup ∅) :
    CentralizerGroup.sub s (diagIncl s x) = CentralizerGroup.sub ∅ x := by rfl

theorem diagIncl_range (x : CentralizerGroup s) :
    x ∈ range (diagIncl s) ↔ CentralizerGroup.sub s x ∈ Centralizer ∅ := by
  constructor
  · rintro ⟨x, rfl⟩
    rw [diagIncl_sub]
    exact x.val_mem
  · intro hx
    exact ⟨⟨_, hx⟩, rfl⟩

theorem diagIncl_injective : Injective (diagIncl s) := by
  intro x y h
  apply sub_injective
  rw [← diagIncl_sub (s := s), ← diagIncl_sub (s := s), h]

def embedGA (s : Finset (Fin 3)) : Lie (CentralizerGroup s) →L[ℝ] GaugeAlgebra :=
  (CentralizerAlgebra s).subtypeL

theorem embedGA_range (ξ : GaugeAlgebra) :
    ξ ∈ range (embedGA s) ↔ ξ ∈ CentralizerAlgebra s := by
  constructor
  · rintro ⟨η, rfl⟩
    exact (η : CentralizerAlgebra s).property
  · exact fun h => ⟨(⟨ξ, h⟩ : CentralizerAlgebra s), rfl⟩

theorem diagIncl_tangent (ξ : Lie (CentralizerGroup s)) :
    ξ ∈ range (diagIncl s).dLie ↔ embedGA s ξ ∈ CentralizerAlgebra ∅ := by
  rw [diagIncl, CentralizerGroup.dLie_incl]
  constructor
  · rintro ⟨η, rfl⟩
    exact (η : CentralizerAlgebra ∅).property
  · intro h
    exact ⟨(⟨_, h⟩ : CentralizerAlgebra ∅), rfl⟩

theorem proj_exp (ξ : Lie (CentralizerGroup s)) :
    GaugeGroup.proj (Lie.exp CoveringGaugeGroup (embedGA s ξ)) = CentralizerGroup.sub s (Lie.exp (CentralizerGroup s) ξ) := by
  rfl

theorem proj_diag (d : DiagonalTorus) :
    GaugeGroup.proj (DiagonalTorus.lift d) = CentralizerGroup.sub ∅ (CentralizerGroup.diag ∅ d) := by rfl

theorem ker_diag (g : CoveringGaugeGroup) (hg : GaugeGroup.proj g = 1) :
    ∃ d : DiagonalTorus, g = DiagonalTorus.lift d ∧ CentralizerGroup.diag ∅ d = 1 := by
  have hd : g ∈ LiftedCentralizer ∅ :=
    proj_mem.mp (hg ▸ (Centralizer ∅).one_mem)
  rw [LiftedCentralizer.empty] at hd
  obtain ⟨d, rfl⟩ := hd
  refine ⟨d, rfl, sub_injective ?_⟩
  rw [← proj_diag, hg, map_one]

theorem tip_exists {m : ℕ} (r : s → Fin m) :
    ∃ x, GaugeGroup.proj (tip r) = CentralizerGroup.sub s x :=
  ⟨⟨_, proj_mem.mpr (tip_mem r)⟩, rfl⟩

theorem lift_mem (x : CentralizerGroup s) :
    ∃ g ∈ LiftedCentralizer s, GaugeGroup.proj g = CentralizerGroup.sub s x := by
  exact x.val_mem

theorem coset (x y : CentralizerGroup s) (g k : CoveringGaugeGroup)
    (hx : GaugeGroup.proj g = CentralizerGroup.sub s x) (hy : GaugeGroup.proj k = CentralizerGroup.sub s y) :
    x * y⁻¹ ∈ range (diagIncl s) ↔ g * k⁻¹ ∈ LiftedCentralizer ∅ := by
  rw [diagIncl_range, ← proj_mem]
  rw [map_mul, map_mul, map_inv, map_inv, hx, hy]

end

section

variable
    {H : Type} [Group H] [TopologicalSpace H] [Space H]
    {τ : H →G CentralizerGroup ∅}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Finset (Fin 3)} {m : ℕ}
    (P : Pattern s m) (σ : SmoothRepresentation H V) (e : V ≃L[ℝ] (s → ℂ))
    (hσ : ∀ h d, τ h = CentralizerGroup.diag ∅ d → ∀ v i,
      e (σ.lin h v) i = (DiagonalTorus.pairing (P.k i) d : ℂ) * e v i)

include hσ

theorem field_diag (g : CoveringGaugeGroup) (h : H) (d : DiagonalTorus)
    (hd : τ h = CentralizerGroup.diag ∅ d) :
    e.symm (P.F (DiagonalTorus.lift d * g)) = σ.lin h (e.symm (P.F g)) := by
  apply e.injective
  funext i
  rw [hσ h d hd, e.apply_symm_apply, e.apply_symm_apply]
  exact P.F_diag d g i

/-- Character compatibility at 1 implies invariance under the central
kernel: take any d lifting 1 in the torus quotient and use `field_diag`. -/
theorem field_const (g k : CoveringGaugeGroup) (eq : GaugeGroup.proj g = GaugeGroup.proj k) :
    e.symm (P.F g) = e.symm (P.F k) := by
  obtain ⟨d, hd, h1⟩ := ker_diag (g * k⁻¹) (by simp [eq])
  rw [show g = DiagonalTorus.lift d * k by rw [← hd]; simp,
    field_diag P σ e hσ _ 1 _ (by rw [h1, map_one]), map_one]
  rfl

theorem field_down :
    ∃ f : GaugeGroup → V, Smooth ⊤ f ∧ ∀ g, f (GaugeGroup.proj g) = e.symm (P.F g) := by
  choose lift hl using GaugeGroup.proj_surjective
  let f (x : GaugeGroup) := e.symm (P.F (lift x))
  have hf (g) : f (GaugeGroup.proj g) = e.symm (P.F g) :=
    field_const P σ e hσ _ _ (hl _)
  refine ⟨f, GaugeGroup.proj_smoothCover.descend ?_, hf⟩
  simp_rw [hf]
  exact (smooth_iff.mpr e.symm.contDiff).comp P.smooth_F

/-- Assemble the boundary test on `CentralizerGroup s`:
root representatives are projections of `tip` (for each active
factor, m choices); linear quotient map given by `Pattern.wind`. -/
theorem central_test :
    ∃ T : FieldTest τ (diagIncl s) σ (s → Fin m),
      T.q = e.symm.toContinuousLinearMap ∘L P.wind ∘L embedGA s := by
  obtain ⟨f, sm, hf⟩ := field_down P σ e hσ
  choose root hr using (tip_exists (s := s) (m := m))
  refine ⟨{
    q := e.symm.toContinuousLinearMap ∘L P.wind ∘L embedGA s
    surjective := ?_
    exact := ?_
    rep_kernel := ?_
    f := f ∘ CentralizerGroup.sub s
    sm := sm.comp (CentralizerGroup.sub s).smooth
    equiv := ?_
    root := root
    zeros := ?_
    unique := ?_
    deriv := ?_
  }, rfl⟩
  · intro v
    obtain ⟨ξ, hξ, hv⟩ := P.wind_surjective (e v)
    obtain ⟨ξ, rfl⟩ := (embedGA_range _).mpr hξ
    exact ⟨ξ, by simp [hv]⟩
  · intro ξ
    have hξ := (embedGA_range _).mp (mem_range_self (f := embedGA s) ξ)
    rw [diagIncl_tangent]
    simpa using P.wind_ker _ hξ
  · intro h hh
    ext v
    apply e.injective
    funext i
    change _ = e v i
    simpa using hσ h 1 (by simp [hh]) v i
  · intro h x
    obtain ⟨g, -, hx⟩ := lift_mem x
    obtain ⟨d, hd⟩ := CentralizerGroup.diag_surjective (τ h)
    simp only [Function.comp_apply]
    rw [map_mul, diagIncl_sub, ← hx, ← hd, ← proj_diag, ← map_mul, hf, hf]
    exact field_diag P σ e hσ _ _ _ hd.symm
  · intro x
    obtain ⟨g, hg, hx⟩ := lift_mem x
    rw [Function.comp_apply, ← hx, hf]
    simp only [map_eq_zero_iff _ e.symm.injective, P.F_zero g hg]
    exact exists_congr fun i => (coset x _ g _ hx (hr i)).symm
  · intro x i j hx hy
    obtain ⟨g, hg, hg'⟩ := lift_mem x
    exact tip_unique P.hm g hg i j
      ((coset _ _ _ _ hg' (hr i)).mp hx)
      ((coset _ _ _ _ hg' (hr j)).mp hy)
  · intro i ξ
    simp only [Function.comp_apply]
    simp_rw [map_mul, ← hr i, ← proj_exp, ← map_mul, hf, map_smul]
    exact e.symm.hasFDerivAt.comp_hasDerivAt _ (P.F_deriv i (embedGA s ξ))

end

variable
    {G H : Type}
    [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
    {s : Finset (Fin 3)}
    {πb : G →G CentralizerGroup s} {inc : H →G G} {τ : H →G CentralizerGroup ∅}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

public theorem euler
    (side : FlagSide πb inc τ) (σ : SmoothRepresentation H V) (e : V ≃L[ℝ] (s → ℂ))
    (k : s → Fin 4 → ℤ)
    (sparse : ∀ i j : s, j ≠ i → k i j.val.castSucc = 0)
    (m : ℕ) (hm : m = 1 ∨ m = 2)
    (hk : ∀ i : s, (k i i.val.castSucc).natAbs = m)
    (hσ : ∀ h d, τ h = CentralizerGroup.diag ∅ d → ∀ v i,
      e (σ.lin h v) i = (DiagonalTorus.pairing (k i) d : ℂ) * e v i) :
    ∃ d : EulerProblem inc σ (m ^ s.card), ∀ (ξ η : Lie G) (i : s),
      GaugeAlgebra.root (.inl (i, 1)) ((CentralizerGroup.sub s).dLie (πb.dLie η)) =
        Complex.I * GaugeAlgebra.root (.inl (i, 1)) ((CentralizerGroup.sub s).dLie (πb.dLie ξ)) →
      e (d.p η) i =
        (if k i i.val.castSucc < 0 then -Complex.I else Complex.I) * e (d.p ξ) i := by
  have sq : Square πb inc τ (diagIncl s) :=
    ⟨side.embedding, side.range_inc, side.surjective, side.comm, diagIncl_injective⟩
  let P : Pattern s m := ⟨k, hm, hk, sparse⟩
  obtain ⟨T, hq⟩ := central_test P σ e hσ
  let equiv : Fin (m ^ s.card) ≃ (s → Fin m) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  obtain ⟨d, hp⟩ := transfer sq T equiv
  refine ⟨d, ?_⟩
  intro ξ η i h
  rw [hp, hq]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, e.apply_symm_apply]
  apply P.wind_quarter
  rw [CentralizerGroup.dLie_sub] at h
  exact h

end

end Yamabe.TorusCap.FlagComparison

end

end OAI
