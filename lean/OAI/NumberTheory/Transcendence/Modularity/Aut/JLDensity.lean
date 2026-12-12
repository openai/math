module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.JLSteps
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmProduct
public import OAI.NumberTheory.Transcendence.Modularity.Aut.JLExpand
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Density lemma

`JL.Density`: Thinness in each ramified coordinate.
Also some definite trace estimates we'll reuse in synthesis.

The strategy is to embed the multiplicity at finite level
into the space of functions at that level by evaluating at
a carefully chosen away vector. The amplifier assembled
in Expand makes its dimension a vanishing fraction of ambient.

This is needed so character matching off-center suffices.
-/

@[expose] public section
noncomputable section

open Nat (Primes)
open Function Module
open scoped ComplexConjugate

namespace OAI.NumberTheory.Transcendence.Modularity.JL

variable {S : Finset Primes} (D : Definite S)
  {τ : Rep.{0} ℂ (GLAd.Away S)}

section unitary

/-! ## Saturation in trace estimate -/

section

open scoped InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

private lemma saturation (f : End ℂ V) (hn : ∀ v, ‖f v‖ = ‖v‖) :
    ‖LinearMap.trace ℂ V f‖ ≤ finrank ℂ V ∧
    ∀ c : ℂ, 1 ≤ ‖c‖ → LinearMap.trace ℂ V f = finrank ℂ V * c → ∀ v, f v = c • v := by
  let b := stdOrthonormalBasis ℂ V
  rw [LinearMap.trace_eq_sum_inner f b]
  constructor
  · apply (norm_sum_le ..).trans
    trans ∑ _ : Fin (finrank ℂ V), (1:ℝ)
    · exact Finset.sum_le_sum fun i _ =>
        (norm_inner_le_norm _ _).trans (by simp [hn])
    · simp
  intro c hc e
  have hz : ∑ i, ‖c • b i - f (b i)‖^2 ≤ 0 := by
    simp_rw [norm_sub_sq (𝕜 := ℂ), norm_smul, hn, b.norm_eq_one, inner_smul_left]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← map_sum,
      ← Finset.mul_sum,
      e, mul_left_comm (conj c), ← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm]
    simp [-Complex.ofReal_pow]
    linarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hc) (Nat.cast_nonneg (finrank ℂ V))]
  have he : c • (1 : End ℂ V) = f := by
    refine b.toBasis.ext fun i => ?_
    have h := (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hz
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (h.antisymm (sq_nonneg _))))
  intro v
  rw [← he]
  rfl

end

private lemma nt (ht : τ.IsAI) : Nontrivial τ := by
  have : τ.ρ.IsIrreducible := ht.irred
  exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GLAd.Away S)) τ.ρ.asModule

private def see (v : τ) : D.M τ →ₗ[ℂ] D.aut :=
  (D.aut.multEval τ v).toLinearMap

private lemma see_inj (ht : τ.IsAI) {v : τ} (hv : v ≠ 0) : Injective (see D v) := by
  have : τ.ρ.IsIrreducible := ht.irred
  rw [injective_iff_map_eq_zero]
  intro f he
  refine (Representation.IsIrreducible.injective_or_eq_zero f).resolve_left fun hi =>
    hv (hi (he.trans (map_zero f).symm))

variable [Definite.Theory]

open scoped ComplexOrder

private lemma un (ht : τ.IsAI) [Nontrivial (D.M τ)] (g) (v) (c : ℂ)
    (hv : v ≠ 0) (he : τ.ρ g v = c • v) : ‖c‖ = 1 := by
  obtain ⟨f, hf⟩ := exists_ne (0 : D.M τ)
  obtain ⟨p, _, hp, h⟩ := D.lattice.unitary
  have hx : f v ≠ 0 := (map_ne_zero_iff _ (see_inj D ht hv)).mpr hf
  have he' := h (g, 1) (f v) (f v)
  rw [← D.aut.mult_apply_ρ, he, map_smul, map_smulₛₗ p, LinearMap.smul_apply, map_smul,
      smul_smul, smul_eq_mul, ← Complex.normSq_eq_conj_mul_self] at he'
  have e := (mul_eq_right₀ (hp _ hx).ne').mp he'
  rw [← Complex.ofReal_one, Complex.ofReal_inj, ← Complex.sq_norm] at e
  nlinarith [norm_nonneg c]

omit [Definite.Theory] in
private lemma saturation_pull {V E : Type} [AddCommGroup V] [AddCommGroup E] [Module ℂ V]
    [Module ℂ E] [FiniteDimensional ℂ V]
    (p : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ)
    (hc : ∀ x y, conj (p x y) = p y x)
    (e : V →ₗ[ℂ] E)
    (pos : ∀ x, x ≠ 0 → 0 < p (e x) (e x))
    (f : End ℂ V)
    (hn : ∀ x, p (e (f x)) (e (f x)) = p (e x) (e x)) :
    ‖LinearMap.trace ℂ V f‖ ≤ finrank ℂ V ∧
    ∀ c : ℂ, 1 ≤ ‖c‖ → LinearMap.trace ℂ V f = finrank ℂ V * c → ∀ v, f v = c • v := by
  let core : InnerProductSpace.Core ℂ V := {
    inner x y := p (e x) (e y)
    conj_inner_symm x y := hc _ _
    re_inner_nonneg x := by
      rcases eq_or_ne x 0 with rfl | hne
      · change 0 ≤ (p (e 0) (e 0)).re
        simp
      exact (Complex.lt_def.mp (pos _ hne)).1.le
    add_left x y z := by
      change p (e (x+y)) _ = p (e x) _ + p (e y) _
      rw [map_add, map_add, LinearMap.add_apply]
    smul_left x y c := by
      change p (e (c • x)) _ = _ * p (e x) _
      rw [map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
    definite x he := by by_contra hx; exact (pos _ hx).ne' he
  }
  let : NormedAddCommGroup V := @InnerProductSpace.Core.toNormedAddCommGroup _ _ _ _ _ core
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore core.toCore
  refine saturation f (fun x => ?_)
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) x]
  congr 2
  exact hn x

/-- Finite-level unitary saturation for multiplicities. -/
lemma Msat [ProductTheory] (ht : τ.IsAI) {H : Subgroup (DR S)} (hH : H.IsCO) {d}
    (hd : d ∈ Subgroup.normalizer (H : Set (DR S))) :
    ‖(D.M τ).cosetTrace d H‖ ≤ finrank ℂ ((D.M τ).Fixed H) ∧
    ∀ c : ℂ, 1 ≤ ‖c‖ →
      (D.M τ).cosetTrace d H = (D.M τ).cosetTrace 1 H * c →
      ∀ f ∈ (D.M τ).Fixed H, (D.M τ).ρ d f = c • f := by
  have had := D.adm.mult_adm ht
  let V := (D.M τ).Fixed H
  have : FiniteDimensional ℂ V := had.finite H hH.isOpen
  have := nt ht
  obtain ⟨v, hv⟩ := exists_ne (0 : τ)
  obtain ⟨p, hc, hp, hi⟩ := D.lattice.unitary
  let e := (see D v).comp V.subtype
  have pos (x : V) (hx : x ≠ 0) : 0 < p (e x) (e x) :=
    hp _ ((map_ne_zero_iff e ((see_inj D ht hv).comp V.subtype_injective)).mpr hx)
  let F : End ℂ V := (D.M τ).cosetEnd d H
  have act (x : V) : (F x).1 = (D.M τ).ρ d x.1 :=
    had.smooth.coe_cosetEnd_of_normalizer hH.isCompact hd x
  have hn (x) : p (e (F x)) (e (F x)) = p (e x) (e x) := by
    change p ((F x).1 v) ((F x).1 v) = p (x.1 v) (x.1 v)
    rw [act x]
    exact hi (1, d) _ _
  obtain ⟨hb, hs⟩ := saturation_pull p hc e pos F hn
  rw [had.cosetTrace_one hH]
  exact ⟨hb, fun c hc he f hf => (act ⟨f, hf⟩).symm.trans
    (congrArg Subtype.val (hs c hc he ⟨f, hf⟩))⟩

end unitary

/-! ## A bound on dimension from averaging identities -/

section

variable {X : Type} [Fintype X]

private lemma frame (V : Submodule ℂ (EuclideanSpace ℂ X)) (c : ℝ)
    (h : ∀ f ∈ V, ∀ x, c * ‖f x‖^2 ≤ ‖f‖^2) :
    c * finrank ℂ V ≤ Fintype.card X := by
  classical
  let b := stdOrthonormalBasis ℂ V
  have e : (finrank ℂ V : ℝ) = ∑ i, ∑ x, ‖(b i).1 x‖^2 := by
    have hb (i) : ‖(b i).1‖ = 1 := b.norm_eq_one _
    simp [← EuclideanSpace.norm_sq_eq, hb]
  rw [e, Finset.sum_comm, Finset.mul_sum]
  trans ∑ _ : X, (1:ℝ)
  · refine Finset.sum_le_sum (fun x _ => ?_)
    let z := V.orthogonalProjectionOnto (EuclideanSpace.single x 1)
    have hz (f : V) : f.1 x = inner ℂ z f := by
      simp only [map_one, one_mul, z, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
        EuclideanSpace.inner_single_left]
    simp_rw [hz]
    rw [b.sum_sq_norm_inner_left]
    rcases eq_or_ne z 0 with he | hne
    · simp [he]
    apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne))
    rw [one_mul, mul_assoc, ← sq (‖z‖^2)]
    have hz' := h _ z.2 x
    rw [hz, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _)] at hz'
    exact hz'
  · simp

private lemma dimension {V : Type} [AddCommGroup V] [Module ℂ V]
    (f : V →ₗ[ℂ] X → ℂ) (hf : Injective f)
    (N : ℕ) (M : Fin N → ℕ) (hM : ∀ i, 0 < M i)
    (h : ∀ x, ∃ u : (Σ i, Fin (M i)) → X,
      Injective u ∧ ∀ i, ∃ a : ℂ, (M i : ℝ) ≤ ‖a‖^2 ∧ ∀ v,
        ∑ j, f v (u ⟨i, j⟩) = a * f v x) :
    (N : ℝ) * finrank ℂ V ≤ Nat.card X := by
  let l := (WithLp.linearEquiv 2 ℂ (X → ℂ)).symm
  let g := l.toLinearMap.comp f
  have hg : Injective g := l.injective.comp hf
  rw [Nat.card_eq_fintype_card, ← LinearMap.finrank_range_of_inj hg]
  apply frame
  rintro _ ⟨v, rfl⟩ x
  rw [EuclideanSpace.norm_sq_eq]
  obtain ⟨u, hu, e⟩ := h x
  change _ * ‖f v x‖^2 ≤ ∑ x, ‖f v x‖^2
  calc
    _ = ∑ _ : Fin N, ‖f v x‖^2 := by simp
    _ ≤ ∑ ij, ‖f v (u ij)‖^2 := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_le_sum (fun i _ => ?_)
      obtain ⟨a, ha, he⟩ := e i
      apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr (hM i))
      apply (mul_le_mul_of_nonneg_right ha (sq_nonneg (‖f v x‖))).trans
      rw [← mul_pow, ← norm_mul, ← he]
      apply (sq_le_sq₀ (by positivity) (by positivity) |>.mpr (norm_sum_le ..)).trans
      simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ))
        (fun j => ‖f v (u ⟨i, j⟩)‖)
    _ ≤ _ := by
      classical
      have hle := Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.image u)
        (f := fun x => ‖f v x‖^2) (fun _ => sq_nonneg _)
      rwa [Finset.sum_image hu.injOn] at hle

end

/-! ## Collision avoidance -/

variable [Definite.Theory] (A : Amplifier τ)

private lemma avoidance {C : Set (DAd S)} (hc : IsCompact C) (q : S) :
    ∃ U : Set (Dq q), IsOpen U ∧ ↑(Subgroup.center (Dq q)) ⊆ U ∧
      ∀ g ∈ C, g.2 q ∈ U → ∀ x : Z D.Γ, g • x = x → g ∈ Subgroup.center _ := by
  apply D.lattice.avoidance hc (DAd.continuous_ram S q q.property)
    (Subgroup.center (Dq q)) (· ∈ Subgroup.center _)
  intro r hr x y he
  rw [map_mul, map_mul, map_inv] at he
  apply Subgroup.Normal.conj_mem' (by infer_instance)
  apply (D.ram_center q q.property hr).mp
  replace he := Subgroup.Normal.mem_comm (H := Subgroup.center _) (by infer_instance) he
  simpa [← mul_assoc] using he

private abbrev Moves (N : ℕ) := Σ n : Fin N, Fin (A.count n)

private def elem {N} (i : Moves A N) : DAd S := (A.step i.1 i.2, 1)

private def clean (N : ℕ) (H : Subgroup (DR S)) :=
  ∀ x : Z D.Γ, Injective fun i : Moves A N =>
    Orb.mk (A.L.prod H) ((elem A i)⁻¹ • x)

/-- Finite list of moves: once the ramified level projects close enough to
center at one place, their targets are all distinct. Indeed a collision gives a
stabilizer element in compact C, and by quaternion centrality and lattice
avoidance this must be central, excluded by construction of the amplifier. -/
private lemma avoidance_steps (N : ℕ) {H : Subgroup (DR S)} (hH : H.IsCO) (q : S) :
    ∃ U : Set (Dq q), IsOpen U ∧ ↑(Subgroup.center (Dq q)) ⊆ U ∧
      ∀ J : Subgroup (DR S), J ≤ H → (∀ x ∈ J, x q ∈ U) → clean D A N J := by
  let b (i j : Moves A N) (g) := elem A j * g * (elem A i)⁻¹
  let C := ⋃ i, ⋃ j, b i j '' ↑(A.L.prod H)
  have hc : IsCompact C :=
    isCompact_iUnion fun i => isCompact_iUnion fun j =>
      (A.co.prod hH).isCompact.image (by unfold b; fun_prop)
  obtain ⟨U, ho, hz, ha⟩ := avoidance D hc q
  refine ⟨U, ho, hz, fun J hJ hq x i j e => ?_⟩
  obtain ⟨g, hg, he⟩ := Orb.mk_eq_mk.mp e
  obtain ⟨hg₁, hg₂⟩ := Subgroup.mem_prod.mp hg
  have hC : b i j g ∈ C := Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr
    ⟨j, g, Subgroup.mem_prod.mpr ⟨hg₁, hJ hg₂⟩, rfl⟩⟩
  have hU : (b i j g).2 q ∈ U := by simpa [b, elem] using hq g.2 hg₂
  replace ha := ha _ hC hU x (by unfold b; rw [mul_smul, mul_smul, he, smul_inv_smul])
  rw [Subgroup.center_prod, Subgroup.mem_prod] at ha
  obtain ⟨h₁, h₂⟩ := A.sep (m := i.1) (n := j.1) (i := i.2) (j := j.2) hg₁ ha.1
  rcases i with ⟨m, i⟩
  rcases j with ⟨n, j⟩
  cases (Fin.ext h₁ : m = n)
  cases (Fin.ext h₂ : i = j)
  rfl

private lemma clean_dimension (ht : τ.IsAI) {N : ℕ} {H : Subgroup (DR S)}
    (hH : H.IsCO) (hc : clean D A N H) :
    (N:ℝ) * finrank ℂ ((D.M τ).Fixed H) ≤ Nat.card (Orb (Z D.Γ) (A.L.prod H)) := by
  let W := A.L.prod H
  have ho := (A.co.prod hH).isOpen
  have := D.lattice.finite_orb ho
  let := Fintype.ofFinite (Orb (Z D.Γ) W)
  let V := (D.M τ).Fixed H
  let e : V →ₗ[ℂ] D.aut.Fixed W :=
    ((see D A.v).comp V.subtype).codRestrict _ (fun f => D.aut.mem_Fixed.mpr (by
      rintro ⟨g, d⟩ hg
      change D.aut.ρ (g, d) (f.1 A.v) = f.1 A.v
      rw [← D.aut.mult_apply_pair, (D.M τ).mem_Fixed.mp f.2 d hg.2,
        τ.mem_Fixed.mp A.mem g hg.1]))
  have hi : Injective e := fun f g h =>
    Subtype.ext (see_inj D ht A.ne (congrArg Subtype.val h))
  let b := B.fixedEquiv (X := Z D.Γ) (R := ℂ) ho
  apply dimension (b.toLinearMap.comp e) (b.injective.comp hi) N (fun i => A.count i)
    (fun i => A.pos _)
  -- Transplant the amplifier to averaging identities on X.
  intro y
  obtain ⟨x, rfl⟩ := Orb.mk_surjective y
  refine ⟨_, hc x, ?_⟩
  intro i
  obtain ⟨a, ha, he⟩ := A.amplify i
  refine ⟨a, ha, fun f => ?_⟩
  change ∑ j, B.eval x (D.aut.ρ (A.step i j, 1) (f.1 A.v)) =
    a • B.eval x (f.1 A.v)
  simp_rw [← D.aut.mult_apply_ρ]
  rw [← map_sum, ← map_sum, he, map_smul, map_smul]

/-! ## Thinness -/

variable [GLq.Hecke] [ProductTheory]

theorem trace_small (ht : τ.IsAI) {H : Subgroup (DR S)}
    (hH : H.IsCO) (q : S) {ε : ℝ} (he : 0 < ε) :
    ∃ U : Set (Dq q), IsOpen U ∧ ↑(Subgroup.center (Dq q)) ⊆ U ∧
      ∀ J : Subgroup (DR S), J.IsCO → J ≤ H → (∀ x ∈ J, x q ∈ U) →
      ∀ d ∈ Subgroup.normalizer (J : Set (DR S)),
        ‖(D.M τ).cosetTrace d J‖ ≤ ε * J.relIndex H := by
  rcases subsingleton_or_nontrivial (D.M τ) with h | h
  · refine ⟨Set.univ, isOpen_univ, Set.subset_univ _, fun J _ _ _ d _ => ?_⟩
    rw [Rep.cosetTrace_zero, norm_zero]; positivity
  have := nt ht
  obtain ⟨B⟩ := amplifier τ ht.adm (un D ht)

  let X (K : Subgroup (DR S)) := Orb (Z D.Γ) (B.L.prod K)
  obtain ⟨N, hN⟩ := exists_nat_gt ((Nat.card (X H) : ℝ) / ε)
  obtain ⟨U, ho, hz, ha⟩ := avoidance_steps D B N hH q
  refine ⟨U, ho, hz, fun J hJ hj hq d hd => ?_⟩
  have hdim := clean_dimension D B ht hJ (ha J hj hq)
  have := D.lattice.finite_orb (B.co.prod hH).isOpen
  have := finite_rcosets _ (B.co.prod hH) (B.co.prod hJ)
  have hcount : Nat.card (X J) ≤ Nat.card (X H) * J.relIndex H := by
    rw [← (slice_prod_right B.L).relIndex J H]
    exact Orb.card_le
  refine (Msat D ht hJ hd).1.trans ?_
  have pos : (0:ℝ) < N := lt_of_le_of_lt (by positivity) hN
  refine le_of_mul_le_mul_left (hdim.trans ?_) pos
  rw [← mul_assoc]
  have hc : (Nat.card (X J) : ℝ) ≤ Nat.card (X H) * (J.relIndex H : ℝ) := by exact_mod_cast hcount
  exact hc.trans (mul_le_mul_of_nonneg_right ((div_lt_iff₀ he).mp hN).le (Nat.cast_nonneg _))

theorem Density.assemblyStep : Density := by
  refine ⟨fun {S} D τ ht d H hH hn q => ?_⟩
  refine ⟨(DistRule.trace (D.adm.mult_adm ht)).localFactor d hH q, ?_⟩
  intro K hk z hz ε he
  let b (K : Subgroup (Dq q)) := box (update H q K)
  have co (J : Subgroup (Dq q)) (hj : J.IsCO) : (b J).IsCO := by
    refine co_box fun i => ?_
    rcases eq_or_ne i q with rfl | hne
    · simpa
    · simpa [hne] using hH i
  obtain ⟨U, ho, hU, h⟩ := trace_small D ht (co K hk) q he
  refine ⟨U, ho, hU, fun J hj e hu => ?_⟩
  have s := slice_box H q
  rw [← s.relIndex J K]
  apply h (b J) (co J hj) (s.mono e) (fun _ hx => hu (s.project _ hx))

  rw [Subgroup.mem_normalizer_iff]
  intro x
  unfold b
  rw [mem_box, mem_box]
  refine forall_congr' fun i => Subgroup.mem_normalizer_iff.mp
    (show update d q z i ∈ Subgroup.normalizer (update H q J i : Set (Dq i)) from ?_) (x i)
  rcases eq_or_ne i q with rfl | hne
  · rw [update_self, update_self]
    exact Subgroup.center_le_normalizer _ hz
  · rw [update_of_ne hne _ H, Subgroup.normalizer_eq_top]
    trivial

end OAI.NumberTheory.Transcendence.Modularity.JL
