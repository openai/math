module

public import OAI.NumberTheory.Transcendence.Exponential.Transport.Center
import OAI.NumberTheory.Transcendence.Torsion.Lattice
import OAI.NumberTheory.Transcendence.MatrixApprox.DFT
import OAI.NumberTheory.Transcendence.Shared.Grid.Carry

/-!
# Grid supply

Proof of the center grid supply for EP transport (variants of R §§4–6).
In order:

* Residue subgroup bounds. Failure of transversality gives a whole residue line in
  the intersection of the two submodules (cf. EP primitive intersection).
* A choice of lifts modulo a large level using a basis adapted to a rational subspace,
  so when two vectors agree modulo that subspace their lifts differ by a vector in
  the subspace. The choice uses the full lattice.
* Carry and scalar estimates: uniformly small fractions of exceptions to exact
  motion of lift; node equality tests actual membership in a subspace when using
  an adapted lift; interpolation estimates from fixed-row separation.
* Compressed interpolation: diagonalize translations with copies, up to low rank.
* The two grids on the same central register. Reference keeps all the labels;
  terminal compresses with a guaranteed multiplicity from the residue line.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transport.Center
open Matrix Groups

variable {ℓ : Nat.Primes} {ι : Type} [DecidableEq ι] [Fintype ι]

section Line

theorem ellSpan_eq (C : Summand ι) :
    ellSpan ℓ (C.over ℚ) = C.over ℚ_[ℓ.1] :=
  (C.over_eq_span_map (Rat.castHom ℚ_[ℓ.1])).symm

/-- Intersection before applying passage. -/
def meet (C W : Summand ι) {R : Type} [CommRing R] (T : GL ι R) :
    Submodule R (ι → R) :=
  C.over R ⊓ (W.over R).comap T.val.mulVecLin

variable (C W : Summand ι)

section
variable {R R' : Type} [CommRing R] [CommRing R']

theorem mem_meet (T : GL ι R) (x : ι → R) :
    x ∈ meet C W T ↔ x ∈ C.over R ∧ T.val *ᵥ x ∈ W.over R := Iff.rfl

theorem mem_meet_map (T : GL ι R) (f : R →+* R') (x : ι → R) :
    f ∘ x ∈ meet C W (GeneralLinearGroup.map f T) ↔
      f ∘ x ∈ C.over R' ∧ f ∘ (T.val *ᵥ x) ∈ W.over R' := by
  rw [mem_meet, show f ∘ (T.val *ᵥ x) = _ from funext (f.map_mulVec T.val x)]
  rfl

variable {C W}

theorem map_mem_meet {T : GL ι R} {x : ι → R}
    (f : R →+* R') (h : x ∈ meet C W T) :
    f ∘ x ∈ meet C W (GeneralLinearGroup.map f T) := by
  rw [mem_meet_map]
  exact ⟨C.map_mem_over f h.1, W.map_mem_over f h.2⟩

theorem map_mem_meet_iff (T : GL ι R) (f : R →+* R') (hf : Function.Injective f)
    (x : ι → R) :
    f ∘ x ∈ meet C W (GeneralLinearGroup.map f T) ↔ x ∈ meet C W T := by
  rw [mem_meet_map, C.map_mem_over_iff f hf, W.map_mem_over_iff f hf, mem_meet]

end

variable {C W} {T : GL ι ℤ_[ℓ.1]}

theorem meet_ne (h : ¬ Transverse ℓ (C.over ℚ) (W.over ℚ) T) :
    ∃ x ∈ meet C W (GeneralLinearGroup.map (algebraMap _ ℚ_[ℓ.1]) T), x ≠ 0 := by
  unfold Transverse at h
  rw [ellSpan_eq, ellSpan_eq] at h
  obtain ⟨_, ⟨⟨x, hx, rfl⟩, hy⟩, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  refine ⟨x, (mem_meet ..).mpr ⟨hx, ?_⟩, ?_⟩
  · rw [← glLinear_apply]; exact hy
  · rintro rfl
    exact hne (map_zero _)

theorem meet_integral (h : ¬ Transverse ℓ (C.over ℚ) (W.over ℚ) T) :
    ∃ x ∈ meet C W T, ∃ i, x i = 1 := by
  obtain ⟨v, hv, hne⟩ := meet_ne h
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.mp hne
  have : Nonempty ι := ⟨j⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖v i‖
  have hi' : 0 < ‖v i‖ := (norm_pos_iff.mpr hj).trans_le (hi j)
  have hw k : ‖(v i)⁻¹ * v k‖ ≤ 1 := by
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ hi', mul_one]
    exact hi k
  let x : ι → ℤ_[ℓ.1] := fun k => ⟨_, hw k⟩
  refine ⟨x, ?_, i, PadicInt.ext (inv_mul_cancel₀ (norm_pos_iff.mp hi'))⟩
  rw [← map_mem_meet_iff T _ (IsFractionRing.injective _ ℚ_[ℓ.1])]
  exact (meet ..).smul_mem (v i)⁻¹ hv

theorem meet_primitive (h : ¬ Transverse ℓ (C.over ℚ) (W.over ℚ) T) (k : ℕ) :
    ∃ x ∈ meet C W (GeneralLinearGroup.map (PadicInt.toZModPow k) T), ∃ i, x i = 1 := by
  obtain ⟨x, hx, i, hi⟩ := meet_integral h
  exact ⟨_, map_mem_meet _ hx, i, by rw [Function.comp_apply, hi, map_one]⟩

end Line

section Pad

variable {n N : ℕ}

/-- Small part discarded from the pad. -/
def hole (n N : ℕ) (C : Summand ι) : AddSubgroup (ι → ZMod N) :=
  (C.over (ZMod N)).toAddSubgroup ⊓ (nsmulAddMonoidHom n).ker

theorem mem_hole (C : Summand ι) (v : ι → ZMod N) :
    v ∈ hole n N C ↔ v ∈ C.over (ZMod N) ∧ n • v = 0 := Iff.rfl

theorem card_hole (n N : ℕ) [NeZero n] [NeZero N] (C : Summand ι) :
    Nat.card (hole n N C) ≤ n ^ Fintype.card ι := by
  have h (x : hole n N C) : n • (QZ.ofZMod N ∘ x.val) = 0 := by
    ext i
    rw [Pi.smul_apply, Function.comp_apply, ← map_nsmul, ← Pi.smul_apply,
      ((mem_hole C _).mp x.property).2]
    exact map_zero _
  choose f hf using fun x => QZ.exists_ofZMod_vec (h x)
  have hf' : Function.Injective f := by
    intro x y hxy
    have he := hf x
    rw [hxy, hf y] at he
    exact Subtype.ext (funext fun i => QZ.injective_ofZMod N (congrFun he.symm i))
  simpa only [Nat.card_fun, Nat.card_zmod, @Nat.card_eq_fintype_card ι] using
    Nat.card_le_card_of_injective f hf'

/-- Discarded subgroup whose motion becomes invisible at the terminal grid. -/
def blind (n : ℕ) (C W : Summand ι) (T : GL ι (ZMod N)) : AddSubgroup (ι → ZMod N) :=
  hole n N C ⊓ ((W.over (ZMod N)).comap T.val.mulVecLin).toAddSubgroup

theorem mem_blind (C W : Summand ι) (T : GL ι (ZMod N)) (x : ι → ZMod N) :
    x ∈ blind n C W T ↔ x ∈ hole n N C ∧ T.val *ᵥ x ∈ W.over (ZMod N) := Iff.rfl

theorem card_blind_aux [NeZero n] [NeZero N] {C W : Summand ι}
    (h : n ∣ N) {T : GL ι (ZMod N)}
    (ht : ∃ x ∈ meet C W T, ∃ i, x i = 1) :
    n ≤ Nat.card (blind n C W T) := by
  obtain ⟨x, hx, i, hi⟩ := ht
  have hm (a : ZMod n) : QZ.toLevel n N h a • x ∈ blind n C W T := by
    have hy := (meet ..).smul_mem (QZ.toLevel n N h a) hx
    refine ⟨⟨hy.1, ?_⟩, hy.2⟩
    change n • (QZ.toLevel n N h a • x) = 0
    rw [← smul_assoc, ← map_nsmul, nsmul_eq_mul, ZMod.natCast_self,
      zero_mul, map_zero, zero_smul]
  let f (a : ZMod n) : blind n C W T := ⟨_, hm a⟩
  have hf : Function.Injective f := by
    intro a b he
    have he' : QZ.toLevel n N h a = QZ.toLevel n N h b := by
      simpa [f, hi] using congrArg (fun y => y.val i) he
    apply QZ.injective_ofZMod n
    rw [← QZ.ofZMod_toLevel n h, he', QZ.ofZMod_toLevel]
  simpa using Nat.card_le_card_of_injective f hf

theorem card_blind [NeZero n] {k : ℕ} {C W : Summand ι}
    (hd : n ∣ ℓ.val ^ k) {T : GL ι ℤ_[ℓ.1]}
    (ht : ¬ Transverse ℓ (C.over ℚ) (W.over ℚ) T) :
    n ≤ Nat.card (blind n C W (GeneralLinearGroup.map (PadicInt.toZModPow k) T)) :=
  card_blind_aux hd (meet_primitive ht k)

end Pad

section Lift

variable {N : ℕ}

/-- Choose integer representatives via an adapted basis. -/
def liftZ (C : Summand ι) (x : ι → ZMod N) : ι → ℤ :=
  mv C.B.val (fun i ↦ (mv C.B⁻¹.val x i).val)

omit [DecidableEq ι] in
theorem ivec_mv (R : Type*) [Ring R] (A : Matrix ι ι ℤ) (v : ι → ℤ) :
    ivec R (mv A v) = mv A (ivec R v) :=
  mv_intCast_map (Int.castAddHom R) A v

variable (C : Summand ι) [NeZero N]

theorem ivec_liftZ (x : ι → ZMod N) :
    ivec (ZMod N) (liftZ C x) = x := by
  have : ivec (ZMod N) (fun i ↦ ((mv C.B⁻¹.val x i).val : ℤ)) = mv C.B⁻¹.val x := by
    ext; simp [ivec]
  rw [liftZ, ivec_mv, this, ← mul_mv, Units.mul_inv, one_mv]

theorem liftZ_sub_iff (x y : ι → ZMod N) :
    liftZ C x - liftZ C y ∈ C.over ℤ ↔ x - y ∈ C.over (ZMod N) := by
  rw [C.mem_over, C.mem_over, C.mem_iff_B, C.mem_iff_B, mv_sub, mv_sub]
  simp only [liftZ, ← mul_mv, Units.inv_mul, one_mv, Pi.sub_apply, sub_eq_zero,
    Int.ofNat_inj]
  exact forall₂_congr (fun _ _ => (ZMod.val_injective N).eq_iff)

omit [NeZero N] in
theorem liftZ_step (x : ι → ZMod N) (v : ι → ℤ)
    (hok : ∀ i, ((mv C.B⁻¹.val (x + ivec _ v) i).val : ℤ) =
      (mv C.B⁻¹.val x i).val + mv C.B⁻¹.val v i) :
    liftZ C (x + ivec _ v) = liftZ C x + v := by
  have he : (fun i ↦ ((mv C.B⁻¹.val (x + ivec _ v) i).val : ℤ)) =
      (fun i ↦ ((mv C.B⁻¹.val x i).val : ℤ)) + mv C.B⁻¹.val v := funext hok
  rw [liftZ, liftZ, he, mv_add, ← mul_mv, Units.mul_inv, one_mv]

end Lift

/-! ## Estimates on lifts -/

theorem hom_bound {M : Type} [SeminormedAddCommGroup M] (f : (ι → ℤ) →+ M) :
    ∃ c : ℕ, ∀ (v : ι → ℤ) (H : ℕ), (∀ i, (v i).natAbs ≤ H) → ‖f v‖ ≤ c * (H : ℝ) := by
  obtain ⟨c, hc⟩ := exists_nat_gt (∑ i, ‖f (Pi.single i 1)‖)
  refine ⟨c, fun v H hv => ?_⟩
  have he : ∑ i, v i • Pi.single i (1 : ℤ) = v := by
    ext; simp [Finset.sum_apply, Pi.single_apply]
  rw [← he, map_sum]
  apply (norm_sum_le ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hc.le (Nat.cast_nonneg H))
  rw [mul_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_zsmul]
  refine (norm_zsmul_le ..).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  simpa [Int.norm_eq_abs] using (Nat.cast_le (α := ℝ)).mpr (hv i)

theorem mv_bound (A : Matrix ι ι ℤ) :
    ∃ c : ℕ, ∀ (v : ι → ℤ) (H : ℕ), (∀ i, (v i).natAbs ≤ H) →
      ∀ i, (mv A v i).natAbs ≤ c * H := by
  obtain ⟨c, hc⟩ := hom_bound (mvAdd (M := ℤ) A)
  refine ⟨c, fun v H hv i => ?_⟩
  rw [← Nat.cast_le (α := ℝ), Nat.cast_mul]
  simpa [Int.norm_eq_abs] using (norm_le_pi_norm (mv A v) i).trans (hc v H hv)

theorem liftZ_bound (C : Summand ι) :
    ∃ c : ℕ, ∀ (N : ℕ) [NeZero N] (x : ι → ZMod N) i,
      (liftZ C x i).natAbs ≤ c * N := by
  obtain ⟨c, hc⟩ := mv_bound C.B.val
  exact ⟨c, fun N _ x => hc _ N (by
    intro i
    simpa only [Int.natAbs_natCast] using (mv C.B⁻¹.val x i).val_lt.le)⟩

/-- Uniformly small carry fractions for all displacements of interest. -/
def FewCarries (C : Summand ι) (S : Scale ℓ) (ε : ℝ) : Prop :=
  ∀ v : ι → ℤ, (∀ i, (v i).natAbs ≤ S.s ^ (S.L - 1)) →
    (Fintype.card {x : ι → ZMod S.N //
      ¬ liftZ C (x + ivec _ v) = liftZ C x + v} : ℝ) ≤
      ε * Fintype.card (ι → ZMod S.N)

theorem fewCarries_of_ge (C : Summand ι) (ε : ℝ) (hε : 0 < ε) :
    ∃ s₀ : ℕ, ∀ S : Scale ℓ, 0 < S.L → s₀ ≤ S.s → FewCarries C S ε := by
  obtain ⟨c, hc⟩ := mv_bound C.B⁻¹.val
  let r : ℝ := ε / (Fintype.card ι + 1)
  have hr : 0 < r := by unfold r; positivity
  have hr' : Fintype.card ι * r ≤ ε := by
    unfold r
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨s₀, hs₀⟩ := exists_nat_gt (3 * c / r)
  refine ⟨s₀, fun S hL hs v hv => ?_⟩
  have hcs : (3 : ℝ) * c ≤ r * S.s := by
    rw [mul_comm r]
    exact (div_le_iff₀ hr).mp (hs₀.le.trans (Nat.cast_le.mpr hs))
  apply le_trans _ (mul_le_mul_of_nonneg_right hr' (Nat.cast_nonneg _))
  refine Carry.many_full (Equiv.addRight (ivec _ v)) (mv C.B⁻¹.val)
    (fun _ => mv C.B⁻¹.val v) ?_ (fun _ => rfl) ?_ (fun x => liftZ_step C x v)
  · intro x i
    rw [Equiv.coe_addRight, mv_add, ← ivec_mv]
    rfl
  · intro x i
    calc
      _ ≤ 3 * (c * (S.s : ℝ) ^ (S.L - 1)) := by
        gcongr
        simpa using (Nat.cast_le (α := ℝ)).mpr (hc v _ hv i)
      _ ≤ r * S.s * (S.s : ℝ) ^ (S.L - 1) := by rw [← mul_assoc]; gcongr
      _ = _ := by rw [S.N_eq, Nat.cast_pow, mul_assoc, ← pow_succ', Nat.sub_add_cancel hL]

section Scalar

open Filter

/-- Restrict a row to integer vectors. -/
def zread (f : (ι → ℚ) →ₗ[ℚ] ℂ) : (ι → ℤ) →+ ℂ where
  toFun x := f (ivec ℚ x)
  map_zero' := by rw [show ivec ℚ 0 = (0 : ι → ℚ) by ext; simp [ivec], map_zero]
  map_add' x y := by
    rw [← map_add]
    congr 1
    ext
    simp [ivec]

variable {K : IntermediateField ℚ ℂ}

theorem zread_row (V : Drive.Vertex K ι) (α : ι → ℂ) (v : ι → ℤ) :
    zread (row V α) v = α ⬝ᵥ (V.P.val *ᵥ ivec ℂ v) := by
  change α ⬝ᵥ (V.P.val *ᵥ fun i => ((v i : ℚ) : ℂ)) = _
  simp only [Rat.cast_intCast]
  rfl

/-- Node scalar. -/
def node (C : Summand ι) (f : (ι → ℚ) →ₗ[ℚ] ℂ) {N : ℕ} (x : ι → ZMod N) : ℂ :=
  zread f (liftZ C x)

variable {C : Summand ι} {f : (ι → ℚ) →ₗ[ℚ] ℂ}

section
variable {N : ℕ} [NeZero N]

theorem node_inj (hinj : Set.InjOn f (C.over ℚ)) {x y : ι → ZMod N}
    (hxy : x - y ∈ C.over (ZMod N)) (he : node C f x = node C f y) : x = y := by
  let v := liftZ C x - liftZ C y
  have hv : v ∈ C.over ℤ := (liftZ_sub_iff ..).mpr hxy
  have he' : zread f v = 0 := by rw [show v = _ from rfl, map_sub]; exact sub_eq_zero.mpr he
  have he'' : ivec ℚ v = 0 := hinj
    (C.map_mem_over (Int.castRingHom ℚ) hv)
    (C.over ℚ).zero_mem (he'.trans (map_zero f).symm)
  have hz : v = 0 := funext fun i =>
    Int.cast_injective (α := ℚ) (by simpa [ivec] using congrFun he'' i)
  rw [← ivec_liftZ C x, sub_eq_zero.mp hz, ivec_liftZ]

theorem node_eq_iff (hker : LinearMap.ker f = C.over ℚ) (x y : ι → ZMod N) :
    node C f x = node C f y ↔ x - y ∈ C.over (ZMod N) := by
  rw [node, node, ← sub_eq_zero, ← map_sub, ← liftZ_sub_iff,
    ← C.map_mem_over_iff (Int.castRingHom ℚ) Int.cast_injective, ← hker]
  rfl

end

structure Calm (C : Summand ι) (f : (ι → ℚ) →ₗ[ℚ] ℂ) (S : Scale ℓ) : Prop where
  norm (x : ι → ZMod S.N) : ‖node C f x‖ ≤ Real.exp ((S.s : ℝ) / 4)
  sep (x y : ι → ZMod S.N) (h : node C f x ≠ node C f y) :
    Real.exp (-((S.s : ℝ) / 4)) ≤ ‖node C f x - node C f y‖

private theorem exp_quarter (d : ℕ) :
    ∀ᶠ s : ℕ in atTop, (s : ℝ) ^ d ≤ Real.exp ((s : ℝ) / 4) := by
  have h := isLittleO_pow_exp_pos_mul_atTop d (show (0 : ℝ) < 1 / 4 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h.eventuallyLE] with s hs
  rw [show (s : ℝ) / 4 = 1 / 4 * s by ring]
  simpa using hs

theorem calm_of_ge (C : Summand ι) (hsep : Sep f) (L : ℕ) :
    ∃ s₀ : ℕ, ∀ S : Scale ℓ, S.L = L → s₀ ≤ S.s → Calm C f S := by
  obtain ⟨c, hc⟩ := liftZ_bound C
  obtain ⟨b, hb⟩ := hom_bound (zread f)
  obtain ⟨e, he⟩ := hsep
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.mp he
  obtain ⟨s₂, hs₂⟩ := eventually_atTop.mp
    ((exp_quarter (L+2)).and (exp_quarter ((L+1)*e)))
  refine ⟨s₁ + s₂ + c + c + b, fun S hL hs => ?_⟩
  let H := S.s ^ (L+1)
  have hH : S.s ≤ H := Nat.le_self_pow (by omega) _
  have hcH : c * S.N + c * S.N ≤ H := by
    unfold H
    rw [S.N_eq, hL, pow_succ', ← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  constructor
  · intro x
    refine (hb _ H (fun i => (hc _ x i).trans (by omega))).trans ?_
    refine le_trans ?_ (hs₂ S.s (by omega)).1
    unfold H
    rw [Nat.cast_pow, pow_succ' _ (L+1)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)
  · intro x y hne
    rw [node, node, ← map_sub, Real.exp_neg]
    have hne' : zread f (liftZ C x - liftZ C y) ≠ 0 := by
      rw [map_sub]
      exact sub_ne_zero.mpr hne
    have hpos : 0 < (H : ℝ) ^ e := by
      have : 0 < H := S.s_pos.trans_le hH
      positivity
    apply le_trans _ (hs₁ H (by omega) _ (fun i =>
      (Int.natAbs_sub_le ..).trans ((Nat.add_le_add (hc _ x i) (hc _ y i)).trans hcH)) hne')
    rw [← one_div, ← one_div]
    apply one_div_le_one_div_of_le hpos
    simpa [H, pow_mul] using (hs₂ S.s (by omega)).2

end Scalar

/-! ## Diagonalization with copies

A tagged interpolation disk can have duplicate scalar nodes within a tag. Suppose
precisely the translations by a subgroup preserve tag+scalar: the joint fibers are
the cosets of `I`. Collapse each fiber to one representative node and take as many
copies as the fiber size; perturb the scalar by a constant per copy to distinguish
them. We can now interpolate as usual. Translations of the original grid act here
only by translating the quotient, so in Fourier coordinates we get diagonal
matrices with multiplicity the number of copies.
-/

open Fintype MatrixApprox Grid Filter
open scoped Kronecker

section Copies

/-- Offsets to disambiguate copies. -/
theorem offset_exists {A B : Type} [Finite A] [Finite B] (f : A → ℂ) :
    ∃ t : B → ℂ, ∀ x y i j, f x + t i = f y + t j → i = j := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin B
  let v : B ↪ ℂ := (e.toEmbedding.trans (Fin.valEmbedding)).trans (Infinite.natEmbedding ℂ)
  obtain ⟨z, hz⟩ := (Set.finite_range (fun p : A × A × B × B =>
    (f p.2.1 - f p.1) / (v p.2.2.1 - v p.2.2.2))).exists_notMem
  refine ⟨fun i => z * v i, fun x y i j h => ?_⟩
  by_contra hij
  apply hz
  refine ⟨(x,y,i,j), (div_eq_iff (sub_ne_zero.mpr (v.injective.ne hij))).mpr ?_⟩
  rw [mul_sub]
  exact sub_eq_sub_iff_add_eq_add.mpr (by rw [h.symm]; exact add_comm _ _)

theorem card_precomp {A B : Type} [Fintype A] [Fintype B]
    (e : A ≃ B) {p : A → Prop} {q : B → Prop}
    [DecidablePred p] [DecidablePred q] (h : ∀ a, p a ↔ q (e a)) :
    card {a // p a} = card {b // q b} :=
  card_congr (e.subtypeEquiv h)

theorem copies {G Pad : Type} [AddCommGroup G] [Fintype G]
    [AddCommGroup Pad] [Fintype Pad] [DecidableEq Pad]
    (tag : G →+ Pad) (m : ℕ) (hcard : ∀ p, card {x // tag x = p} = m)
    (z : G → ℂ) (I : AddSubgroup G)
    (hI : ∀ x y, tag x = tag y ∧ z x = z y ↔ x - y ∈ I) :
    ∃ (J P : Type) (_ : Fintype J) (_ : Fintype P) (_ : DecidableEq J) (_ : DecidableEq P)
      (g : Coord (Fin m × Pad) (J × P) ℂ),
      card P = Nat.card I ∧
      ∀ (ε : ℝ) (d : G) (a : ℂ) (good : G → Prop) [DecidablePred good],
        (∀ x, good x → z (x+d) = z x + a) →
        card {x // ¬ good x} ≤ ε * (card G : ℝ) →
        ∃ w : J → ℂ, RankErr ε
          (g.symm.change g.symm (Grid.shift m a ⊗ₖ basisMap ℂ (· + tag d)))
          (diagonal (w ∘ Prod.fst)) := by
  classical
  let e : (G ⧸ I) × I ≃ G := AddSubgroup.addGroupEquivQuotientProdAddSubgroup.symm
  let q := QuotientAddGroup.mk' I
  have he x : q (e x) = x.1 := congrArg Prod.fst (e.symm_apply_apply x)
  have hz x y : tag x = tag y ∧ z x = z y ↔ q x = q y :=
    (hI x y).trans QuotientAddGroup.eq_iff_sub_mem.symm
  obtain ⟨t, ht⟩ := offset_exists (B := I) z
  let D : Disk m Pad ((G ⧸ I) × I) :=
    { tag := fun x => tag (e x)
      val := fun x => z (e x) + t x.2
      card := fun i => (card_precomp e (fun _ => Iff.rfl)).trans (hcard i)
      separates := by
        intro x y ht' hz'
        have h₂ := ht _ _ _ _ hz'
        rw [h₂] at hz'
        have h₁ := (hz ..).mp ⟨ht', add_right_cancel hz'⟩
        rw [he, he] at h₁
        exact Prod.ext h₁ h₂ }
  let F := (dft (G ⧸ I)).kronecker (.refl ℂ I)
  refine ⟨_, _, _, _, inferInstance, inferInstance, (F.comp D.coord.symm).symm,
    Nat.card_eq_fintype_card.symm, ?_⟩
  intro ε d a good _ hg hε
  let move (x : (G ⧸ I) × I) := (x.1 + q d, x.2)
  have hm x : tag (e (move x)) = tag (e x + d) ∧ z (e (move x)) = z (e x + d) := by
    rw [hz, he, map_add, he]
  refine ⟨fun ξ => ξ (q d), ?_⟩
  have hdiag : F.change F (basisMap ℂ move) = diagonal ((fun ξ => ξ (q d)) ∘ Prod.fst) :=
    dft_change_idle (q d)
  rw [← hdiag, Coord.symm_symm, Coord.comp_change]
  apply RankErr.change
  refine D.rankErr _ _ _ (fun x => good (e x)) ?_ ?_ ?_
  · intro x _
    exact (hm x).1.trans (map_add ..)
  · intro x hx
    change z (e (move x)) + t x.2 = z (e x) + t x.2 + a
    rw [(hm x).2, hg _ hx, add_right_comm]
  · rw [card_precomp (q := fun x => ¬ good x) e (fun _ => Iff.rfl), card_congr e]
    exact hε

end Copies

/-! ## Setting up the pad and the two grids -/

variable {S : Scale ℓ} {T : ℕ} {C W : Summand ι}
variable {K : IntermediateField ℚ ℂ} {p : ℕ} [Fact p.Prime]
variable {c : Center S ι} {X : Pair K p ι} {α : ι → ℂ} {ε : ℝ}

structure Model (c : Center S ι) (T : ℕ) (C : Summand ι) : Prop where
  same (x y) : c.pad x = c.pad y ↔ x - y ∈ hole (S.s ^ T) S.N C
  fiber (i) : card {x // c.pad x = i} = c.m
  bound : c.m ≤ S.s ^ (T * card ι)

theorem model_exists (S : Scale ℓ) (T : ℕ) (C : Summand ι) :
    ∃ c : Center S ι, Model c T C := by
  classical
  let H := hole (S.s ^ T) S.N C
  have : NeZero (S.s ^ T) := ⟨(pow_pos S.s_pos T).ne'⟩
  let c : Center S ι :=
    { m := Nat.card H
      pos := Nat.card_pos
      Pad := (ι → ZMod S.N) ⧸ H
      pad := QuotientAddGroup.mk' H }
  refine ⟨c, ?_, ?_, ?_⟩
  · exact fun _ _ => QuotientAddGroup.eq_iff_sub_mem
  · intro i
    have hsurj : Function.Surjective c.pad := QuotientAddGroup.mk'_surjective H
    rw [← Nat.card_eq_fintype_card]
    calc
      _ = Nat.card c.pad.ker :=
        Nat.card_congr (AddMonoidHom.fiberEquivKerOfSurjective hsurj i)
      _ = Nat.card H := by rw [show c.pad.ker = H from QuotientAddGroup.ker_mk' H]
  · rw [pow_mul]
    exact card_hole ..

/-- Reference grid. Lifts are adapted to C, so differences over the same tag
lie in C exactly (no need to exclude primes). -/
theorem reference (hc : Model c T C) (ha : T * card ι < S.a) (hs : 2 ≤ S.s)
    (hinj : Set.InjOn (row X.left α) (C.over ℚ))
    (hcalm : Calm C (row X.left α) S)
    (hcarry : FewCarries C S ε) :
    c.Reference X α ε := by
  let D : Disk c.m c.Pad (ι → ZMod S.N) :=
    { tag := c.pad
      val := node C (row X.left α)
      card := hc.fiber
      separates := fun h => node_inj hinj (((hc.same ..).mp h).1) }
  have ht i : Tame ((S.s : ℝ)/4) (D.node i) :=
    { nonneg := by positivity
      norm_le := fun x => hcalm.norm x.val
      sep := fun x y h => hcalm.sep x.val y.val ((D.injective i).ne h) }
  refine ⟨D.coord, (D.small ht).mono ?_, fun v hv => ?_⟩
  · have hs' : (2 : ℝ) ≤ S.s := by exact_mod_cast hs
    calc
      _ ≤ (c.m : ℝ) * S.s := by
        exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ ≤ _ := by
        exact_mod_cast (Nat.mul_le_mul_right S.s hc.bound).trans
          (by rw [← pow_succ]; exact Nat.pow_le_pow_right S.s_pos ha)
  · rw [← zread_row]
    refine D.rankErr (zread (row X.left α) v)
      (· + c.pad (ivec _ v)) (· + ivec _ v)
      (fun x => liftZ C (x + ivec _ v) = liftZ C x + v)
      (fun x _ => map_add c.pad x (ivec _ v)) (fun x hx => ?_) (hcarry v hv)
    change zread (row X.left α) (liftZ C (x + ivec _ v)) = _
    rw [hx, map_add]
    rfl

/-- Terminal grid. Lifts adapted to W, copies coming from the overlap. -/
theorem terminal (hc : Model c T C) (hT : T ≤ S.L)
    (hcarry : FewCarries W S ε)
    (δ σ : GK K) (β : ι → ℂ)
    (hfail : ¬ Transverse ℓ (C.over ℚ) (W.over ℚ) (X.pass ℓ δ σ))
    (hker : LinearMap.ker (row X.right β) = W.over ℚ) :
    c.Terminal X δ σ β T ε := by
  let g := X.passMod ℓ S.level δ σ
  let I := blind (S.s ^ T) C W g
  have : NeZero (S.s ^ T) := ⟨(pow_pos S.s_pos T).ne'⟩
  have hlarge : S.s ^ T ≤ Nat.card I :=
    card_blind (by change _ ∣ S.N; rw [S.N_eq]; exact pow_dvd_pow _ hT) hfail
  let z := node W (row X.right β) ∘ (g.val.mulVec)
  have hI x y : c.pad x = c.pad y ∧ z x = z y ↔ x - y ∈ I := by
    unfold z I
    rw [hc.same, Function.comp_apply, Function.comp_apply, node_eq_iff hker,
      ← mulVec_sub, mem_blind]
  obtain ⟨J,P,_,_,_,_,D,hP,hD⟩ := copies _ _ hc.fiber z I hI
  refine ⟨J, P, _, _, inferInstance, inferInstance, D, hlarge.trans hP.ge,
    fun v hv => ?_⟩
  rw [← zread_row]
  let d := g⁻¹.val *ᵥ ivec _ v
  have gd : g.val *ᵥ d = ivec _ v := by
    rw [show d = _ from rfl, mulVec_mulVec, Units.mul_inv, one_mulVec]
  refine hD ε d (zread (row X.right β) v)
    (fun x => liftZ W ((g.val *ᵥ x) + ivec _ v) = liftZ W (g.val *ᵥ x) + v)
    ?_ ?_
  · intro x hx
    unfold z node
    rw [Function.comp_apply, Function.comp_apply, mulVec_add, gd, hx, map_add]
  · rw [card_precomp (glLinear g).toEquiv
      (q := fun y => ¬ liftZ W (y + ivec _ v) = liftZ W y + v)
      (by intro x; rw [← glLinear_apply]; rfl)]
    exact hcarry v hv

end OAI.NumberTheory.Transcendence.Exponential.Transport.Center

namespace OAI.NumberTheory.Transcendence.Exponential.Transport
open Center Filter

public theorem CenterSupply.assemblyStep : CenterSupply := by
  intro K p _ ι _ _ X α C₀ W₀ hinj hsep ℓ T a B L hT hL ha ε hε
  obtain ⟨C, rfl⟩ := Summand.exists_over C₀
  obtain ⟨W, rfl⟩ := Summand.exists_over W₀
  obtain ⟨s₀, hs₀⟩ := calm_of_ge (ℓ := ℓ) C hsep L
  obtain ⟨s₁, hs₁⟩ := fewCarries_of_ge (ℓ := ℓ) C ε hε
  obtain ⟨s₂, hs₂⟩ := fewCarries_of_ge (ℓ := ℓ) W ε hε
  have hg := tendsto_pow_atTop_atTop_of_one_lt ℓ.2.one_lt
  filter_upwards [hg.eventually (eventually_ge_atTop (s₀ + s₁ + s₂ + 2))] with k hk
  let S : Scale ℓ := ⟨a, B, L, k⟩
  change HasCenter S X _ _ _ _ _
  change _ ≤ S.s at hk
  obtain ⟨c, hc⟩ := model_exists S T C
  exact ⟨c, hc.bound, reference hc ha (by omega) hinj (hs₀ S rfl (by omega))
    (hs₁ S hL (by omega)), terminal hc hT (hs₂ S hL (by omega))⟩

end OAI.NumberTheory.Transcendence.Exponential.Transport
