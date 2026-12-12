module

public import OAI.NumberTheory.Transcendence.Deep.ATower
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Order.KonigLemma
import Mathlib.RingTheory.AdicCompletion.Functoriality

/-!
# Adic limits with finite levels

For towers of finite groups killed by powers of p satisfying a coefficient-sequence
exactness property we show the expected compatibility of inverse limits with extension
of scalars. We establish a module completeness lemma, and also compatibility for
the tower from an integral cohomology theory via long exact sequences.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep

open IsLocalRing
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime]
local notation "𝔪" => maximalIdeal ℤ_[p]

variable {M N : Type*} [AddCommGroup M] [Module ℤ_[p] M]
  [AddCommGroup N] [Module ℤ_[p] N]

lemma adic_rel (n : ℕ) (x y : M) :
    x ≡ y [SMOD 𝔪 ^ n • (⊤ : Submodule ℤ_[p] M)] ↔ ∃ z, p ^ n • z = x - y := by
  rw [SModEq.sub_mem, mem_adic]

/-- A module containing a complete submodule with adically bounded quotient is complete. -/
lemma adic_of_bounded_coker [IsAdicComplete 𝔪 N] (f : N →ₗ[ℤ_[p]] M)
    (inj : Function.Injective f) (k : ℕ) (hf : ∀ x, ∃ y, f y = p ^ k • x) :
    IsAdicComplete 𝔪 M := by
  have lift (n : ℕ) (x : M) : ∃ y, f (p ^ n • y) = p ^ (n+k) • x := by
    obtain ⟨y, hy⟩ := hf x
    exact ⟨y, by rw [map_nsmul, hy, pow_add, mul_smul]⟩
  refine { haus' := ?_, prec' := ?_ }
  · simp only [adic_rel, sub_zero]
    intro x hx
    obtain ⟨z, hz⟩ := hx k
    obtain ⟨y, hy⟩ := hf z
    have ey : y = 0 := by
      apply IsHausdorff.haus' (I := 𝔪)
      simp only [adic_rel, sub_zero]
      intro n
      obtain ⟨v, hv⟩ := hx (n + k)
      obtain ⟨w, hw⟩ := lift n v
      exact ⟨w, inj (by rw [hw, hv, hy, hz])⟩
    rw [← hz, ← hy, ey, map_zero]
  · intro x hx
    have (n : ℕ) : ∃ y, f y = x (n+k) - x k := by
      obtain ⟨z, hz⟩ := (adic_rel _ _ _).mp (hx (Nat.le_add_left ..)).symm
      exact hz ▸ hf z
    choose y hy using this
    obtain ⟨z, hz⟩ := IsPrecomplete.prec' (I := 𝔪) y (by
      intro m n h
      rw [adic_rel]
      obtain ⟨v, hv⟩ := (adic_rel _ _ _).mp (hx (Nat.add_le_add_right h k))
      obtain ⟨w, hw⟩ := lift m v
      exact ⟨w, inj (by rw [hw, hv, map_sub, hy, hy, sub_sub_sub_cancel_right])⟩)
    refine ⟨f z + x k, fun n => (hx (Nat.le_add_right _ k)).trans ?_⟩
    rw [adic_rel]
    obtain ⟨w, hw⟩ := (adic_rel _ _ _).mp (hz n)
    exact ⟨f w, by rw [← map_nsmul, hw, map_sub, hy, sub_add_eq_sub_sub_swap]⟩

lemma adic_pi (ι : Type*) [IsAdicComplete 𝔪 M] :
    IsAdicComplete 𝔪 (ι → M) := by
  have coord (n : ℕ) (x y : ι → M) :
      x ≡ y [SMOD 𝔪 ^ n • (⊤ : Submodule ℤ_[p] (ι → M))] ↔
      ∀ i, x i ≡ y i [SMOD 𝔪 ^ n • (⊤ : Submodule ℤ_[p] M)] := by
    simp only [adic_rel, funext_iff, Pi.smul_apply, Pi.sub_apply]
    symm
    exact Classical.skolem
  refine { haus' := ?_, prec' := ?_ }
  · intro x hx
    exact funext fun i => IsHausdorff.haus' _ (fun n => (coord _ _ _).mp (hx n) i)
  · intro x hx
    simp only [coord] at *
    choose y hy using fun i => IsPrecomplete.prec' (I := 𝔪) (fun n => x n i)
      (fun h => hx h i)
    exact ⟨y, fun n i => hy i n⟩

lemma uniform_pow_torsion (R G : Type*) [Semiring R] [AddCommMonoid G]
    [Module R G] [IsNoetherian R G] (q : ℕ) :
    ∃ k : ℕ, ∀ n : ℕ, ∀ x : G, q ^ n • x = 0 → q ^ k • x = 0 := by
  obtain ⟨k, hk⟩ := (LinearMap.eventually_iSup_ker_pow_eq (q : Module.End R G)).exists
  refine ⟨k, fun n x hx => ?_⟩
  have hle : (↑q ^ n : Module.End R G).ker ≤ (↑q ^ k : Module.End R G).ker :=
    hk ▸ le_iSup (fun m : ℕ => (↑q ^ m : Module.End R G).ker) n
  rw [← Nat.cast_pow, ← Nat.cast_pow] at hle
  rw [← Module.End.natCast_apply (R := R)]
  exact hle (by rw [LinearMap.mem_ker, Module.End.natCast_apply]; exact hx)

/-- A sufficiently deep power submodule is free, even if M has torsion. -/
lemma adic_free_open (p : ℕ) [Fact p.Prime] (M : Type*) [AddCommGroup M]
    [Module ℤ_[p] M] [Module.Finite ℤ_[p] M] :
    ∃ k : ℕ, ∃ S : Submodule ℤ_[p] M, Module.Free ℤ_[p] S ∧ ∀ x : M, p ^ k • x ∈ S := by
  obtain ⟨k, hk⟩ := uniform_pow_torsion ℤ_[p] M p
  let S : Submodule ℤ_[p] M := maximalIdeal ℤ_[p] ^ k • ⊤
  refine ⟨k, S, ?_, fun x => (mem_adic k _).mpr ⟨x, rfl⟩⟩
  have : Module.IsTorsionFree ℤ_[p] S := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro r x hx
    by_cases hr : r = 0
    · exact .inl hr
    have hx' : r • (x : M) = 0 := congrArg Subtype.val hx
    obtain ⟨y, hy⟩ := (mem_adic k _).mp x.property
    obtain ⟨u, hu⟩ : ∃ u : ℤ_[p]ˣ, r = (u : ℤ_[p]) * (p : ℤ_[p]) ^ r.valuation :=
      ⟨_, PadicInt.unitCoeff_spec hr⟩
    rw [hu, mul_smul, ← Units.smul_def, smul_eq_zero_iff_eq, ← hy,
        ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ← mul_smul, ← pow_add] at hx'
    right
    exact Subtype.ext (hy ▸ hk _ _ hx')
  infer_instance

lemma adic_of_equiv [IsAdicComplete 𝔪 N] (e : N ≃ₗ[ℤ_[p]] M) : IsAdicComplete 𝔪 M :=
  adic_of_bounded_coker e.toLinearMap e.injective 0 (fun _ => e.surjective _)

variable (p M N)

/-- Tensoring a finite module with a flat complete one leaves the result complete. -/
lemma adic_tensor_finite [IsAdicComplete 𝔪 N] [Module.Flat ℤ_[p] N] [Module.Finite ℤ_[p] M] :
    IsAdicComplete 𝔪 (N ⊗[ℤ_[p]] M) := by
  classical
  obtain ⟨k, S, hS, hs⟩ := adic_free_open p M
  have : IsAdicComplete 𝔪 (N ⊗[ℤ_[p]] S) := by
    have := adic_pi (p := p) (M := N) (Module.Free.ChooseBasisIndex ℤ_[p] S)
    exact adic_of_equiv ((TensorProduct.congr (.refl _ N)
      (Module.Free.chooseBasis ℤ_[p] S).equivFun).trans
      (TensorProduct.piScalarRight _ _ _ _)).symm
  refine adic_of_bounded_coker (LinearMap.lTensor N S.subtype)
    (Module.Flat.lTensor_preserves_injective_linearMap _ S.subtype_injective) k (fun x => ?_)
  induction x with
  | tmul x y =>
    exact ⟨x ⊗ₜ[ℤ_[p]] ⟨_, hs y⟩, by rw [LinearMap.lTensor_tmul]; apply TensorProduct.tmul_smul⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, smul_add, ha, hb]⟩

lemma adic_finite [Module.Finite ℤ_[p] M] : IsAdicComplete 𝔪 M :=
  letI := adic_tensor_finite p M ℤ_[p]
  adic_of_equiv (TensorProduct.lid ℤ_[p] M)

end OAI.NumberTheory.Transcendence.Deep

namespace OAI.NumberTheory.Transcendence.Deep.ATower

open IsLocalRing
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime]
local notation "𝔪" => maximalIdeal ℤ_[p]

variable {A B C : ATower p}

section Finite
variable [∀ n, Finite (A n)]

lemma exists_lim (P : ∀ n, A n → Prop) (hap : ∀ n, ∃ x, P n x)
    (h : ∀ {m n} (g : m ≤ n) (x : A n), P n x → P m (A.map g x)) :
    ∃ x : A.Lim, ∀ n, P n (x n) := by
  let D (n) := {x // P n x}
  have : ∀ n, Nonempty (D n) := fun n => (hap n).elim fun x hx => ⟨⟨x, hx⟩⟩
  obtain ⟨f, hf⟩ := exists_seq_forall_proj_of_forall_finite (α := D)
    (fun g x => ⟨_, h g x x.property⟩)
    (fun _ _ => Subtype.ext (A.map_self _))
    (fun _ _ _ _ _ _ => Subtype.ext (A.map_map ..))
    (fun _ _ => Set.toFinite _)
  exact ⟨⟨_, fun g => congrArg Subtype.val (hf g)⟩, fun n => (f n).property⟩

lemma Hom.mem_range_lim (f : A.Hom B) (x : B.Lim) :
    x ∈ Set.range f.lim ↔ ∀ n, x n ∈ Set.range (f.f n) := by
  constructor
  · rintro ⟨y, rfl⟩ n
    exact ⟨_, rfl⟩
  · intro h
    obtain ⟨y, hy⟩ := exists_lim (fun n y => f.f n y = x n) h (by
      intro _ _ g z hz
      rw [← f.comm, hz, x.compat])
    exact ⟨y, Lim.ext hy⟩

lemma Hom.lim_surjective (f : A.Hom B) (hf : ∀ n, Function.Surjective (f.f n)) :
    Function.Surjective f.lim := fun _ => (f.mem_range_lim _).mpr (fun n => hf n _)

lemma lim_exact (f : A.Hom B) (g : B.Hom C) (h : ∀ n, Function.Exact (f.f n) (g.f n)) :
    Function.Exact f.lim g.lim := by
  intro x
  rw [f.mem_range_lim]
  unfold Function.Exact at h
  simp_rw [← h]
  exact ⟨fun hx n => congrArg (fun z : C.Lim => z n) hx, fun hx => Lim.ext hx⟩

lemma mem_range_proj {n : ℕ} (x : A n) :
    x ∈ Set.range (A.proj n) ↔ ∀ m (h : n ≤ m), x ∈ Set.range (A.map h) := by
  constructor
  · rintro ⟨y, rfl⟩ m h
    exact ⟨_, y.compat h⟩
  · intro h
    obtain ⟨y, hy⟩ := exists_lim (fun m y => ∀ g : n ≤ m, A.map g y = x)
      (fun m => by
        by_cases g : n ≤ m
        · obtain ⟨y, hy⟩ := h m g
          exact ⟨y, fun _ => hy⟩
        · exact ⟨0, fun h => (g h).elim⟩)
      (by intro m k hmk z hz g; rw [map_map, hz])
    exact ⟨y, (A.map_self _).symm.trans (hy n le_rfl)⟩

lemma range_stabilizes (n : ℕ) :
    ∃ m, ∃ h : n ≤ m, ∀ x, A.map h x ∈ Set.range (A.proj n) := by
  let S (m : Set.Ici n) := Set.range (A.map m.property)
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := wellFounded_lt.has_min _ (Set.range_nonempty S)
  have mono : Antitone S := by
    intro i j hij _ hx
    obtain ⟨x, rfl⟩ := hx
    exact ⟨A.map hij x, A.map_map ..⟩
  refine ⟨_, m.property, fun x => (mem_range_proj _).mpr ?_⟩
  intro k g
  have le : S m ≤ S ⟨k, g⟩ := by
    rcases le_total (⟨k, g⟩ : Set.Ici n) m with h | h
    · exact mono h
    · by_contra hn
      exact hm _ ⟨_, rfl⟩ (lt_of_le_not_ge (mono h) hn)
  exact le ⟨x, rfl⟩

end Finite

/-- Limit has the expected kernel for reduction to level n. -/
def Strict (A : ATower p) : Prop :=
  ∀ n (x : A.Lim), x n = 0 → ∃ y, p ^ n • y = x

/-- Criterion via the coefficient sequence
`H_m → H_(m+n) → H_n`, exact in the middle, first map reducing to
multiplication by `p^n` in `H_m`. -/
lemma strict_of_exact [∀ n, Finite (A n)]
    (h : ∀ m n, ∃ f : A m → A (m+n),
      Function.Exact f (A.map (Nat.le_add_left n m)) ∧
      ∀ x, A.map (Nat.le_add_right m n) (f x) = p ^ n • x) : A.Strict := by
  intro n x hx
  obtain ⟨y, hy⟩ := exists_lim (fun m y => p ^ n • y = x m)
    (fun m => by
      obtain ⟨f, he, hr⟩ := h m n
      obtain ⟨z, hz⟩ := (he (x (m+n))).mp ((x.compat _).trans hx)
      exact ⟨z, by rw [← hr, hz, x.compat]⟩)
    (by intro _ _ _ _ hz; rw [← map_nsmul, hz, x.compat])
  exact ⟨y, Lim.ext hy⟩

lemma Strict.finite (h : A.Strict) [Finite (A 1)] : Module.Finite ℤ_[p] A.Lim := by
  choose s hs using (fun x : Set.range (A.proj 1) => x.property)
  let S := Submodule.span ℤ_[p] (Set.range s)
  have : Module.Finite ℤ_[p] S := .of_fg (Submodule.fg_span (Set.finite_range s))
  have := adic_finite p S
  apply Module.Finite.of_surjective S.subtype
  apply surjective_of_mkQ_comp_surjective (I := 𝔪)
  intro x
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
  let a : Set.range (A.proj 1) := ⟨_, y, rfl⟩
  refine ⟨⟨s a, Submodule.subset_span ⟨_, rfl⟩⟩, (Submodule.Quotient.eq _).mpr ?_⟩
  simpa only [pow_one] using! (mem_adic 1 _).mpr (h 1 (s a - y) (by
    rw [Lim.sub_apply, sub_eq_zero]; exact hs a))

section
variable {M N : Type*} [AddCommGroup M] [Module ℤ_[p] M]
  [AddCommGroup N] [Module ℤ_[p] N]

/-- A criterion for identifying the limit: kernel and image can be
checked separately at each level. -/
lemma match_lim [IsAdicComplete 𝔪 M] (f : M →ₗ[ℤ_[p]] A.Lim)
    (kernel : ∀ n x, f x n = 0 → ∃ y, p ^ n • y = x)
    (image : ∀ n (x : A.Lim), ∃ y, f y n = x n) :
    Function.Bijective f ∧ A.Strict := by
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    exact IsHausdorff.haus' (I := 𝔪) _ (fun n =>
      SModEq.zero.mpr ((mem_adic _ _).mpr (kernel n x (by rw [hx]; rfl))))
  have surj : Function.Surjective f := by
    intro x
    choose z hz using (fun n => image n x)
    obtain ⟨y, hy⟩ := IsPrecomplete.prec' (I := 𝔪) z (by
      intro m n h
      rw [adic_rel]
      apply kernel
      rw [map_sub, Lim.sub_apply, hz, ← (f _).compat h, hz, x.compat, sub_self])
    refine ⟨y, Lim.ext (fun n => ?_)⟩
    obtain ⟨w, hw⟩ := (adic_rel _ _ _).mp (hy n)
    rw [← hz, sub_eq_iff_eq_add.mp hw.symm,
      map_add, map_nsmul, Lim.add_apply, Lim.nsmul_apply, kill, zero_add]
  refine ⟨⟨inj, surj⟩, fun n x hx => ?_⟩
  obtain ⟨y, rfl⟩ := surj x
  obtain ⟨z, rfl⟩ := kernel _ _ hx
  exact ⟨f z, (map_nsmul f _ _).symm⟩

/-- Upper bound on the range-stabilization time passes under
tensoring. (m can be obtained by `range_stabilizes`.) -/
lemma range_tensor
    (f : M ⊗[ℤ_[p]] A.Lim →ₗ[ℤ_[p]] B.Lim)
    (g : ∀ n, M ⊗[ℤ_[p]] A n →ₗ[ℤ_[p]] B n)
    (square : ∀ n a x, f (a ⊗ₜ[ℤ_[p]] x) n = g n (a ⊗ₜ[ℤ_[p]] (x n)))
    (compat : ∀ {n m} (h : n ≤ m) a x,
      B.map h (g m (a ⊗ₜ[ℤ_[p]] x)) = g n (a ⊗ₜ[ℤ_[p]] A.map h x))
    (surj : ∀ n, Function.Surjective (g n)) {n m} (le : n ≤ m)
    (stable : ∀ x, A.map le x ∈ Set.range (A.proj n))
    (x : B m) : ∃ y, f y n = B.map le x := by
  obtain ⟨z, rfl⟩ := surj m x
  induction z with
  | tmul a x =>
    obtain ⟨w, hw⟩ := stable x
    rw [compat, ← hw]
    exact ⟨a ⊗ₜ[ℤ_[p]] w, square ..⟩
  | add x y hx hy =>
    obtain ⟨v, hv⟩ := hx
    obtain ⟨w, hw⟩ := hy
    exact ⟨v + w, by rw [map_add, Lim.add_apply, hv, hw, map_add, map_add]⟩

lemma Strict.bijective_tensor [IsAdicComplete 𝔪 M] [Module.Flat ℤ_[p] M]
    [∀ n, Finite (A n)] (h : A.Strict)
    (f : M ⊗[ℤ_[p]] A.Lim →ₗ[ℤ_[p]] B.Lim)
    (g : ∀ n, M ⊗[ℤ_[p]] A n →ₗ[ℤ_[p]] B n)
    (square : ∀ n a x, f (a ⊗ₜ[ℤ_[p]] x) n = g n (a ⊗ₜ[ℤ_[p]] (x n)))
    (compat : ∀ {n m} (h : n ≤ m) a x,
      B.map h (g m (a ⊗ₜ[ℤ_[p]] x)) = g n (a ⊗ₜ[ℤ_[p]] A.map h x))
    (bij : ∀ n, Function.Bijective (g n)) :
    Function.Bijective f ∧ B.Strict := by
  have := h.finite
  have := adic_tensor_finite p A.Lim M
  apply match_lim
  · intro n x hx
    have exact₀ : Function.Exact
        ((p ^ n : ℕ) • LinearMap.id : A.Lim →ₗ[ℤ_[p]] A.Lim) (A.proj n) := by
      intro w
      constructor
      · intro hw; exact h n w hw
      · rintro ⟨y, rfl⟩; exact A.kill _ (y n)
    have sq y : g n (LinearMap.lTensor M (A.proj n) y) = f y n := by
      induction y with
      | tmul a w => rw [LinearMap.lTensor_tmul, square]; rfl
      | add v w hv hw => rw [map_add, map_add, hv, hw, map_add, Lim.add_apply]
    obtain ⟨y, hy⟩ := (Module.Flat.lTensor_exact M exact₀ x).mp
      ((bij n).1 (by rw [sq, hx, map_zero]))
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p], LinearMap.lTensor_smul,
      Nat.cast_smul_eq_nsmul, LinearMap.lTensor_id] at hy
    exact ⟨y, hy⟩
  · intro n x
    obtain ⟨m, le, stable⟩ := range_stabilizes (A := A) n
    rw [← x.compat le]
    exact range_tensor f g square compat (fun n => (bij n).2) le stable (x m)

end

section Integral
variable {H W : Type*} [AddCommGroup H] [AddCommGroup W]

lemma approx_integral_tensor (x : ℤ_[p] ⊗[ℤ] H) (n : ℕ) :
    ∃ h y, x = ((1 : ℤ_[p]) ⊗ₜ[ℤ] h) + p ^ n • y := by
  induction x with
  | tmul a h =>
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n a)
    let k := a.appr n
    have ha : a = k • (1 : ℤ_[p]) + p ^ n • b := by
      rw [nsmul_eq_mul, nsmul_eq_mul, mul_one, Nat.cast_pow,
        add_comm, ← hb, show k = _ from rfl, sub_add_cancel]
    refine ⟨k • h, b ⊗ₜ[ℤ] h, ?_⟩
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
      ← TensorProduct.add_tmul, ← ha]
  | add x y hx hy =>
    obtain ⟨a, v, rfl⟩ := hx
    obtain ⟨b, w, rfl⟩ := hy
    exact ⟨a + b, v + w, by rw [TensorProduct.tmul_add, smul_add, add_add_add_comm]⟩

/-- Compatibility with integral cohomology via a long exact coefficient sequence.
`f` can be formed by `LinearMap.liftBaseChange _ (liftAdd ...).toIntLinearMap`.
Only the properties at `1 ⊗ h` are used. -/
lemma bijective_integral [Module.Finite ℤ H] [Module.Finite ℤ W]
    (f : ℤ_[p] ⊗[ℤ] H →ₗ[ℤ_[p]] A.Lim)
    (g : ∀ n, H → A n)
    (hfg : ∀ n x, f (1 ⊗ₜ[ℤ] x) n = g n x)
    (δ : ∀ n, A n →+ W)
    (exact_l : ∀ n, Function.Exact (fun x => p ^ n • x) (g n))
    (exact_r : ∀ n, Function.Exact (g n) (δ n))
    (compat : ∀ n k x, δ n (A.map (Nat.le_add_right n k) x) = p ^ k • δ (n + k) x) :
    Function.Bijective f ∧ A.Strict := by
  have := adic_finite p (ℤ_[p] ⊗[ℤ] H)
  apply match_lim
  · intro n x hx
    obtain ⟨h, y, rfl⟩ := approx_integral_tensor x n
    rw [map_add, map_nsmul, Lim.add_apply, Lim.nsmul_apply, kill, add_zero, hfg] at hx
    obtain ⟨w, rfl⟩ := (exact_l n h).mp hx
    exact ⟨1 ⊗ₜ[ℤ] w + y, by rw [TensorProduct.tmul_smul, smul_add]⟩
  · intro n x
    obtain ⟨k, hk⟩ := uniform_pow_torsion ℤ W p
    have hx : δ n (x n) = 0 := by
      rw [← x.compat (Nat.le_add_right n k), compat]
      exact hk (n + k) _ (by rw [← map_nsmul, kill, map_zero])
    obtain ⟨w, hw⟩ := (exact_r n (x n)).mp hx
    exact ⟨1 ⊗ₜ[ℤ] w, by rw [hfg, hw]⟩

end Integral

end OAI.NumberTheory.Transcendence.Deep.ATower
