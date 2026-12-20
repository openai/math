module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Injective

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open Module Filter Auto
open scoped Topology

variable {p : Primes} {M N : Type} [AddCommGroup M] [Module ℤ_[p] M]
  [AddCommGroup N] [Module ℤ_[p] N]

def Floats (p : Primes) {X : Type} [AddCommGroup X] (x : X) : Prop :=
  ∃ n : ℕ, (p.val^n : ℕ) • x = 0

lemma smul_of_residue {x : M} {n : ℕ} (hx : (p.val^n : ℕ) • x = 0)
    {a b : ℤ_[p]} (e : residue p n a = residue p n b) :
    a • x = b • x := by
  obtain ⟨c, hc⟩ := (residue_eq_iff _ _ _ _).mp e
  rw [← sub_eq_zero, ← sub_smul, hc, mul_comm, mul_smul, ← Nat.cast_pow,
    Nat.cast_smul_eq_nsmul, hx, smul_zero]

lemma Floats.smooth {x : M} (hx : Floats p x) (a : ℤ_[p]) :
    ∀ᶠ b : ℤ_[p] in 𝓝 a, b • x = a • x := by
  obtain ⟨n, hn⟩ := hx
  filter_upwards [((continuous_residue p n).tendsto a).eventually
    (show ∀ᶠ x in 𝓝 (residue p n a), x = residue p n a by simp [nhds_discrete])]
    with b hb
  exact smul_of_residue hn hb

lemma Floats.map_smul {x : M} (hx : Floats p x) (f : M →+ N) (a : ℤ_[p]) :
    f (a • x) = a • f x := by
  obtain ⟨n, hn⟩ := hx
  have hn' : (p.val^n : ℕ) • f x = 0 := by rw [← map_nsmul, hn, map_zero]
  have e : residue p n a = residue p n (residue p n a).val := by simp
  rw [smul_of_residue hn e, smul_of_residue hn' e]
  simp_rw [Nat.cast_smul_eq_nsmul, map_nsmul]

lemma divs_end (f : End ℤ_[p] (Divs p)) :
    ∃ a : ℤ_[p], ∀ x, f x = a • x := by
  let S (n) := {a : ℤ_[p] | f (Divs.coin p n) = a • Divs.coin p n}
  have hdown n : S (n+1) ⊆ S n := by
    intro a ha
    change f _ = _ at ha
    change f _ = _
    rw [← Divs.coin_succ, map_nsmul, ha, smul_comm]
  have hne n : (S n).Nonempty := by
    obtain ⟨z, hz⟩ := Divs.exists_coins p n (f (Divs.coin p n)) (by
      rw [← map_nsmul, ← Divs.coins_one, Divs.torsion_coins, map_zero])
    exact ⟨z.val, hz.symm⟩

  have hcl n : IsClosed (S n) := by
    constructor
    apply isOpen_iff_mem_nhds.mpr
    intro a ha
    change f _ ≠ _ at ha
    filter_upwards [Floats.smooth (p := p) (Divs.torsion p (Divs.coin p n)) a] with b hb
    exact fun he => ha (he.trans hb)
  obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S hdown hne
    (hcl 0).isCompact hcl
  refine ⟨a, fun x => ?_⟩
  obtain ⟨n, hn⟩ := Divs.torsion p x
  obtain ⟨z, rfl⟩ := Divs.exists_coins p n x hn
  have ha' : f (Divs.coin p n) = a • Divs.coin p n := Set.mem_iInter.mp ha n
  rw [Divs.coins_eq, map_nsmul, ha', smul_comm]

structure Light (p : Primes) (X : Type) [AddCommGroup X] : Prop where
  torsion : ∀ x : X, Floats p x
  fin : {x : X | p.val • x = 0}.Finite

lemma Light.separates (h : Light p M) :
    ∃ (ι : Type) (_ : Fintype ι) (b : ι → M →ₗ[ℤ_[p]] Divs p),
      ∀ x, (∀ i, b i x = 0) → x = 0 := by
  let S := {x : M | p.val • x = 0} \ {0}
  have hf : S.Finite := h.fin.sdiff
  have he (x : S) : ∃ f : M →ₗ[ℤ_[p]] Divs p, f x ≠ 0 := by
    by_contra! hv
    exact x.property.2 (Divs.cogenerates p _ hv)
  choose b hb using he
  refine ⟨S, hf.fintype, b, fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := h.torsion x
  induction n generalizing x with
  | zero => simpa using hn
  | succ n ih =>
    rw [pow_succ, mul_smul] at hn
    have hx' : p.val • x = 0 := ih _ (by intro; rw [map_nsmul, hx, smul_zero]) hn
    by_contra hz
    exact hb ⟨x, hx', hz⟩ (hx _)

lemma Light.dual_finite (h : Light p M) :
    Module.Finite ℤ_[p] (M →ₗ[ℤ_[p]] Divs p) := by
  classical
  obtain ⟨ι, _, b, hb⟩ := h.separates
  refine Module.Finite.of_surjective (Fintype.linearCombination ℤ_[p] b) ?_
  intro f
  let e := LinearMap.pi b
  obtain ⟨l, hl⟩ := Divs.extend p e f (by
    intro x hx
    have := hb x (fun i => congrFun hx i)
    rw [this, map_zero])
  have he i : ∃ a : ℤ_[p], ∀ x, l (Pi.single i x) = a • x :=
    divs_end (l.comp (LinearMap.single ℤ_[p] (fun _ => Divs p) i))
  choose a ha using he
  refine ⟨a, ?_⟩
  rw [Fintype.linearCombination_apply]
  ext x
  rw [LinearMap.sum_apply, ← hl, ← Finset.univ_sum_single (e x), map_sum]
  exact Finset.sum_congr rfl fun i _ => (ha i _).symm

lemma Light.hom_finite (hm : Light p M) (hn : Light p N) :
    Module.Finite ℤ_[p] (M →ₗ[ℤ_[p]] N) := by
  have := hm.dual_finite
  obtain ⟨ι, _, b, hb⟩ := hn.separates
  let F : (M →ₗ[ℤ_[p]] N) →ₗ[ℤ_[p]] ι → M →ₗ[ℤ_[p]] Divs p :=
    LinearMap.pi fun i => LinearMap.llcomp ℤ_[p] M N (Divs p) (b i)
  refine Module.Finite.of_injective F ((injective_iff_map_eq_zero F).mpr ?_)
  intro f hf
  ext x
  exact hb (f x) fun i => DFunLike.congr_fun (congrFun hf i) x

lemma Light.finite_torsion (hm : Light p M) (n : ℕ) :
    {x : M | (p.val ^ n : ℕ) • x = 0}.Finite := by
  obtain ⟨ι, _, b, hb⟩ := hm.separates
  let f := LinearMap.pi b
  have hinj : Function.Injective f :=
    (injective_iff_map_eq_zero f).mpr fun x hx => hb _ (congrFun hx)
  refine ((Set.Finite.pi (fun _ : ι => Divs.finite_torsion p n)).preimage hinj.injOn).subset ?_
  intro x hx i _
  change (p.val ^ n : ℕ) • b i x = 0
  change (p.val ^ n : ℕ) • x = 0 at hx
  rw [← map_nsmul, hx, map_zero]

lemma Light.of_injective (hn : Light p N) (f : M →ₗ[ℤ_[p]] N)
    (hf : Function.Injective f) : Light p M where
  torsion x := by
    obtain ⟨n, hn⟩ := hn.torsion (f x)
    exact ⟨n, hf (by rw [map_nsmul, hn, map_zero])⟩
  fin := (hn.fin.preimage hf.injOn).subset (fun x hx => by
    change p.val • x = 0 at hx
    change p.val • f x = 0
    rw [← map_nsmul, hx, map_zero])

/-- p-divisible submodule. -/
def Spills (S : Submodule ℤ_[p] M) : Prop := ∀ x ∈ S, ∃ y ∈ S, p.val • y = x

namespace Spills

variable {S : Submodule ℤ_[p] M}

lemma by_power (h : Spills S) (n : ℕ) {x : M} (hx : x ∈ S) :
    ∃ y ∈ S, (p.val^n : ℕ) • y = x := by
  induction n generalizing x with
  | zero => exact ⟨x, hx, by simp⟩
  | succ n ih =>
    obtain ⟨z, hz, e⟩ := h x hx
    obtain ⟨y, hy, hyz⟩ := ih hz
    exact ⟨y, hy, by rw [pow_succ', mul_smul, hyz, e]⟩

lemma by_nonzero (h : Spills S) {a : ℤ_[p]} (ha : a ≠ 0) {x : M} (hx : x ∈ S) :
    ∃ y ∈ S, a • y = x := by
  let u := PadicInt.unitCoeff ha
  obtain ⟨y, hy, e⟩ := h.by_power a.valuation (S.smul_mem (u⁻¹ : ℤ_[p]ˣ).val hx)
  refine ⟨y, hy, ?_⟩
  rw [PadicInt.unitCoeff_spec ha, mul_smul, ← Nat.cast_pow,
    Nat.cast_smul_eq_nsmul, e, ← mul_smul, u.mul_inv, one_smul]

lemma by_nat (h : Spills S) {n : ℕ} (hn : n ≠ 0) {x : M} (hx : x ∈ S) :
    ∃ y ∈ S, n • y = x := by
  simpa only [Nat.cast_smul_eq_nsmul] using h.by_nonzero
    (show (n : ℤ_[p]) ≠ 0 by exact_mod_cast hn) hx

lemma injective (h : Spills S) : Module.Injective ℤ_[p] S := by
  refine (baer_of_divisible ?_).injective
  intro a ha x
  obtain ⟨y, hy, e⟩ := h.by_nonzero ha x.property
  exact ⟨⟨y, hy⟩, Subtype.ext e⟩

end Spills
