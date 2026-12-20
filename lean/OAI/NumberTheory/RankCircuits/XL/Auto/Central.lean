module

public import OAI.NumberTheory.RankCircuits.XL.Auto.FlagCenter
public import OAI.NumberTheory.RankCircuits.XL.Auto.PrimeHat
public import OAI.NumberTheory.RankCircuits.XL.Auto.Congruence
public import OAI.NumberTheory.RankCircuits.XL.Auto.Hecke
public import OAI.NumberTheory.RankCircuits.XL.Auto.Symbol

/-!
# Central character
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


lemma exists_res_of_primeHat (H : Subgroup UnitHat)
    (N : ℕ) [NeZero N] (m : ∀ q : Primes, (¬ q.val ∣ N) → primeHat q ∈ H)
    (u : (ZMod N)ˣ) : ∃ x ∈ H, UnitHat.res N x = u := by
  have claim (n : ℕ) (hn : n ≠ 0) (c : n.Coprime N) :
      ∃ x ∈ H, (UnitHat.res N x : ZMod N) = n := by
    induction n using Nat.recOnMul with
    | zero => contradiction
    | one => exact ⟨1,H.one_mem,by simp⟩
    | prime n p =>
      have t := p.coprime_iff_not_dvd.mp c
      exact ⟨_,m ⟨n,p⟩ t,primeHat_res t⟩
    | mul a b i j =>
      obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
      obtain ⟨ca,cb⟩ := Nat.coprime_mul_iff_left.mp c
      obtain ⟨x,hx,e⟩ := i ha ca
      obtain ⟨y,hy,f⟩ := j hb cb
      exact ⟨_,H.mul_mem hx hy,by rw [map_mul,Units.val_mul,e,f,Nat.cast_mul]⟩
  let n := (u : ZMod N).val + N
  have hn : n ≠ 0 := by have := NeZero.ne N; unfold n; omega
  have e : (n : ZMod N) = u := by simp [n]
  obtain ⟨x,hx,t⟩ := claim n hn ((ZMod.isUnit_iff_coprime ..).mp (by rw [e]; exact u.isUnit))
  exact ⟨x,hx,Units.ext (t.trans e)⟩

lemma dense_of_primeHat (H : Subgroup UnitHat)
    (m : ∀ᶠ q in cofinite, primeHat q ∈ H) : Dense (H : Set UnitHat) := by
  obtain ⟨B,m⟩ := large_iff.mp m
  intro u
  rw [mem_closure_iff_nhds]
  intro U h
  obtain ⟨N,i,h⟩ := UnitHat.exists_res_mem h
  let M := N * B.factorial
  have : NeZero M := ⟨mul_ne_zero i.out (Nat.factorial_ne_zero B)⟩
  have m' (q : Primes) (n : ¬ q.val ∣ M) : primeHat q ∈ H := by
    apply m q
    by_contra! e
    exact n ((Nat.dvd_factorial q.property.pos e).trans (dvd_mul_left ..))
  obtain ⟨x,hx,e⟩ := exists_res_of_primeHat H M m' (UnitHat.res M u)
  have d : N ∣ M := dvd_mul_right ..
  exact ⟨x,h x (by rw [← UnitHat.cast_res d,e,UnitHat.cast_res]),hx⟩

section

variable {X : Type*} [MulAction GA X] {x : X}

lemma centered_of_rat_integral
    (h : ∀ z, irat (QG.scalar z) • x = x)
    (h' : ∀ u, ig (KA.scalar u) • x = x) : Centered x := by
  intro g m
  obtain ⟨z,_,u,rfl⟩ := GA.factor_center m
  rw [mul_smul,h',h]

lemma primeHat_smul (h : ∀ z, irat (QG.scalar z) • x = x)
    (q : Primes) : ig (KA.scalar (primeHat q)) • x = (Zq q)⁻¹ • x := by
  rw [eq_inv_smul_iff,← mul_smul,Zq,← irat_primeScalar,h]

lemma Centered.Zq_smul (h : Centered x) (q : Primes) : Zq q • x = x :=
  h _ (Zq_mem_center q)

lemma centered_of_Zq [AdSmooth X]
    (h : ∀ z, irat (QG.scalar z) • x = x)
    (m : ∀ᶠ q in cofinite, Zq q • x = x) : Centered x := by
  apply centered_of_rat_integral h
  let H := (MulAction.stabilizer GA x).comap (ig.comp KA.scalar)
  have c : IsClosed (H : Set UnitHat) :=
    (Subgroup.isClosed_of_isOpen _ (AdSmooth.isOpen x)).preimage
      (continuous_ig.comp KA.continuous_scalar)
  have d : Dense (H : Set UnitHat) := by
    apply dense_of_primeHat
    filter_upwards [m] with q e
    change ig (KA.scalar (primeHat q)) • x = x
    rw [primeHat_smul h, inv_smul_eq_iff,e]
  intro u
  exact closure_minimal (Set.Subset.refl _) c (d u)

lemma Fixed.centered [AdSmooth X] {L : Level} (h : Fixed L x) (c : L.Central)
    (rat : ∀ z, irat (QG.scalar z) • x = x) : Centered x :=
  centered_of_rat_integral rat (fun u =>
    h.eq_ig (c.le_ka ((KA.mem_center_iff _).mpr ⟨u,rfl⟩)))

end

lemma Sect.scalar_apply {X : Type*} [MulAction QG X] (s : Sect X)
    (z : ℚˣ) (g : GA) :
    (irat (QG.scalar z) • s) g = QG.scalar z • s g := by
  rw [Sect.shift_apply, Subgroup.mem_center_iff.mp (irat_scalar_center z) g, Sect.equiv]

lemma Sect.scalar_fix {X : Type*} [MulAction QG X] (s : Sect X)
    (h : ∀ z (x : X), QG.scalar z • x = x) (z : ℚˣ) :
    irat (QG.scalar z) • s = s :=
  Sect.ext fun g => by rw [Sect.scalar_apply,h]

lemma Symb.scalar_fix {W : Type*} [AddCommGroup W] (s : Symb W)
    (z : ℚˣ) : irat (QG.scalar z) • s = s := by
  apply Sect.scalar_fix
  intro u v
  exact Paths.ext fun _ _ => by rw [Paths.shift_apply, ← map_inv]; simp only [QG.scalar_smul]

lemma Level.gamma1_plus (N : ℕ) : (gamma1 N).plus = gamma0 N :=
  funext fun _ => flagOne_sup_center ..

lemma fixed_gamma0_iff {X : Type*} [MulAction GA X] [AdSmooth X]
    {x : X} (rat : ∀ z, irat (QG.scalar z) • x = x) (N : ℕ) :
    Fixed (Level.gamma0 N) x ↔ Fixed (Level.gamma1 N) x ∧ Centered x :=
  ⟨fun h => ⟨h.mono (Level.gamma1_le_gamma0 N), h.centered (Level.central_gamma0 N) rat⟩,
   fun h => Level.gamma1_plus N ▸ h.1.plus h.2⟩

end OAI.NumberTheory.RankCircuits.XL.Auto
