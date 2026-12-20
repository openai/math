module
public import OAI.NumberTheory.RankCircuits.XL.Reef.Surge
public import OAI.NumberTheory.RankCircuits.XL.Reef.Probe
public import OAI.NumberTheory.RankCircuits.XL.Auto.Batch
public import OAI.NumberTheory.RankCircuits.XL.North.Current

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open Gal North
open scoped Matrix

namespace Tack

variable {p q : Nat.Primes} {W : GRep p}

open Auto Filter

abbrev fr (q : Nat.Primes) : GQ := loc q (frob q)

lemma det_fr (W : GRep p) (h : q ≠ p) : (W.rho (fr q)).det = q.val :=
  (W.det _).trans (cycl_frob h.symm)

lemma distinct {A : Classic.Atlas} (h : A.Everywhere W) :
    ∀ᶠ q in cofinite, (W.rho (fr q)).trace ^ 2 ≠ 4 * (W.rho (fr q)).det := by
  filter_upwards [large_val 4,eventually_cofinite_ne p,h.traces] with q hq hne he
  rw [det_fr W hne, show (W.rho (fr q)).trace = _ from he]
  intro hc
  have hq' : Prime (q.val : ℤ) := Nat.prime_iff_prime_int.mp q.prop
  have hi : A.trace q ^ 2 = 4 * (q.val : ℤ) := by exact_mod_cast hc
  obtain ⟨c,hc⟩ := hq'.dvd_of_dvd_pow (show (q.val : ℤ) ∣ A.trace q ^ 2 by rw [hi]; exact dvd_mul_left ..)
  have hz : (q.val : ℤ) ∣ 4 :=
    ⟨c*c,mul_right_cancel₀ hq'.ne_zero (by rw [← hi,hc]; ring)⟩
  have := Int.le_of_dvd (by decide) hz
  omega

variable {M : Type} [AddCommGroup M] [Module ℤ_[p] M] [DistribMulAction GA M]
variable [DistribMulAction GQ M]

/-- A p-divisible family of Kummer classes, Galois equivariant,
with bounded principal level. -/
structure Braid (W : GRep p) (M : Type) [AddCommGroup M] [Module ℤ_[p] M]
    [DistribMulAction GA M] [DistribMulAction GQ M] where
  send : ℕ → Lane p →ₗ[ℤ_[p]] M
  kill (k v) : (p.val^k : ℕ) • send k v = 0
  compat (k v) : send k v = p.val • send (k+1) v
  action (g : GQ) (k v) : g • send k v = send k (W.rho g *ᵥ v)
  level : ∃ N, N ≠ 0 ∧ ∀ k v, Fixed (Level.full N) (send k v)
  nonvanish : ∃ k v, send k v ≠ 0

/-- Weak ES relation at q with central operator z on sphericals. -/
def Puff (p : Nat.Primes) (M : Type) [AddCommGroup M] [Module ℤ_[p] M]
    [DistribMulAction GA M] [DistribMulAction GQ M] (q : Nat.Primes) (z : GA) : Prop :=
  ∃ a : ℤ_[p], a ≠ 0 ∧ ∀ x : M, Sph q x →
    a • (Hec q x - (fr q • x + q.val • z • (fr q)⁻¹ • x)) = 0

namespace Braid
variable (b : Braid W M) {z : GA}

lemma spherical : ∀ᶠ q in cofinite, ∀ k v, Sph q (b.send k v) := by
  obtain ⟨N,_,h⟩ := b.level
  exact (Level.good_full N).eventually_top.mono (fun _ he k v => (h k v).sph he)

lemma exact_order {n : ℕ} (hn : 0 < n) :
    ∃ k v, (p.val^n : ℕ) • b.send k v = 0 ∧ (p.val^(n-1) : ℕ) • b.send k v ≠ 0 := by
  classical
  obtain ⟨j,w,hjw⟩ := b.nonvanish
  have h : ∃ k, b.send k w ≠ 0 := ⟨j,hjw⟩
  let i := Nat.find h
  have hi : b.send i w ≠ 0 := Nat.find_spec h
  have h0 : i ≠ 0 := fun e => hi (by simpa [e] using b.kill i w)
  have hc k := b.compat k w
  have hk : p.val • b.send i w = 0 := by
    have hprev := Nat.find_min h (show i-1 < i by omega)
    push Not at hprev
    rwa [b.compat (i-1),show i-1+1=i by omega] at hprev
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact ⟨i+r,w,by rw [pow_succ', mul_smul, ← far hc, hk],
    by rwa [Nat.succ_sub_one,← far hc i r]⟩

lemma es (h : Puff p M q z) (hs : ∀ k v, Sph q (b.send k v)) (k v) :
    Hec q (b.send k v) = fr q • b.send k v + q.val • z • (fr q)⁻¹ • b.send k v := by
  obtain ⟨a,ha,he⟩ := h
  let f j := Hec q (b.send j v) - (fr q • b.send j v + q.val • z • (fr q)⁻¹ • b.send j v)
  refine sub_eq_zero.mp (stretch (p := p) (f := f) (fun j => ?_) ha (fun j => he _ (hs j v)) k)
  unfold f
  rw [b.compat j, Hec_smul, smul_comm (fr q), smul_comm (fr q)⁻¹, smul_comm z p.val,
    smul_comm q.val p.val, ← smul_add, ← smul_sub]

/--
Rewriting ES via Cayley-Hamilton on the elliptic input.
-/
lemma turn (hne : q ≠ p) (h : Puff p M q z)
    (hs : ∀ k v, Sph q (b.send k v)) (k v) :
    b.send k (W.rho (fr q) *ᵥ v) - z • b.send k (W.rho (fr q) *ᵥ v) =
      Hec q (b.send k v) - z • W.trFr q • b.send k v := by
  have hc := cayley (W.rho (fr q)) (W.rho (fr q)⁻¹ *ᵥ v)
  have inv : W.rho (fr q) *ᵥ (W.rho (fr q)⁻¹ *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, ← map_mul,mul_inv_cancel,map_one, Matrix.one_mulVec]
  rw [inv,det_fr W hne,Nat.cast_smul_eq_nsmul,sub_add_eq_add_sub,sub_eq_zero] at hc
  have hc' : W.trFr q • b.send k v =
      b.send k (W.rho (fr q) *ᵥ v) + q.val • (fr q)⁻¹ • b.send k v := by
    rw [b.action,← map_nsmul,← map_add,hc,map_smul]
    rfl
  rw [b.es h hs, hc', smul_add, smul_comm z q.val, add_sub_add_right_eq_sub,b.action]

variable [SMulCommClass GA ℤ_[p] M] [SMulCommClass GQ GA M] [SMulCommClass GQ ℤ_[p] M]

lemma sparks (hi : W.Irred) {A : Classic.Atlas} (ha : A.Everywhere W)
    {z : Nat.Primes → GA} (hz : ∀ᶠ q in cofinite, Puff p M q (z q)) :
    ∀ᶠ q in cofinite, ∀ k v,
      z q • b.send k v = b.send k v ∧ Hec q (b.send k v) = W.trFr q • b.send k v := by
  have : SMulCommClass GA GQ M := ⟨fun _ _ _ => (smul_comm ..).symm⟩
  filter_upwards [hz,b.spherical,eventually_cofinite_ne p,distinct ha] with q he hs hne hn
  let zm := DistribSMul.toLinearMap ℤ_[p] M (z q)
  let δ k := b.send k - zm.comp (b.send k)
  have ctr (k v) : z q • b.send k v = b.send k v := by
    symm
    refine sub_eq_zero.mp (comm_test hi (W.rho (fr q)) hn δ ?_ ?_ k v)
    · intro k w
      change b.send k w - zm (b.send k w) = _
      rw [b.compat k, map_nsmul, ← smul_sub]
      rfl
    · intro g k w
      change b.send k _ - z q • b.send k _ = b.send k _ - z q • b.send k _
      rw [← b.action,smul_comm (z q) g, ← smul_sub, b.turn hne he hs, b.turn hne he hs,
        smul_sub,smul_comm g (z q), smul_comm g (W.trFr q), ← b.action, Hec_smul]
  intro k v
  have e := b.turn hne he hs k v
  rw [ctr,sub_self,smul_comm (z q) (W.trFr q), ctr] at e
  exact ⟨ctr k v,sub_eq_zero.mp e.symm⟩
