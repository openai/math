module

public import OAI.NumberTheory.RankCircuits.EC.Job
public import OAI.NumberTheory.RankCircuits.EC.World
public import OAI.NumberTheory.RankCircuits.Place.API
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.NumberTheory.Multiplicity

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Job

variable {E : Env} (J : Job E)

def inocDepth := J.d ^ (256 + E.ℓ)

instance : NeZero J.inocDepth := by unfold inocDepth; infer_instance

lemma deep_order {p r : ℕ} (h : 1 < p) (hp : p ≤ J.d)
    (hc : p.Coprime E.ℓ) (pos : 0 < r) (hr : r ≤ J.d^256) :
    ¬ J.inocDepth ∣ p^r - 1 := by
  intro hd
  let m := E.ℓ.totient
  have hm : 0 < m := Nat.totient_pos.mpr E.ell.prop.pos
  have hx : 1 < p^m := one_lt_pow₀ h hm.ne'
  have ht : 1^r < (p^m)^r := Nat.pow_lt_pow_left hx pos.ne'
  have e := ((Nat.modEq_iff_dvd' (one_lt_pow₀ h pos.ne').le).mpr hd).pow m
  rw [← pow_mul, mul_comm r m, pow_mul, one_pow, ← one_pow r (M := ℕ)] at e
  have d := (Nat.modEq_iff_dvd' ht.le).mp e
  rw [inocDepth, Job.d, ← pow_mul,
    padicValNat_dvd_iff_le (Nat.sub_pos_of_lt ht).ne',
    padicValNat.pow_sub_pow E.ell_odd hx
      ((Nat.modEq_iff_dvd' hx.le).mp (Nat.ModEq.pow_totient hc).symm)
      ((E.ell.prop.coprime_iff_not_dvd).mp (hc.symm.pow_right m)) pos.ne'] at d
  have lt : p^m - 1 < J.d ^ E.ℓ := calc
    _ < p^m := Nat.sub_lt (zero_lt_one.trans hx) Nat.one_pos
    _ ≤ J.d^m := Nat.pow_le_pow_left hp _
    _ ≤ _ := Nat.pow_le_pow_right J.d_pos (Nat.totient_le _)
  apply not_lt_of_ge (Nat.pow_le_pow_right E.ell.prop.pos d)
  rw [pow_add, pow_mul, show E.ℓ ^ J.k = J.d from rfl,
    add_comm 256, pow_add]
  exact lt_of_le_of_lt
    (Nat.mul_le_mul (Nat.le_of_dvd (Nat.sub_pos_of_lt hx) pow_padicValNat_dvd)
      (Nat.le_of_dvd pos pow_padicValNat_dvd))
    (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right lt pos)
       (Nat.mul_le_mul_left _ hr))

def inoculant : J.K := J.read (Complex.exp (2 * Real.pi * Complex.I / J.inocDepth))

lemma inoculant_primitive : IsPrimitiveRoot J.inoculant J.inocDepth := by
  have h := Complex.isPrimitiveRoot_exp J.inocDepth (NeZero.ne _)
  exact IsPrimitiveRoot.of_map_of_injective
    (by rw [inoculant, J.incl_read (J.adequate.roots _ h.pow_eq_one)]; exact h)
    J.incl.injective

lemma inoculant_pow : J.inoculant ^ J.inocDepth = 1 := J.inoculant_primitive.pow_eq_one

private lemma separate_one {n : ℕ} (w : World) [Mist.Ultra w.v]
    (u : w.v (n:ℂ) = 1) {z : ℂ} (h : z^n = 1) (near : w.v (z-1) < 1) : z = 1 := by
  have near' {a b : ℂ} (ha : w.v a < 1) (hb : w.v b < 1) :
      w.v (a+b) < 1 :=
    lt_of_le_of_lt (Mist.Ultra.na ..) (max_lt ha hb)
  have uz : w.v z = 1 := w.v_of_pow
    (Nat.pos_of_ne_zero fun e => by simp [e] at u) h
  have p (i : ℕ) : w.v (z^i-1) < 1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, show z^i*z-1 = z*(z^i-1)+(z-1) by ring]
      exact near' (by rwa [map_mul, uz, one_mul]) near
  have it (m : ℕ) : w.v (∑ i ∈ Finset.range m, (z^i-1)) < 1 := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ]; exact near' ih (p m)
  specialize it n
  by_contra hz
  simp [Finset.sum_sub_distrib, geom_sum_eq hz, h, u] at it

variable {p : Nat.Primes}

lemma root_separate (v : FinEmb J.K p) {n : ℕ} (hn : ¬ p.val ∣ n)
    {x y : J.K} (hx : x^n = 1) (hy : y^n = 1) (near : ‖v x - v y‖ < 1) :
    x = y := by
  let w := World.fin (J.fin v)
  have pos : 0 < n := Nat.pos_of_ne_zero (fun e => hn (by rw [e]; exact dvd_zero _))
  have h : J.incl y ^ n = 1 := by rw [← map_pow,hy,map_one]
  have nz : J.incl y ≠ 0 := fun e => by rw [e,zero_pow pos.ne'] at h; simp at h
  apply J.incl.injective
  apply (div_eq_one_iff_eq nz).mp
  refine separate_one w ((World.v_nat_unit _ _).mpr hn) ?_ ?_
  · rw [div_pow,h,← map_pow,hx,map_one,div_one]
  · rw [div_sub_one nz, map_div₀, w.v_of_pow pos h, div_one,
      World.v_fin, map_sub, fin_incl, fin_incl]
    exact near

variable [PlaceAPI]

lemma frob_root (v : FinEmb J.K p) {n : ℕ} (hn : ¬ p.val ∣ n)
    {x : J.K} (hx : x^n = 1) :
    frobeniusAt v x = x ^ p.val := by
  have pos : 0 < n := Nat.pos_of_ne_zero (fun e => hn (by rw [e]; exact dvd_zero _))
  apply J.root_separate v hn
  · rw [← map_pow,hx,map_one]
  · rw [pow_right_comm,hx,one_pow]
  · have hi : ‖v x‖ = 1 := by
      apply (pow_left_inj₀ (norm_nonneg _) zero_le_one pos.ne').mp
      rw [← norm_pow, ← map_pow,hx,map_one,norm_one,one_pow]
    rw [map_pow]
    exact PlaceAPI.frobeniusAt_spec v x hi.le

/-- If every automorphism has small orbit on `x`, then inoculation
moves it to norm at least one through the test range. -/
lemma lower_inoculated (hp : p.val ≤ J.d) (hc : p.val.Coprime E.ℓ)
    (v : FinEmb J.K p) (x : J.K)
    (orbit : ∀ σ : J.Gal, ∃ r : ℕ, 0 < r ∧ r ≤ J.d^256 ∧ (σ^r) x = x) :
    1 ≤ ‖v (x + J.inoculant)‖ := by
  have hn : ¬ p.val ∣ J.inocDepth :=
    p.prop.coprime_iff_not_dvd.mp ((hc.pow_right J.k).pow_right _)
  let σ := frobeniusAt v
  obtain ⟨r,pos,hr,e⟩ := orbit σ
  have f (i : ℕ) : (σ^i) J.inoculant = J.inoculant ^ (p.val^i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, AlgEquiv.mul_apply, J.frob_root v hn J.inoculant_pow, map_pow,
        ih, ← pow_mul, pow_succ]
  by_contra! h
  have g (i : ℕ) : ‖v ((σ^i) (x+J.inoculant))‖ < 1 := by
    induction i with
    | zero => rw [pow_zero]; exact h
    | succ i ih => rwa [pow_succ', AlgEquiv.mul_apply, PlaceAPI.frobeniusAt_norm]
  have eq : (σ^r) J.inoculant = J.inoculant := by
    apply J.root_separate v hn (by rw [← map_pow,J.inoculant_pow,map_one]) J.inoculant_pow
    specialize g r
    rw [map_add (σ^r), e] at g
    rw [← map_sub, ← add_sub_add_left_eq_sub _ _ x, map_sub, sub_eq_add_neg]
    exact (PadicComplex.isNonarchimedean ..).trans_lt (max_lt g (by rwa [norm_neg]))
  apply J.deep_order p.prop.one_lt hp hc pos hr
  apply J.inoculant_primitive.dvd_of_pow_eq_one
  have nz := J.inoculant_primitive.ne_zero (NeZero.ne _)
  rw [pow_sub₀ _ nz (one_lt_pow₀ p.prop.one_lt pos.ne').le, pow_one, ← f, eq, mul_inv_cancel₀ nz]

lemma inoculated_ne (x : J.K)
    (orbit : ∀ σ : J.Gal, ∃ r : ℕ, 0 < r ∧ r ≤ J.d^256 ∧ (σ^r) x = x) :
    x + J.inoculant ≠ 0 := by
  intro e
  obtain ⟨v⟩ := (inferInstance : Nonempty (FinEmb J.K ⟨2,Nat.prime_two⟩))
  have h := J.lower_inoculated ((by decide : 2 ≤ 100).trans J.d_large)
    E.ell_odd.coprime_two_left v x orbit
  norm_num [e] at h

end OAI.NumberTheory.RankCircuits.EC.Job
