module

public import OAI.NumberTheory.Transcendence.Modularity.Pat.BettiParabolic
public import OAI.NumberTheory.Transcendence.Modularity.Pat.BettiInterface
import OAI.NumberTheory.Transcendence.Modularity.Aut.GDecomp

/-!
# Upper representatives and Eisenstein lemmas

At q ≡ 1 (mod N), we use the global rational representatives
`n(j) a(q) n(-j)` for j from 0 to q−1, and `d(q)`.
Compared to the local representatives they differ on the right by
`Kp N`.

* Evaluating T on translates of a linear functional. Scalar on
  upper-eigenfunction data.
* As an application, scalar on the kernel of parabolic restriction.
* The matrix and level API is also used in the boundary obstruction
  calculation.
-/

public section
noncomputable section

open Nat (Primes)

namespace OAI.NumberTheory.Transcendence.Modularity.Pat

open GLQr GLAd

abbrev Choice (q : Primes) := Option (Fin q.val)

def localRep (q : Primes) : Choice q → GLAd
  | none => single q (GLq.d q (GLq.πq q))
  | some j => single q (GLq.n q j.val * GLq.a q (GLq.πq q))

def globalRep (q : Primes) : Choice q → GLQr
  | none => ⟨G2.d ℚ (GLq.prime q), by simp; exact q.prop.pos⟩
  | some j => ⟨G2.n ℚ j.val * G2.a ℚ (GLq.prime q) * (G2.n ℚ j.val)⁻¹,
      by simp; exact q.prop.pos⟩

@[expose] def topEntry (q : Primes) : Choice q → ℕ
  | none => 1
  | some _ => q.val

@[expose] def botEntry (q : Primes) : Choice q → ℕ
  | none => q.val
  | some _ => 1

variable {N : ℕ} {p q : Primes}

theorem diagonal (q : Primes) (j) :
    (globalRep q j).val 0 0 = topEntry q j ∧
    (globalRep q j).val 1 1 = botEntry q j ∧
    (globalRep q j).val 1 0 = 0 := by
  cases j with
  | none => simp [globalRep, topEntry, botEntry]
  | some _ =>
    simp only [globalRep, ← AddChar.map_neg_eq_inv]
    simp [topEntry, botEntry, Matrix.mul_apply, Fin.sum_univ_two]

theorem det_global (q j) : (globalRep q j).val.det.val = q.val := by
  cases j <;> simp [globalRep]

theorem global_upper (q j) : globalRep q j ∈ upper :=
  mem_upper.mpr (diagonal q j).2.2

theorem local_away (hne : p ≠ q) (j) : localRep q j p = 1 := by
  cases j <;> exact R.single_ne _ hne _

theorem ndvd (hq : q.val ≡ 1 [MOD N]) : ¬ q.val ∣ N :=
  q.prop.coprime_iff_not_dvd.mp (by rw [Nat.Coprime, hq.gcd_eq]; simp)

private theorem ad_none (q p) :
    ad (globalRep q none) p = GLq.d p (Ifd.rat (GLq.prime q) p) := by
  simp [ad_eq, globalRep]

private theorem ad_some (q p) (j : Fin q.val) :
    ad (globalRep q (some j)) p =
      GLq.n p j.val * GLq.a p (Ifd.rat (GLq.prime q) p) * (GLq.n p j.val)⁻¹ := by
  simp [ad_eq, globalRep, -map_natCast]

private theorem n_mem (p : Primes) (j : ℕ) :
    GLq.n p j ∈ GLq.K p := by
  simpa [GLq.n_mem_K] using (j : ℤ_[p]).prop

theorem ad_away (hN : N ≠ 0) (hq : q.val ≡ 1 [MOD N]) (hne : p ≠ q) (j) :
    ad (globalRep q j) p ∈ GLq.Kp p (N.factorization p.val) := by
  let u := Ifd.rat (GLq.prime q) p
  have hu : ‖u.val‖ = 1 := by simpa [u, hne] using GLq.norm_cast_prime p q
  have hu' : ‖u.val - 1‖ ≤ GLq.r p ^ N.factorization p.val := by
    let : NeZero N := ⟨hN⟩
    have : ZHat.mod N q.val = ZHat.mod N (1 : ZHat) := by
      simpa using (ZMod.natCast_eq_natCast_iff ..).mpr hq
    simpa [u] using (mod_eq N _ _).mp this p
  cases j with
  | none =>
    rw [ad_none, GLq.d_mem_Kp]
    exact ⟨hu, hu'⟩
  | some j =>
    rw [ad_some]
    exact (Subgroup.mem_normalizer_iff.mp (GLq.Kp_normal _ _ (n_mem ..)) _).mp
      ((GLq.a_mem_Kp ..).mpr ⟨hu, hu'⟩)

theorem local_global (hN : N ≠ 0) (hq : q.val ≡ 1 [MOD N]) (j) :
    (localRep q j)⁻¹ * ad (globalRep q j) ∈ Kp N := by
  rw [mem_Kp]
  intro p
  rw [RestrictedProduct.mul_apply, RestrictedProduct.inv_apply]
  rcases eq_or_ne p q with rfl | hne
  · rw [Nat.factorization_eq_zero_of_not_dvd (ndvd hq), GLq.Kp_zero]
    have hπ : Ifd.rat (GLq.prime p) p = GLq.πq p := Units.ext (by simp)
    cases j with
    | none => simp [localRep, ad_none, hπ]
    | some j =>
      rw [ad_some, hπ, localRep]
      simp only [R.single_same, inv_mul_cancel_left]
      exact (GLq.K _).inv_mem (n_mem ..)
  · simpa [local_away hne] using ad_away hN hq hne j

/-- Correction for evaluating T on V at g ∈ K. -/
def adjust (q : Primes) (g : GLAd) (j) :=
  g⁻¹ * ((localRep q j)⁻¹ * ad (globalRep q j)) * g

variable {g : GLAd}

theorem adjust_mem (hN : N ≠ 0) (hq : q.val ≡ 1 [MOD N]) (hg : g ∈ K) (j) :
    adjust q g j ∈ Kp N := by
  simpa [adjust] using (Subgroup.mem_normalizer_iff.mp
    (Kp_normal N (K.inv_mem hg)) _).mp (local_global hN hq j)

theorem adjust_away (hne : p ≠ q) (g) (j) :
    adjust q g j p = (g p)⁻¹ * ad (globalRep q j) p * g p := by
  simp [adjust, local_away hne]

/-! ## Upper shift formula -/

variable {R : Type} [CommRing R] (π : Rep.{0} R GLAd)

theorem opT_sum (q) :
    opT π q = ∑ j, π.ρ (localRep q j) := by
  rw [opT_def, opU_def, Fintype.sum_option, add_comm]
  rfl

section
variable [GLq.Hecke]

theorem opT_at {x} (hx : x ∈ fixedAt π (GLq.K q)) (hg : g ∈ K) :
    π.ρ g (opT π q x) =
      ∑ j, π.ρ (ad (globalRep q j) * g) (π.ρ (adjust q g j)⁻¹ x) := by
  rw [← opT_comm_ρ_of_fixed hx ((mem_K g).mp hg q), opT_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [←Module.End.mul_apply, ← map_mul]
  simp [adjust, mul_assoc]

theorem opT_at_fixed (hN : N ≠ 0) (hq : q.val ≡ 1 [MOD N]) {x} (hx : x ∈ π.Fixed (Kp N))
    (hg : g ∈ K) :
    π.ρ g (opT π q x) = ∑ j, π.ρ (ad (globalRep q j) * g) x := by
  rw [opT_at π (fixed_le_fixedAt π (single_mem_Kp_of_ndvd (ndvd hq)) hx) hg]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [π.mem_Fixed.mp hx _ ((Kp N).inv_mem (adjust_mem hN hq hg j))]

/-- Eigen formula in upper data. -/
theorem opT_upper (hN : N ≠ 0) (hq : q.val ≡ 1 [MOD N])
    {x} (hx : x ∈ π.Fixed (Kp N)) (l : π →ₗ[R] R) (w : GLQr → R)
    (hw : ∀ a ∈ upper, ∀ y, l (π.ρ (ad a * y) x) = w a * l (π.ρ y x)) (y) :
    l (π.ρ y (opT π q x)) =
      (∑ j, w (globalRep q j)) * l (π.ρ y x) := by
  obtain ⟨b, hb, hy⟩ := exists_upper y
  let g := ad b * y
  have hbi := upper.inv_mem (mem_upper.mpr hb)
  rw [show y = ad b⁻¹ * g by simp [g], hw _ hbi, map_mul, Module.End.mul_apply,
    opT_at_fixed π hN hq hx (show g ∈ K from hy), map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Module.End.mul_apply, ←map_mul, hw _ hbi, hw _ (global_upper q j), mul_left_comm]

omit [GLq.Hecke] in
theorem opT_raw_apply {V : Type} [AddCommGroup V] [Module R V] (q)
    (f : Ind → V) (a g) :
    opT (raw R V) q f (a, g) = ∑ j, f (a, g * localRep q j) := by
  rw [opT_sum, LinearMap.sum_apply, Finset.sum_apply]
  rfl

private theorem b_formula (hN : N ≠ 0) (hq : q.val ≡ 1 [MOD N])
    (b : GLAd → R) (hr : ∀ g, ∀ k ∈ Kp N, b (g * k) = b g)
    (hl : ∀ a ∈ upper, ∀ g, b (ad a * g) = b g) (y) :
    ∑ j, b (y * localRep q j) = (q.val + 1:R) * b y := by
  let f : Ind → R := fun i => b i.2
  let l : (Ind → R) →ₗ[R] R := LinearMap.proj (1, 1)
  have hf : f ∈ (raw R R).Fixed (Kp N) :=
    (Rep.mem_Fixed _).mpr fun _ hk => funext fun i => hr i.2 _ hk
  have e (x : Ind → R) (g) : l ((raw R R).ρ g x) = x (1, g) :=
    show x (1, 1 * g) = _ by rw [one_mul]
  have E := opT_upper _ hN hq hf l (fun _ => 1)
    (fun a ha g => by rw [e, e, one_mul]; exact hl a ha g) y
  rw [e, opT_raw_apply, e] at E
  simpa [f, Choice] using E

end

theorem ParBoundary.assemblyStep [GLq.Hecke] : ParBoundary where
  opT_ker := by
    intro R _ H N hN hl _ q hq c hc
    obtain ⟨b, hr, hu, e⟩ := Scalar.kernel c hc
    rw [e]
    funext ⟨a, g⟩
    rw [opT_raw_apply]
    simp only [diff, Pi.smul_apply, ← mul_assoc, smul_eq_mul]
    rw [Finset.sum_sub_distrib, b_formula hN hq b _ hu, b_formula hN hq b _ hu, mul_sub]
    all_goals exact fun x _ hk => hr x _ (hl hk)

/-! ## Boundary obstruction calculation

Let d be an ordinary cocycle of level ρ, with upper values lying
in a stable submodule U. We want to lower a filtration condition on d's
value on t, a cusp loop (translation), modulo the boundary
values `δ(t, U)`. Here δ(t,v) = (ρ(turn(t))⁻¹ − 1) v.

Use a prime q≡1 (mod N) invertible on coefficients,
ρ trivial at the q-component. Below, j runs through `Choice q`,
α(j) the global representative,
k(j) = `adjust`, s(j) = 1 or q²; t^q α(j) = α(j) t^s(j).
Suppose at the given step ρ(k(j)) is scalar λ(j) modulo lower.
Then T(q)−c lowers this step (mod boundaries), where q c = ∑ s(j) λ(j).
-/

variable {V : Type} [AddCommGroup V] [Module R V] {H : Subgroup GLAd}

structure UpperValues (ρ : Representation R H V) (U : Submodule R V) (d : Ind → V) : Prop where
  coc : IsCocycle d
  level : IsLevel ρ d
  inside (a) (ha : a ∈ upper) (g) : d (a, g) ∈ U

variable {ρ : Representation R H V} {U : Submodule R V} {d : Ind → V}

@[expose] def delta (ρ : Representation R H V) (t : loop H g) : Module.End R V :=
  ρ (turn H g t)⁻¹ - 1

@[expose] def boundaries (ρ : Representation R H V) (U : Submodule R V) (t : loop H g) :
    Submodule R V :=
  U.map (delta ρ t)

theorem delta_apply (t : loop H g) (w) :
    delta ρ t w = ρ (turn H g t)⁻¹ w - w := rfl

namespace UpperValues

variable {t : loop H g}

private theorem pow_upper (ht : t.val ∈ upper) (n : ℕ) :
    (t ^ n).val ∈ upper := upper.pow_mem ht n

private theorem mul (hd : UpperValues ρ U d) (a b : loop H g) :
    d ((a * b).val, g) = ρ (turn H g b)⁻¹ (d (a.val, g)) + d (b.val, g) :=
  hd.coc.loopLaw hd.level g a a.prop b b.prop

private theorem residual_mul (hd : UpperValues ρ U d) (a b : loop H g) (w) :
    d ((a * b).val, g) - delta ρ (a * b) w =
      ρ (turn H g b)⁻¹ (d (a.val, g) - delta ρ a w) +
      (d (b.val, g) - delta ρ b w) := by
  rw [hd.mul]
  simp only [delta_apply, map_mul, mul_inv_rev, Module.End.mul_apply, map_sub]
  abel

private theorem residual_pow (hd : UpperValues ρ U d)
    (L : Submodule R V) (hL : ∀ v ∈ L, ρ (turn H g t)⁻¹ v ∈ L)
    {w} (h : d (t, g) - delta ρ t w ∈ L) (n : ℕ) :
    d ((t ^ n).val, g) - delta ρ (t ^ n) w ∈ L := by
  induction n with
  | zero => simp [hd.coc.one, delta_apply]
  | succ n ih =>
    rw [pow_succ, hd.residual_mul]
    exact L.add_mem (hL _ ih) h

theorem delta_zpowers (hd : UpperValues ρ U d) {w} (h : d (t, g) = delta ρ t w)
    {a} (ha : a ∈ Subgroup.zpowers t) : d (a.val, g) = delta ρ a w := by
  have hp (n : ℕ) : d ((t ^ n).val, g) - delta ρ (t ^ n) w = 0 :=
    hd.residual_pow ⊥ (by simp) (sub_eq_zero.mpr h) n
  apply sub_eq_zero.mp
  obtain ⟨n, rfl⟩ := ha
  cases n with
  | ofNat n => exact hp n
  | negSucc n =>
    have e := hd.residual_mul (t ^ (n + 1)) (t ^ (n + 1))⁻¹ w
    rw [hp, map_zero, zero_add, mul_inv_cancel] at e
    dsimp only
    rw [zpow_negSucc, ← e]
    simp [hd.coc.one, delta_apply]

private theorem pow_mod (hd : UpperValues ρ U d) (ht : t.val ∈ upper) (n : ℕ) :
    d ((t ^ n).val, g) ≡ (n:R) • d (t, g) [SMOD boundaries ρ U t] := by
  induction n with
  | zero => simp [hd.coc.one]
  | succ n ih =>
    have h : delta ρ t (d ((t ^ n).val, g)) ∈ boundaries ρ U t :=
      ⟨_, hd.inside _ (pow_upper ht n) g, rfl⟩
    rw [pow_succ, hd.mul, Nat.cast_succ, add_smul, one_smul]
    exact ((SModEq.sub_mem.mpr (by simpa only [delta_apply] using h)).trans ih).add .rfl

end UpperValues

@[expose] def speed (q : Primes) : Choice q → ℕ
  | none => q.val ^ 2
  | some _ => 1

private theorem speed_entry (q : Primes) (j) :
    (q.val : ℚ) * (globalRep q j).val 1 1 = speed q j * (globalRep q j).val 0 0 := by
  rw [(diagonal q j).1, (diagonal q j).2.1]
  cases j <;> simp [speed, topEntry, botEntry, pow_two]

open ModularGroup

private theorem pass (q : Primes) {x : GLQr} (hx : x ∈ Subgroup.zpowers (sl T)) (j) :
    x ^ q.val * globalRep q j = globalRep q j * x ^ (speed q j) := by
  obtain ⟨n, rfl⟩ := hx
  dsimp only
  simp only [← zpow_natCast, ← zpow_mul, ← map_zpow]
  refine Subtype.ext (Units.ext (Matrix.ext fun a b => ?_))
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Units.val_mul, Units.val_mul]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, sl_entry, coe_T_zpow]
  fin_cases a <;> fin_cases b <;> simp [(diagonal q j).2.2]
  linear_combination (n : ℚ) * speed_entry q j

private theorem TrivialOn.eq_away
    (hs : TrivialOn ρ ((GLq.K q).map (single q))) (ht : H ≤ K)
    (x y : H) (e : ∀ p, p ≠ q → x.val p = y.val p) :
    ρ x = ρ y := by
  refine hs.congr ⟨_, (mem_K _).mp (ht (y⁻¹ * x).prop) q, ?_⟩
  refine RestrictedProduct.ext _ _ fun p => ?_
  rcases eq_or_ne p q with rfl | h
  · simp
  · simp [Modularity.R.single_ne _ h, e p h]

/-- Setup for the q-boundary calculation. -/
structure LowerBase (q : Primes) (N : ℕ) (ρ : Representation R H V)
    (U : Submodule R V) : Prop where
  hN : N ≠ 0
  hq : q.val ≡ 1 [MOD N]
  sub : Kp N ≤ H
  compact : H ≤ K
  sph : TrivialOn ρ ((GLq.K q).map (single q))
  stable (k) (v) : v ∈ U → ρ k v ∈ U
  unit : IsUnit (q.val : R)

namespace LowerBase

@[expose] def k (h : LowerBase q N ρ U) (hg : g ∈ K) (j : Choice q) : H :=
  ⟨_, h.sub (adjust_mem h.hN h.hq hg j)⟩

variable (h : LowerBase q N ρ U) (hg : g ∈ K) {t : loop H g}

private theorem transport (ht : t.val ∈ Subgroup.zpowers (sl T)) (j) (w) :
    ρ (h.k hg j) (delta ρ (t ^ (speed q j)) w) =
      delta ρ (t ^ q.val) (ρ (h.k hg j) w) := by
  rw [delta_apply, delta_apply, map_sub, ← Module.End.mul_apply, ← Module.End.mul_apply,
    ← map_mul, ← map_mul]
  refine congrArg (fun m : Module.End R V => m w - _) ?_
  refine h.sph.eq_away h.compact _ _ (fun p hp => ?_)
  have e : globalRep q j * (t.val ^ speed q j)⁻¹ =
      (t.val ^ q.val)⁻¹ * globalRep q j := by
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, pass q ht, mul_inv_cancel_right]
  simp only [k, Subgroup.coe_mul, Subgroup.coe_inv, turn_val, SubgroupClass.coe_pow,
    RestrictedProduct.mul_apply, RestrictedProduct.inv_apply, adjust_away hp]

  simpa [mul_assoc] using congrArg (fun a => (g p)⁻¹ * ad a p * g p) e

include h in
private theorem delta_pow {w} (hw : w ∈ U) (n : ℕ) :
    delta ρ (t ^ n) w ∈ boundaries ρ U t := by
  induction n with
  | zero => simp [delta_apply]
  | succ n ih =>
    rw [pow_succ, delta_apply, map_mul, mul_inv_rev, map_mul, Module.End.mul_apply,
      ← sub_add_sub_cancel _ (ρ (turn H g (t ^ n))⁻¹ w)]
    exact (boundaries ρ U t).add_mem ⟨_, h.stable _ _ hw, rfl⟩ ih

private theorem transport_mod (ht : t.val ∈ Subgroup.zpowers (sl T)) (j)
    {w} (hw : w ∈ U) :
    ρ (h.k hg j) (delta ρ (t ^ (speed q j)) w) ∈ boundaries ρ U t := by
  rw [h.transport hg ht]
  exact h.delta_pow (h.stable _ _ hw) _

private theorem slide
    (hd : UpperValues ρ U d) (ht : t.val ∈ Subgroup.zpowers (sl T)) (j) :
    ρ (h.k hg j) (d ((t ^ q.val).val, ad (globalRep q j) * g)) ≡
      ρ (h.k hg j) (d ((t ^ (speed q j)).val, g)) [SMOD boundaries ρ U t] := by
  let x := t ^ q.val
  let y := t ^ (speed q j)
  let a := globalRep q j
  have e : x.val * a = a * y.val := pass q ht j
  have f := hd.coc.mul x.val a g
  rw [e, hd.coc.mul, arr_turn y, hd.level] at f
  have dif : d (x.val, ad a * g) - d (y.val, g) = delta ρ y (d (a, g)) := by
    rw [delta_apply, sub_eq_sub_iff_add_eq_add, f]
  rw [SModEq.sub_mem, ←map_sub, dif]
  exact h.transport_mod hg ht _ (hd.inside _ (global_upper q j) _)

variable [GLq.Hecke]

include h in
theorem apply_T (hd : UpperValues ρ U d) :
    UpperValues ρ U (opT (raw R V) q d) where
  coc := hd.coc.of_local (local_opT _ _)
  level := hd.level.opT h.compact h.sph
  inside a ha g := by
    rw [opT_raw_apply]
    exact U.sum_mem fun _ _ => hd.inside _ ha _

private theorem loop_T
    (hd : UpperValues ρ U d) (ht : t.val ∈ Subgroup.zpowers (sl T)) (htu : t.val ∈ upper) :
    (q.val:R) • opT (raw R V) q d (t, g) ≡
      ∑ j, ρ (h.k hg j) (d ((t ^ (speed q j)).val, g)) [SMOD boundaries ρ U t] := by
  refine ((h.apply_T hd).pow_mod htu q.val).symm.trans ?_
  let x := (t ^ q.val).val
  let P := raw R V
  have here : opT P q d (x, g) =
      P.ρ g (opT P q d) (x, 1) := congrArg (fun z => opT P q d (x, z)) (one_mul _).symm
  rw [here, opT_at P (h.sph.fixedAt hd.level) hg, Finset.sum_apply]
  refine SModEq.sum fun j _ => ?_
  change d (x, 1 * (ad (globalRep q j) * g) * ((h.k hg j)⁻¹).val) ≡ _ [SMOD _]
  rw [one_mul, hd.level, inv_inv]
  exact h.slide hg hd ht j

/-- T minus a weighted scalar lowers the condition on d's value
at t, modulo boundary values. L is the step; L' the lower step. -/
theorem lower
    (ht : t.val ∈ Subgroup.zpowers (sl T)) (htu : t.val ∈ upper)
    (L L' : Submodule R V) (hL : ∀ v ∈ L, ρ (turn H g t)⁻¹ v ∈ L)
    (w : Choice q → R)
    (acts : ∀ j, ∀ v ∈ L, ρ (h.k hg j) v - w j • v ∈ L')
    (s : R) (hs : (q.val:R) * s = ∑ j, w j * speed q j)
    (hd : UpperValues ρ U d)
    (htd : d (t, g) ∈ boundaries ρ U t ⊔ L) :
    opT (raw R V) q d (t, g) - s • d (t, g) ∈ boundaries ρ U t ⊔ L' := by
  let B := boundaries ρ U t
  let C := B ⊔ L'
  obtain ⟨_, ⟨v, hv, rfl⟩, _, hy, e⟩ := Submodule.mem_sup.mp htd
  have hres : d (t, g) - delta ρ t v ∈ L := by rwa [←e, add_sub_cancel_left]
  suffices (q.val:R) • opT (raw R V) q d (t, g) ≡
      (q.val:R) • (s • d (t, g)) [SMOD C] by
    rw [SModEq.sub_mem, ←smul_sub] at this
    exact (C.smul_mem_iff_of_isUnit h.unit).mp this

  have le : B ≤ C := le_sup_left
  refine ((h.loop_T hg hd ht htu).mono le).trans ?_
  rw [← mul_smul, hs, Finset.sum_smul]
  refine SModEq.sum fun j _ => ?_
  let a := t ^ speed q j
  let z := d (a, g) - delta ρ a v
  have hz : z ∈ L := hd.residual_pow L hL hres _
  rw [mul_smul]
  calc
    _ ≡ ρ (h.k hg j) z [SMOD C] := by
      rw [SModEq.sub_mem, ← map_sub]
      unfold z a
      rw [sub_sub_cancel]
      exact le (h.transport_mod hg ht _ hv)
    _ ≡ w j • z [SMOD C] := (SModEq.sub_mem.mpr (acts j _ hz)).mono le_sup_right
    _ ≡ w j • d (a, g) [SMOD C] := by
      apply SModEq.smul
      apply SModEq.symm
      rw [SModEq.sub_mem]
      unfold z
      rw [sub_sub_cancel]
      exact le (h.delta_pow hv _)
    _ ≡ _ [SMOD C] := ((hd.pow_mod htu _).mono le).smul _

end LowerBase

end OAI.NumberTheory.Transcendence.Modularity.Pat
