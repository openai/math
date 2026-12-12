module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.LocalGenericAI
public import OAI.NumberTheory.Transcendence.Modularity.Aut.GFinite


/-!
# Elementary N Fourier theory

Coinvariant functors, twisted projection and kernel description,
Fourier existence. All algebraic: compact subgroup averaging and
cyclic sums only.
-/

@[expose] public section
noncomputable section

open Nat (Primes)
open Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.Modularity.GLq

open Multiplicative
open Representation (Coinvariants)

variable (q : Primes)

/-- Fractional ideals. -/
def disk (s : ℤ) : AddSubgroup ℚ_[q] :=
  (IsUltrametricDist.closedBall_openAddSubgroup _ (zpow_pos (r_pos q) s)).toAddSubgroup

theorem mem_disk (s x) : x ∈ disk q s ↔ ‖x‖ ≤ r q ^ s :=
  (Metric.mem_closedBall.trans (by rw [dist_zero_right]))

theorem compact_disk (s) : IsCompact (disk q s : Set ℚ_[q]) := isCompact_closedBall ..

theorem anti_disk : Antitone (disk q) :=
  fun _ _ h _ hx => (mem_disk ..).mpr (((mem_disk ..).mp hx).trans ((r_strict q).antitone h))

@[simp] theorem mem_disk_zero (x) : x ∈ disk q 0 ↔ ‖x‖ ≤ 1 := by rw [mem_disk,zpow_zero]

theorem coe_mem_disk (x : ℚ_[q]ˣ) (s) : x.val ∈ disk q s ↔ s ≤ ordq q x := by
  rw [mem_disk,le_ordq]

theorem gen_disk (s : ℤ) : (q : ℚ_[q]) ^ s ∈ disk q s := by
  rw [mem_disk,norm_zpow,norm_q]

variable {q}

theorem mul_disk {x y} {s t u : ℤ} (hx : x ∈ disk q s) (hy : y ∈ disk q t) (h : u ≤ s+t) :
    x*y ∈ disk q u := by
  refine anti_disk q h ?_
  rw [mem_disk] at hx hy ⊢
  rw [norm_mul,zpow_add₀ (r_pos q).ne']
  exact mul_le_mul hx hy (norm_nonneg _) (zpow_pos (r_pos q) _).le

theorem ψ_disk {x y} {s} (hx : x ∈ disk q s) (hy : y ∈ disk q (-s)) : ψ q (y*x) = 1 := by
  rw [ψ_one,← mem_disk_zero]; exact mul_disk hy hx (by omega)

theorem ψ_gen (y : ℚ_[q]) (s : ℤ) :
    ψ q (y * (q:ℚ_[q])^s) = 1 ↔ y ∈ disk q (-s) := by
  rw [ψ_one,norm_mul,norm_zpow,norm_q,mem_disk,zpow_neg, ← one_div,
    le_div_iff₀ (zpow_pos (r_pos q) _)]

theorem small_disk {P : ℚ_[q] → Prop} (h : ∀ᶠ x in 𝓝 0, P x) :
    ∃ s, ∀ x ∈ disk q s, P x := by
  obtain ⟨ε,hε,h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp h
  obtain ⟨s,hs⟩ := exists_pow_lt_of_lt_one hε (r_lt q)
  exact ⟨s, fun _ hx => h (Metric.closedBall_subset_closedBall (by simpa using hs.le) hx)⟩

theorem large_disk {C : Set ℚ_[q]} (h : IsCompact C) :
    ∀ᶠ s in atBot, C ⊆ disk q s := by
  obtain ⟨c,hc⟩ := h.isBounded.exists_norm_le
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt c ((one_lt_inv₀ (r_pos q)).mpr (r_lt q))
  filter_upwards [eventually_le_atBot (-(n:ℤ))] with s hs x hx
  apply anti_disk q hs
  rw [mem_disk,zpow_neg,zpow_natCast, ← inv_pow]
  exact (hc x hx).trans hn.le

theorem eventually_disk (x : ℚ_[q]) : ∀ᶠ s in atBot, x ∈ disk q s :=
  (large_disk (isCompact_singleton (x := x))).mono fun _ h => h rfl

theorem disk_induction {s} {P : ℚ_[q] → Prop} {x : ℚ_[q]} (hx : x ∈ disk q s)
    {t} (ht : ‖t‖ = r q ^ s) (hp : IsClosed {x | P x}) (hn : ∀ i : ℕ, P (i • t)) :
    P x := by
  have pos : 0 < ‖t‖ := ht ▸ zpow_pos (r_pos q) _
  let u : ℤ_[q] := ⟨x/t, by rw [norm_div, div_le_one pos, ht]; exact (mem_disk ..).mp hx⟩
  have cont : Continuous (fun v : ℤ_[q] => (v:ℚ_[q]) * t) := by fun_prop
  have h : P ((u:ℚ_[q]) * t) :=
    PadicInt.denseRange_natCast.induction_on u (hp.preimage cont) (fun i => by simpa using hn i)
  exact (div_mul_cancel₀ x (norm_pos_iff.mp pos)) ▸ h

theorem ψ_ne (x : ℚ_[q]) : ψ q x ≠ 0 := norm_ne_zero_iff.mp (by simp)

variable (π : Rep.{0} ℂ (GLq q)) (y : ℚ_[q])

/-- Restrict to N and twist. -/
abbrev unip : Rep ℂ (Multiplicative ℚ_[q]) :=
  (π.pull (n q).toMonoidHom).twist
    { toFun := fun x => (ψ q (y*x.toAdd))⁻¹
      map_one' := by simp
      map_mul' := fun _ _ => by rw [toAdd_mul,mul_add,AddChar.map_add_eq_mul,mul_inv] }

theorem unip_action (x v) :
    (unip π y).ρ (ofAdd x) v = (ψ q (y*x))⁻¹ • π.ρ (n q x) v := rfl

/-- Multiplicative disk subgroup. -/
def nDisk (q : Primes) (s : ℤ) := AddSubgroup.toSubgroup (disk q s)

theorem compact_nDisk (q : Primes) (s) : IsCompact (nDisk q s : Set (Multiplicative ℚ_[q])) :=
  compact_disk q s

/-- Twisted average. -/
def nav (s : ℤ) : Module.End ℂ π := (unip π y).avg (nDisk q s)

variable {s : ℤ} {x : ℚ_[q]}

theorem nav_n (hx : x ∈ disk q s) (v) :
    nav π y s (π.ρ (n q x) v) = ψ q (y*x) • nav π y s v := by
  rw [← inv_smul_eq_iff₀ (ψ_ne _), ← map_smul, ← unip_action]
  exact Rep.avg_ρ (unip π y) (show ofAdd x ∈ nDisk q s from hx) v

theorem n_nav (hx : x ∈ disk q s) (v) :
    π.ρ (n q x) (nav π y s v) = ψ q (y*x) • nav π y s v := by
  rw [← inv_smul_eq_iff₀ (ψ_ne _), ← unip_action]
  exact Rep.ρ_avg (unip π y) (show ofAdd x ∈ nDisk q s from hx) v

variable {π}

theorem smooth_unip (h : π.IsSmooth) : (unip π y).IsSmooth :=
  (h.pull (G2.continuous_n ℚ_[q])).twist
    (((lc_ψ q).comp_continuous (continuous_const.mul continuous_id)).inv)

theorem nav_nav (h : π.IsSmooth) {t} (hst : s ≤ t) (v) :
    nav π y s (nav π y t v) = nav π y s v :=
  (smooth_unip y h).avg_avg_of_ge (compact_nDisk q t) (anti_disk q hst) v

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem apply_avg_of_const {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {τ : Rep ℂ G} (h : τ.IsSmooth) {K : Subgroup G} (hc : IsCompact (K : Set G))
    (f : τ →ₗ[ℂ] V) {v w} (hf : ∀ g ∈ K, f (τ.ρ g v) = w) : f (τ.avg K v) = w := by
  have := isCompact_iff_compactSpace.mp hc
  let U := (τ.stab v).subgroupOf K
  have := U.quotient_finite_of_isOpen ((h.stab_isOpen v).preimage continuous_subtype_val)
  let := Fintype.ofFinite (K ⧸ U)
  rw [h.avg_eq_cosets hc (L := τ.stab v) (Rep.le_stab.mp le_rfl), map_smul,map_sum]
  simp [hf _ (Subtype.prop _), ← Nat.cast_smul_eq_nsmul ℂ]
  rw [Subgroup.relIndex,Subgroup.index,Nat.card_eq_fintype_card]
  exact inv_smul_smul₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') _

variable {y}

theorem apply_nav (h : π.IsSmooth) (f : π →ₗ[ℂ] V)
    {v w} (hf : ∀ x ∈ disk q s, f (π.ρ (n q x) v) = ψ q (y*x) • w) :
    f (nav π y s v) = w :=
  apply_avg_of_const (smooth_unip y h) (compact_nDisk q s) f (fun g hx => by
    obtain ⟨x,rfl⟩ := ofAdd.surjective g
    rw [unip_action, map_smul, inv_smul_eq_iff₀ (ψ_ne _)]
    exact hf x hx)

theorem nav_eq (h : π.IsSmooth) {v}
    (hv : ∀ x ∈ disk q s, π.ρ (n q x) v = ψ q (y*x) • v) :
    nav π y s v = v :=
  apply_nav h LinearMap.id hv

theorem nav_mem (h : π.IsSmooth) (S : Submodule ℂ π)
    {v} (hv : ∀ x ∈ disk q s, π.ρ (n q x) v ∈ S) (y) :
    nav π y s v ∈ S :=
  (smooth_unip y h).avg_in_submodule (compact_nDisk q s) S
    fun g hg => S.smul_mem _ (hv g.toAdd hg)

theorem map_nav {σ : Rep.{0} ℂ (GLq q)} (h : π.IsSmooth) (h' : σ.IsSmooth)
    (f : π.Hom' σ) (y s v) : f (nav π y s v) = nav σ y s (f v) :=
  ((f.pull (n q).toMonoidHom).twist _).map_avg (smooth_unip y h) (smooth_unip y h')
    (compact_nDisk q s) v

theorem nav_congr (h : π.IsSmooth) {z} (hy : y-z ∈ disk q (-s)) :
    nav π y s = nav π z s := by
  ext v
  have agree x (hx : x ∈ disk q s) : ψ q (y*x) = ψ q (z*x) := by
    rw [ψ_eq, ← ψ_one, ← sub_mul, ψ_disk hx hy]
  calc nav π y s v
    _ = nav π z s (nav π y s v) :=
      (nav_eq h (fun _ hx => by rw [n_nav π _ hx, agree _ hx])).symm
    _ = _ := apply_nav h _ fun _ hx => by rw [nav_n π _ hx, agree _ hx]

theorem lc_nav (h : π.IsSmooth) (s : ℤ) :
    IsLocallyConstant fun y => nav π y s := by
  rw [IsLocallyConstant.iff_exists_open]
  intro z
  exact ⟨Metric.ball z (r q ^ (-s)), Metric.isOpen_ball,
    Metric.mem_ball_self (zpow_pos (r_pos q) _),
    fun y hy => nav_congr h ((mem_disk ..).mpr (by rw [← dist_eq_norm]; exact hy.le))⟩

variable (π y)

/-- Twisted coinvariants. -/
abbrev NCoin := Coinvariants (unip π y).ρ

def coin : π →ₗ[ℂ] NCoin π y := Coinvariants.mk _

theorem coin_surj : Function.Surjective (coin π y) := Coinvariants.mk_surjective _

theorem coin_n (x v) : coin π y (π.ρ (n q x) v) = ψ q (y*x) • coin π y v := by
  rw [← inv_smul_eq_iff₀ (ψ_ne _), ← map_smul, ← unip_action]
  exact Coinvariants.mk_self_apply ..

variable {π y}

def coinLift (f : π →ₗ[ℂ] V)
    (hf : ∀ x v, f (π.ρ (n q x) v) = ψ q (y*x) • f v) :
    NCoin π y →ₗ[ℂ] V :=
  Coinvariants.lift _ f fun g => LinearMap.ext fun _ => by
    obtain ⟨x,rfl⟩ := ofAdd.surjective g
    rw [LinearMap.comp_apply,unip_action,map_smul,inv_smul_eq_iff₀ (ψ_ne _),hf]

theorem lift_coin (f : π →ₗ[ℂ] V) (hf) (v) : coinLift f hf (coin π y v) = f v := rfl

theorem coin_nav (h : π.IsSmooth) (y s v) :
    coin π y (nav π y s v) = coin π y v :=
  apply_nav h _ fun _ _ => coin_n ..

theorem eventually_nav_zero {v} (hv : coin π y v = 0) :
    ∀ᶠ s in atBot, nav π y s v = 0 := by
  replace hv := (Submodule.Quotient.mk_eq_zero (Coinvariants.ker (unip π y).ρ)).mp hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨⟨g,v⟩,rfl⟩ := hv
    filter_upwards [eventually_disk g.toAdd] with s hs
    rw [map_sub, sub_eq_zero]
    exact (unip π y).avg_ρ (show g ∈ nDisk q s from hs) v
  | zero => exact .of_forall (by simp)
  | add _ _ _ _ hx hy => filter_upwards [hx,hy] with _ hx hy; rw [map_add,hx,hy,zero_add]
  | smul _ _ _ hx => filter_upwards [hx] with _ hx; rw [map_smul,hx,smul_zero]

theorem coin_zero (h : π.IsSmooth) (v) :
    coin π y v = 0 ↔ ∃ s, nav π y s v = 0 :=
  ⟨fun hv => (eventually_nav_zero hv).exists,
   fun ⟨_,hv⟩ => by rw [← coin_nav h, hv, map_zero]⟩

variable {σ : Rep.{0} ℂ (GLq q)}

def coinMap (f : π.Hom' σ) (y) : NCoin π y →ₗ[ℂ] NCoin σ y :=
  coinLift (coin σ y ∘ₗ f.toLinearMap) (by simp [f.map_ρ, coin_n])

theorem coinMap_coin (f : π.Hom' σ) (y v) :
    coinMap f y (coin π y v) = coin σ y (f v) := rfl

theorem coinMap_inj (h : π.IsSmooth) (h' : σ.IsSmooth)
    (f : π.Hom' σ) (hf : Function.Injective f) (y) : Function.Injective (coinMap f y) := by
  refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
  obtain ⟨v,rfl⟩ := coin_surj π y v
  rw [coinMap_coin,coin_zero h'] at hv
  obtain ⟨s,hs⟩ := hv
  exact (coin_zero h _).mpr ⟨s,hf (by rw [map_nav h h', hs, map_zero])⟩

/-! ### Cyclic Fourier sums -/

section Cyclic

open Finset

theorem sum_fixed (T : Module.End ℂ V) (m : ℕ) (v) (h : (T ^ m) v = v) :
    T (∑ i ∈ range m, (T ^ i) v) = ∑ i ∈ range m, (T ^ i) v := by
  have hsum := sum_range_sub (fun i => (T ^ i) v) m
  simpa [sum_sub_distrib, pow_succ', h, map_sum, sub_eq_zero] using hsum

theorem sum_packet_ne (m : ℕ) (hm : 0 < m) (ξ : ℂ) (hξ : orderOf ξ = m)
    (T : Module.End ℂ V) (v) (hv : v ≠ 0) :
    ∃ j : ℕ, (∑ i ∈ range m, ((ξ^j • T)^i) v) ≠ 0 := by
  by_contra! h
  have H : (∑ j ∈ range m, ∑ i ∈ range m, ((ξ^j • T)^i) v) = 0 :=
    sum_eq_zero fun j _ => h j
  rw [sum_comm,sum_eq_single_of_mem 0 (mem_range.mpr hm)] at H
  · simp only [pow_zero,Module.End.one_apply,sum_const,card_range,
      ← Nat.cast_smul_eq_nsmul ℂ] at H
    exact smul_ne_zero (by exact_mod_cast hm.ne') hv H
  intro i hi hi0
  have ne : ξ^i ≠ 1 := fun e =>
    (mem_range.mp hi).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) (hξ ▸ orderOf_dvd_of_pow_eq_one e))
  simp only [smul_pow,LinearMap.smul_apply,(pow_right_comm ξ · i), ← sum_smul]
  rw [geom_sum_eq ne,pow_right_comm,show ξ^m = 1 from hξ ▸ pow_orderOf_eq_one ξ]
  simp

theorem fixed_disk_iff (τ : Rep ℂ (Multiplicative ℚ_[q])) (h : τ.IsSmooth)
    (ht : ‖x‖ = r q ^ s) (v) :
    v ∈ τ.Fixed (nDisk q s) ↔ τ.ρ (ofAdd x) v = v := by
  rw [← Rep.le_stab, ← Rep.mem_stab]
  refine ⟨fun hv => hv ((mem_disk ..).mpr ht.le), fun hx z hz => ?_⟩
  exact disk_induction (P := fun t => ofAdd t ∈ τ.stab v) (x := z.toAdd) hz ht
    ((τ.stab v).isClosed_of_isOpen (h.stab_isOpen v))
    (fun i => pow_mem hx i)

theorem sum_nav (h : π.IsSmooth) (hx : ‖x‖ = r q ^ s)
    (m : ℕ) (v)
    (hfix : ((unip π y).ρ (ofAdd x)^m) v = v) :
    (∑ i ∈ range m, ((unip π y).ρ (ofAdd x)^i) v) = (m:ℂ) • nav π y s v := by
  have e := sum_fixed _ m v hfix
  have mem := (fixed_disk_iff _ (smooth_unip y h) hx _).mpr e
  rw [← (smooth_unip y h).avg_of_mem (compact_nDisk q s) mem, map_sum]
  have hxd : ofAdd x ∈ nDisk q s := (mem_disk ..).mpr hx.le
  simp only [← map_pow, Rep.avg_ρ _ (pow_mem hxd _)]
  simp [nav, Nat.cast_smul_eq_nsmul]

theorem unip_pow (π : Rep.{0} ℂ (GLq q)) (y x) (m : ℕ) (v) :
    ((unip π y).ρ (ofAdd x)^m) v =
      (ψ q (y*(m • x)))⁻¹ • π.ρ (n q (m • x)) v := by
  rw [← map_pow]
  rfl

theorem sum_nav_zero (h : π.IsSmooth) (hx : ‖x‖ = r q ^ s)
    (m : ℕ) (v) (hfix : π.ρ (n q (m • x)) v = v) :
    (∑ i ∈ range m, π.ρ (n q (i • x)) v) = (m:ℂ) • nav π 0 s v := by
  rw [← sum_nav h hx m v (by rw [unip_pow,hfix]; simp)]
  apply sum_congr rfl; intro i _; rw [unip_pow]; simp

theorem order_ψ (q : Primes) (N : ℕ) :
    orderOf (ψ q ((q:ℚ_[q])^(-(N:ℤ)))) = (q:ℕ)^N := by
  have iff (n : ℕ) : ψ q ((q:ℚ_[q])^(-(N:ℤ))) ^ ((q:ℕ)^n) = 1 ↔ N ≤ n := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ψ_gen, mem_disk, Nat.cast_pow,
      norm_pow, norm_q, ← zpow_natCast, (r_strict q).le_iff_ge]
    omega
  cases N with
  | zero =>
    have h := (iff 0).mpr le_rfl
    rw [pow_zero,pow_one] at h
    rw [h,orderOf_one,pow_zero]
  | succ n => exact orderOf_eq_prime_pow ((iff n).not.mpr (by omega)) ((iff _).mpr le_rfl)

/-- Fixed by unipotents of indicated depth. -/
def NFix (π : Rep.{0} ℂ (GLq q)) (s : ℤ) (v : π) : Prop :=
  ∀ x ∈ disk q s, π.ρ (n q x) v = v

theorem exists_nfix (h : π.IsSmooth) (v) : ∃ s, NFix π s v := by
  have t := (G2.continuous_n ℚ_[q]).tendsto 0
  rw [AddChar.map_zero_eq_one] at t
  exact small_disk (t.eventually (h v))

theorem exists_nav (h : π.IsSmooth) {v} (hv : v ≠ 0) {t}
    (hf : NFix π t v) (hst : s ≤ t) : ∃ y ∈ disk q (-t), nav π y s v ≠ 0 := by
  let N := (t-s).toNat
  let m : ℕ := (q:ℕ)^N
  let x := (q:ℚ_[q])^s
  have qne : (q:ℚ_[q]) ≠ 0 := Nat.cast_ne_zero.mpr q.prop.ne_zero
  obtain ⟨j,hj⟩ := sum_packet_ne m (pow_pos q.prop.pos _) _ (order_ψ q N) (π.ρ (n q x)) v hv
  let y := -(j • (q:ℚ_[q])^(-t))
  have hy : y ∈ disk q (-t) := neg_mem (nsmul_mem (gen_disk ..) j)
  refine ⟨y,hy,fun e => hj ?_⟩
  have act : ψ q ((q:ℚ_[q])^(-(N:ℤ)))^j • π.ρ (n q x) = (unip π y).ρ (ofAdd x) := by
    ext w
    rw [LinearMap.smul_apply, unip_action]
    dsimp [y,x]
    rw [neg_mul,smul_mul_assoc, ← zpow_add₀ qne, show -t+s = -(N:ℤ) by omega,
      AddChar.map_neg_eq_inv,AddChar.map_nsmul_eq_pow,inv_inv]
  have mem : m • x ∈ disk q t := by
    rw [nsmul_eq_mul, Nat.cast_pow, ← zpow_natCast]
    exact mul_disk (gen_disk ..) (gen_disk q s) (by omega)
  rw [act, sum_nav h (show ‖x‖ = r q ^ s by rw [norm_zpow,norm_q]), e, smul_zero]
  rw [unip_pow, ψ_disk mem hy, inv_one, one_smul,hf _ mem]

end Cyclic

/-- Some Fourier fiber detects any nonzero vector. -/
theorem exists_coin (h : π.IsSmooth) {v : π} (hv : v ≠ 0) : ∃ y, coin π y v ≠ 0 := by
  obtain ⟨t,hf⟩ := exists_nfix h v
  let C (s : ℤ) := (disk q (-t) : Set ℚ_[q]) ∩ {y | nav π y s v ≠ 0}
  have mono : Monotone C := fun s u hsu y hy => ⟨hy.1, fun e => hy.2 (by
    rw [← nav_nav y h hsu, e, map_zero])⟩
  have ne s : (C s).Nonempty :=
    (show (C (min s t)).Nonempty from exists_nav h hv hf (min_le_right ..)).mono
      (mono (min_le_left ..))
  have compact s : IsCompact (C s) :=
    (compact_disk ..).inter_right ((lc_nav h s) {f | f v = 0}).isClosed_compl
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    C mono.directed_ge ne compact (fun s => (compact s).isClosed)
  refine ⟨y, fun e => ?_⟩
  obtain ⟨s,hs⟩ := (coin_zero h v).mp e
  exact (Set.mem_iInter.mp hy s).2 hs

theorem exists_coin_one (h : π.IsSmooth) {v}
    (hv : ¬ ∀ x, π.ρ (n q x) v = v) :
    ∃ y, coin π 1 (π.ρ (a q y) v) ≠ 0 := by
  obtain ⟨x,hx⟩ := not_forall.mp hv
  obtain ⟨y,hy⟩ := exists_coin h (sub_ne_zero.mpr hx)
  rw [map_sub, coin_n] at hy
  have yne : y ≠ 0 := by rintro rfl; simp at hy
  lift y to ℚ_[q]ˣ using yne.isUnit
  refine ⟨y,fun e => ?_⟩
  let f : NCoin π 1 →ₗ[ℂ] NCoin π y :=
    coinLift (coin π y ∘ₗ π.ρ (a q y⁻¹)) fun z w => by
      rw [LinearMap.comp_apply, ← act_mul,G2.a_n,act_mul,coin_n,y.mul_inv_cancel_left,one_mul]
      rfl
  apply_fun f at e
  rw [map_zero, lift_coin, LinearMap.comp_apply, ← act_mul, ← map_mul, inv_mul_cancel,
    map_one,act_one] at e
  simp [e] at hy

theorem Generic.nontrivial_coin (h : Generic π) : Nontrivial (NCoin π 1) := by
  obtain ⟨x,v,hv⟩ := h.nt
  obtain ⟨_,hne⟩ := exists_coin_one h.smooth fun e => hv (e x)
  exact ⟨_,_,hne⟩

theorem fixed_of_coin (h : π.IsSmooth) (hc : Subsingleton (NCoin π 1)) (x v) :
    π.ρ (n q x) v = v := by
  by_contra e
  obtain ⟨_,hne⟩ := exists_coin_one h fun hf => e (hf x)
  exact hne (hc.allEq ..)

/-! ### Positive operators -/

theorem nav0_fix (π : Rep.{0} ℂ (GLq q)) (s v) : NFix π s (nav π 0 s v) := by
  intro x hx
  rw [n_nav π _ hx]
  simp

theorem NFix.nav_eq (h : π.IsSmooth) {v} (hv : NFix π s v) : nav π 0 s v = v :=
  GLq.nav_eq h fun _ hx => by rw [hv _ hx]; simp

def LFix (π : Rep.{0} ℂ (GLq q)) (s : ℤ) (v : π) : Prop :=
  ∀ x ∈ disk q s, π.ρ (l q x) v = v

theorem nfix_Kp {m v} (hv : v ∈ π.Fixed (Kp q m)) : NFix π m v :=
  fun _ hx => hv ⟨_, (n_mem_Kp ..).mpr (by simpa using (mem_disk ..).mp hx)⟩

theorem lfix_Kp {m v} (hv : v ∈ π.Fixed (Kp q m)) : LFix π m v :=
  fun _ hx => hv ⟨_, (l_mem_Kp ..).mpr (by simpa using (mem_disk ..).mp hx)⟩

theorem NFix.mono {v} (hv : NFix π s v) {t} (hst : s ≤ t) : NFix π t v :=
  fun _ hx => hv _ (anti_disk q hst hx)

theorem LFix.mono {v} (hv : LFix π s v) {t} (hst : s ≤ t) : LFix π t v :=
  fun _ hx => hv _ (anti_disk q hst hx)

theorem unit_mem_disk (u : ℚ_[q]ˣ) : u.val ∈ disk q (ordq q u) :=
  (coe_mem_disk ..).mpr le_rfl

theorem LFix.a {v} (hv : LFix π s v) (u : ℚ_[q]ˣ) {t} (hst : s ≤ ordq q u + t) :
    LFix π t (π.ρ (GLq.a q u) v) := by
  intro x hx
  have e := G2.a_l u (u.val * x)
  rw [u.inv_mul_cancel_left] at e
  rw [← act_mul, ← e,act_mul,hv _ (mul_disk (unit_mem_disk u) hx hst)]

theorem NFix.move {v} (hv : NFix π s v) (g : GLq q) (u : ℚ_[q]ˣ)
    (he : ∀ z, g * n q z = n q (u.val * z) * g) {t} (hst : s + ordq q u ≤ t) :
    NFix π t (π.ρ g v) := by
  intro x hx
  have e := he (u⁻¹.val * x)
  rw [u.mul_inv_cancel_left] at e
  rw [← act_mul, ← e,act_mul,hv _ (mul_disk (unit_mem_disk _) hx (by rw [ordq_inv]; omega))]

theorem NFix.a {v} (hv : NFix π s v) (u : ℚ_[q]ˣ) {t} (hst : s + ordq q u ≤ t) :
    NFix π t (π.ρ (GLq.a q u) v) :=
  hv.move _ u (G2.a_n u) hst

def Raises (g : GLq q) : Prop :=
  ∀ x, g * n q x = n q ((πq q).val * x) * g

theorem raises_a (q : Primes) : Raises (a q (πq q)) := G2.a_n _

theorem raises_d (q : Primes) : Raises (d q ((πq q)⁻¹)) :=
  fun _ => by rw [G2.d_n,inv_inv]

def pushOp (π : Rep.{0} ℂ (GLq q)) (g : GLq q) (s : ℤ) : Module.End ℂ π :=
  nav π 0 s ∘ₗ π.ρ g

variable {g : GLq q} {v : π}

theorem nfix_push (π : Rep.{0} ℂ (GLq q)) (g s v) : NFix π s (pushOp π g s v) :=
  nav0_fix π s (π.ρ g v)

theorem Raises.sum (h : π.IsSmooth) (hg : Raises g) (hv : NFix π s v) (hx : ‖x‖ = r q ^ s) :
    (∑ i ∈ Finset.range (q:ℕ), π.ρ (n q (i • x) * g) v) =
      (q:ℂ) • pushOp π g s v := by
  simp only [act_mul]
  exact sum_nav_zero h hx _ _ <| hv.move g (πq q) hg le_rfl _ <| by
    rw [mem_disk,nsmul_eq_mul,norm_mul,norm_q,hx,ordq_πq,zpow_add₀ (r_pos q).ne',zpow_one,
        mul_comm]

theorem U_eq_push (h : π.IsSmooth) (hv : NFix π 0 v) :
    U π v = (q:ℂ) • pushOp π (a q (πq q)) 0 v := by
  rw [U_apply, ← (raises_a q).sum h hv (x := 1) (by simp), ← Fin.sum_univ_eq_sum_range]
  simp

theorem Raises.nav (h : π.IsSmooth) (hg : Raises g) (v : π) (s : ℤ) :
    pushOp π g s (GLq.nav π 0 (s-1) v) = pushOp π g s v := by
  refine apply_nav h _ (fun x hx => ?_)
  simp only [pushOp,LinearMap.comp_apply]
  rw [← act_mul,hg,act_mul,
    nav_n π _ (mul_disk (unit_mem_disk (πq q)) hx (by rw [ordq_πq]; omega))]
  simp

theorem Raises.nil (h : π.IsSmooth) (hg : Raises g)
    (hv : coin π 0 v = 0) (s) : ∃ k : ℕ, (pushOp π g s ^ k) v = 0 := by
  obtain ⟨t,ht⟩ := ((eventually_nav_zero hv).and (eventually_lt_atBot s)).exists
  rcases ht with ⟨ht,hts⟩
  clear hv
  generalize hk : (s-t-1).toNat = k
  induction k generalizing t v with
  | zero =>
    have : t = s-1 := by omega
    exact ⟨1,by rw [pow_one, ← hg.nav h, ← this, ht, map_zero]⟩
  | succ k ih =>
    have hstep : GLq.nav π 0 (t+1) (pushOp π g s v) = 0 := by
      rw [pushOp,LinearMap.comp_apply,nav_nav _ h (by omega)]
      change pushOp π g (t+1) v = 0
      rw [← hg.nav h,add_sub_cancel_right,ht,map_zero]
    obtain ⟨i,hi⟩ := ih _ hstep (by omega) (by omega)
    exact ⟨i+1, by rw [pow_succ]; exact hi⟩

end OAI.NumberTheory.Transcendence.Modularity.GLq
