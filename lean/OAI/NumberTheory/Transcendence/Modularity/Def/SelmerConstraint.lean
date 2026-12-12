module

public import OAI.NumberTheory.Transcendence.Modularity.Def.SelmerRay
public import OAI.NumberTheory.Transcendence.Modularity.Def.SieveSpec
public import OAI.NumberTheory.Transcendence.Arith.SUnitDirichlet
import OAI.NumberTheory.Transcendence.Modularity.EighthRoot
import OAI.NumberTheory.Transcendence.Arith.Place.Padic
import Mathlib.GroupTheory.IndexNSmul
import OAI.NumberTheory.Transcendence.Arith.Adele.Ideal
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic

/-!
# Unit constraints

To compute `ray` for the particular windows of interest, we count first
modulo torsion. There is then one further kernel dimension for p=2.

We apply the Kummer sieve of the modularity project (`Def.Sieve`) to ensure
that only these units are in the kernel of constraints, and to detect a specific
idèle in the quotient.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Def.Selmer

open Arith NumberField Subgroup
open Filter hiding mem_iInf mem_comap

variable (p : Nat.Primes) (X : Type*) [CommGroup X]

def core : Subgroup X := power p X ⊔ CommGroup.torsion X

lemma core_index [Module.Finite ℤ (Additive X)] :
    (core p X).index = p.val ^ Module.finrank ℤ (Additive X) := by
  let A := Additive (X ⧸ CommGroup.torsion X)
  have hm : Module.Finite ℤ A :=
    let g := QuotientGroup.mk' (CommGroup.torsion X)
    Module.Finite.of_surjective g.toAdditive.toIntLinearMap
      (QuotientGroup.mk'_surjective (CommGroup.torsion X))
  rw [core, ← QuotientGroup.ker_mk' (CommGroup.torsion X),
    power_ker_index _ _ (QuotientGroup.mk'_surjective _),
    ← finrank_quotient_torsion_eq]
  exact AddSubgroup.index_range_nsmul A p.val

lemma finite_torsion [Module.Finite ℤ (Additive X)] : Finite (CommGroup.torsion X) := by
  let S := (AddCommGroup.torsion (Additive X)).toIntSubmodule
  have hf : Module.Finite ℤ S := inferInstance
  exact Module.finite_of_fg_torsion S (isAddTorsion_iff_isTorsion_int.mp
    (show IsAddTorsion (AddCommGroup.torsion (Additive X)) from
      fun x => (AddCommGroup.torsion (Additive X)).subtype_injective.isOfFinAddOrder_iff.mp x.prop))

variable {p}

lemma enforce_primitive (ρ : Res p) (e : ℕ) :
    ∀ᶠ Q in Enforce ρ, ∀ q ∈ Q, ∃ x : ℚ_[(q : Nat.Primes)], IsPrimitiveRoot x (p.val ^ e) := by
  filter_upwards [enforce_deep ρ e] with Q hQ q hq
  exact exists_primitive_padic q ((Nat.modEq_iff_dvd' q.prop.one_lt.le).mp (hQ q hq).symm)

lemma enforce_split (ρ : Res p) : ∀ᶠ Q in Enforce ρ, ∀ q ∈ Q, Split p q := by
  filter_upwards [enforce_primitive ρ 1, enforce_large ρ p.val] with Q hQ h q hq
  exact ⟨fun he => (h q hq).ne (congrArg Subtype.val he.symm), by simpa using hQ q hq⟩

lemma power_of_primitive {e m : ℕ} (h : ¬p.val ∣ m) {F : Type*} [Field F] {x : Fˣ}
    {z : F} (hz : IsPrimitiveRoot z (p.val ^ (e+1)))
    (hx : x ^ (p.val ^ e * m) = 1) : x ∈ power p _ := by
  have hu : (x.val ^ m) ^ (p.val ^ e) = 1 := by
    rw [← pow_mul, Nat.mul_comm, ← Units.val_pow_eq_pow_val, hx]; rfl
  obtain ⟨i, _, hi⟩ := (hz.pow (NeZero.pos _) (pow_succ' ..)).eq_pow_of_pow_eq_one hu
  rw [pow_right_comm] at hi
  obtain ⟨y, hy⟩ := (pow_mem_range_pow_of_coprime
    ((p.prop.coprime_iff_not_dvd.mpr h).symm) x.val).mp ⟨_, hi⟩
  exact ⟨Units.mk0 y (by rintro rfl; exact x.ne_zero (hy.symm.trans (zero_pow p.prop.ne_zero))), Units.ext hy⟩

lemma enforce_roots (ρ : Res p) :
    ∀ᶠ Q in Enforce ρ, p.val = 2 → ∀ q ∈ Q, ∃ x : ℚ_[(q : Nat.Primes)]ˣ, x.val^2 = 2 := by
  filter_upwards [enforce_primitive ρ 3] with Q h hp q hq
  obtain ⟨x, hx⟩ := h q hq
  rw [hp] at hx
  have he := eighth_add_inv_sq hx
  exact ⟨Units.mk0 _ (fun h => by rw [h] at he; norm_num at he), he⟩

variable {E : IntermediateField ℚ ℂ} [NumberField E]
  {T Q : Finset Nat.Primes}

lemma torsion_SUnits {x : Eˣ} (hx : IsOfFinOrder x) (S : Set Nat.Primes) :
    x ∈ SUnits E S := by
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  refine mem_SUnits.mpr (fun v _ ↦ (pow_eq_one_iff_of_nonneg (v.abv.nonneg _) hn.ne').mp ?_)
  rw [← map_pow, ← Units.val_pow_eq_pow_val, h]
  exact map_one _

def exceptional (p : Nat.Primes) (E : IntermediateField ℚ ℂ) : Eˣ :=
  if (p : Nat.Primes).val = 2 then Units.mk0 p.val (Nat.cast_ne_zero.mpr p.prop.ne_zero) else 1

lemma exceptional_SUnits (hp : p ∈ T) : exceptional p E ∈ SUnits E T := by
  rw [exceptional]
  split
  · exact mem_SUnits.mpr (fun _ hv => abv_SDenoms hv (prime_mem_SDenoms hp))
  · exact one_mem _

def extra (hp : p ∈ T) : SUnits E T :=
  ⟨exceptional p E, exceptional_SUnits hp⟩

def invisible (p : Nat.Primes) (E : IntermediateField ℚ ℂ) [NumberField E] (Q : Finset Nat.Primes) :
    Subgroup Eˣ :=
  ⨅ q : Q, ⨅ v : PPlace E q.val, (power (p : Nat.Primes) _).comap v.place.algebraUnits

lemma mem_invisible {x : Eˣ} :
    x ∈ invisible p E Q ↔
      ∀ q ∈ Q, ∀ v : PPlace E (q : Nat.Primes), ∃ y, y ^ p.val = v.place.algebraUnits x := by
  rw [invisible, mem_iInf, Subtype.forall]
  simp only [mem_iInf]
  rfl

lemma enforce_torsion (ρ : Res p) :
    ∀ᶠ Q in Enforce ρ, CommGroup.torsion (SUnits E T) ≤
      (invisible p E Q).comap (SUnits E T).subtype := by
  have : Finite (places E (T : Set Nat.Primes)) := places_finite T.finite_toSet
  have := finite_torsion (SUnits E T)
  obtain ⟨e, m, h, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.card_pos (α := CommGroup.torsion (SUnits E T))).ne' p.val p.prop.ne_one
  filter_upwards [enforce_primitive ρ (e+1)] with Q hQ x hx
  rw [mem_comap, mem_invisible]
  intro q hq v
  obtain ⟨_, hz⟩ := hQ q hq
  refine power_of_primitive h (hz.map_of_injective
    (algebraMap ℚ_[q] v.place.Completion).injective) ?_
  rw [← map_pow, ← map_pow, ← he, ← map_one v.place.algebraUnits, ← map_one (SUnits E T).subtype]
  exact congrArg _ (congrArg _ (congrArg Subtype.val
    (@pow_card_eq_one' _ _ (⟨x, hx⟩ : CommGroup.torsion _))))

lemma enforce_core (ρ : Res p) :
    ∀ᶠ Q in Enforce ρ, core p (SUnits E T) ≤
      (invisible p E Q).comap (SUnits E T).subtype := by
  filter_upwards [enforce_torsion (E := E) (T := T) ρ] with Q hQ
  refine sup_le ?_ hQ
  rintro _ ⟨x, rfl⟩
  rw [mem_comap, mem_invisible, powMonoidHom_apply, map_pow]
  exact fun q _ v => ⟨_, (map_pow v.place.algebraUnits _ _).symm⟩

lemma enforce_exceptional (ρ : Res p) :
    ∀ᶠ Q in Enforce ρ, exceptional p E ∈ invisible p E Q := by
  filter_upwards [enforce_roots ρ] with Q hQ
  rw [exceptional]
  split
  · next hp =>
    rw [mem_invisible]
    intro q hq v
    obtain ⟨x, hx⟩ := hQ hp q hq
    refine ⟨Units.map (algebraMap ℚ_[q] v.place.Completion).toMonoidHom x, Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val, Units.coe_map]
    change (algebraMap ℚ_[q] v.place.Completion x.val) ^ p.val =
      algebraMap _ _ (p.val : E)
    rw [hp, ← map_pow, hx, map_natCast, map_ofNat, Nat.cast_ofNat]
  · exact one_mem _

def targetUnits (hp : p ∈ T) : Subgroup (SUnits E T) :=
  core p _ ⊔ zpowers (extra hp)

lemma enforce_detect_one {ρ : Res p} (hs : SieveProperty ρ E) (hp : p ∈ T) (x : SUnits E T) :
    ∀ᶠ Q in Enforce ρ, x.val ∈ invisible p E Q → x ∈ targetUnits hp := by
  filter_upwards [hs.detect x] with Q hQ hx
  obtain ⟨y, z, hz, i, hi, he⟩ := hQ (mem_invisible.mp hx)
  let z' : SUnits E T := ⟨z, torsion_SUnits hz _⟩
  let d : SUnits E T := extra hp
  have he' : y^p.val = ((z'⁻¹ * x * (d^i)⁻¹).val) := by
    change _ = z⁻¹ * x.val * ((exceptional p E)^i)⁻¹
    rw [eq_mul_inv_iff_mul_eq, eq_inv_mul_iff_mul_eq, ← mul_assoc]
    symm
    apply Units.ext
    rw [he]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val]
    congr 1
    rcases hi with rfl | hp
    · rw [pow_zero, pow_zero]
    rw [exceptional, ite_eq_left hp, Units.val_mk0, hp, Nat.cast_ofNat]
  have hy : y ∈ SUnits E T := by
    refine mem_SUnits.mpr (fun v hv ↦
      (pow_eq_one_iff_of_nonneg (v.abv.nonneg _) p.prop.ne_zero).mp ?_)
    rw [← map_pow, ← Units.val_pow_eq_pow_val, he']
    exact (mem_SUnits.mp (z'⁻¹ * x * (d^i)⁻¹).property) v hv
  rw [← mul_mem_cancel_left (show z'⁻¹ ∈ targetUnits hp from
    inv_mem (mem_sup_left (mem_sup_right
      ((SUnits E T).subtype_injective.isOfFinOrder_iff.mp hz))))]
  rw [← mul_mem_cancel_right (show (d^i)⁻¹ ∈ targetUnits hp from
    inv_mem (mem_sup_right ⟨i, zpow_natCast ..⟩))]
  exact mem_sup_left (mem_sup_left ⟨⟨y, hy⟩, Subtype.ext he'⟩)

open Idele

def LocalPower (p : Nat.Primes) (Q : Finset Nat.Primes) (x : Idele E) : Prop :=
  ∀ q ∈ Q, ∀ v : PPlace E (q : Nat.Primes), x v.place ∈ power p _

lemma diag_localPower (u : Eˣ) :
    LocalPower p Q (diag u) ↔ u ∈ invisible p E Q := by
  rw [mem_invisible]
  rfl

lemma LocalPower.mul {x y : Idele E} (hx : LocalPower p Q x) (hy : LocalPower p Q y) :
    LocalPower p Q (x*y) :=
  fun q hq v => mul_mem (hx q hq v) (hy q hq v)

def rootTuple (Q : Finset Nat.Primes) (x : Idele E) : Prop :=
  ∀ q ∈ Q, ∀ v : PPlace E (q : Nat.Primes), (x v.place).val ^ 2 = 2

lemma enforce_avoid_one {ρ : Res p} (hs : SieveProperty ρ E) (u : Eˣ) :
    ∀ᶠ Q in Enforce ρ, p.val = 2 → ∀ x, rootTuple Q x → ¬ LocalPower p Q (diag u * x) := by
  by_cases hp : p.val = 2
  · filter_upwards [hs.noFourth hp u] with Q hQ _ x hx h
    apply hQ
    intro q hq v
    obtain ⟨y, hy⟩ := h q hq v
    have hy' : y.val ^ 2 = (v.place.algebraUnits u).val * (x v.place).val := by
      rw [← hp, ← Units.val_pow_eq_pow_val, show y^p.val = _ from hy]
      rfl
    exact ⟨y, by rw [show 4 = 2*2 from rfl, pow_mul, hy', mul_pow, hx q hq v]⟩
  · simp [hp]

structure Captured (E : IntermediateField ℚ ℂ) [NumberField E] (hp : p ∈ T)
    (Q : Finset Nat.Primes) : Prop where
  invisible : (invisible p E Q).comap (SUnits E T).subtype = targetUnits hp
  avoids (he : p.val = 2) (u : SUnits E T) (x) :
    rootTuple Q x → ¬ LocalPower p Q (diag u.val * x)

lemma enforce_captured {ρ : Res p} (hs : SieveProperty ρ E) (hp : p ∈ T) :
    ∀ᶠ Q in Enforce ρ, Captured E hp Q := by
  have : Finite (places E (T : Set Nat.Primes)) := places_finite T.finite_toSet
  let X := SUnits E (T : Set Nat.Primes)
  have hf : (core p X).FiniteIndex :=
    ⟨by rw [core_index]; exact pow_ne_zero _ p.prop.ne_zero⟩
  let s : X ⧸ core p X → X := Quotient.out
  have ratio (u : X) : s ↑u / u ∈ core p X :=
    QuotientGroup.eq_iff_div_mem.mp (Quotient.out_eq _)
  filter_upwards [enforce_core (E := E) (T := T) ρ, enforce_exceptional (E := E) ρ,
    eventually_all.mpr (fun i => enforce_detect_one hs hp (s i)),
    eventually_all.mpr (fun i => enforce_avoid_one hs (s i).val)]
    with Q hc he hd ha
  constructor
  · refine le_antisymm ?_ (sup_le hc (zpowers_le.mpr he))
    intro u hu
    rw [← mul_mem_cancel_left (show s ↑u / u ∈ targetUnits hp from mem_sup_left (ratio u)),
      div_mul_cancel]
    apply hd
    exact div_mul_cancel (s ↑u) u ▸ mul_mem (hc (ratio u)) hu
  · intro hp u x hx h
    apply ha ↑u hp x hx
    rw [← div_mul_cancel (s ↑u) u, Subgroup.coe_mul, map_mul, mul_assoc]
    exact ((diag_localPower ..).mpr (hc (ratio u))).mul h

lemma signedSquare {E : Type*} [Field E] (hi : ¬ IsSquare (-1 : E)) (x : E) (n : ℕ) (hn : 0 < n)
    (hx : x^n = 1) : IsSquare x ∨ IsSquare (-x) := by
  have key (k : ℕ) (y : E) (hk : y^(2*k+1) = 1) : IsSquare y :=
    ⟨y^(k+1), by rw [← pow_add, show k+1 + (k+1) = 2*k+1+1 by omega,
        pow_succ, hk, one_mul]⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [pow_add, ← sq, sq_eq_one_iff] at hx
      rcases hx with h | h
      · exact ih m (by omega) (by omega) h
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact (hi ⟨x^k, by rw [← h, pow_add]⟩).elim
      exact .inr (key k _ (by rw [(show Odd _ from ⟨k, rfl⟩).neg_pow, h, neg_neg]))
    · exact .inl (key m x hx)

def delta (p : Nat.Primes) : ℕ := if p.val = 2 then 1 else 0

lemma target_relative {ρ : Res p} (hs : SieveProperty ρ E) (hp : p ∈ T) :
    (core p (SUnits E T)).relIndex (targetUnits hp) = p.val ^ delta p := by
  rw [targetUnits, relIndex_sup_left, ← QuotientGroup.ker_mk' (core p _), relIndex_ker,
    MonoidHom.map_zpowers, Nat.card_zpowers, delta]
  split
  · next he =>
    obtain ⟨hi, h2, h2'⟩ := hs.nonsquare he
    rw [pow_one]
    apply orderOf_eq_prime
    · rw [← map_pow]
      exact (QuotientGroup.eq_one_iff _).mpr (mem_sup_left (pow_mem_power ..))
    intro h
    obtain ⟨_, ⟨y, rfl⟩, z, hz, e⟩ := mem_sup.mp ((QuotientGroup.eq_one_iff _).mp h)
    change y^p.val * z = extra hp at e
    rw [he] at e
    have ev : y.val.val ^ 2 * z.val.val = 2 := by
      simpa [extra, exceptional, he] using congrArg (fun x => x.val.val) e
    obtain ⟨n, hn, hzn⟩ := isOfFinOrder_iff_pow_eq_one.mp hz
    rcases signedSquare hi z.val.val n hn
      (by simpa using congrArg (fun x => x.val.val) hzn) with hz | hz
    · exact h2 (ev ▸ (IsSquare.sq _).mul hz)
    · apply h2'
      rw [← ev, ← mul_neg]
      exact (IsSquare.sq _).mul hz
  · next he =>
    rw [show (extra hp : SUnits E T) = 1 from Subtype.ext (ite_eq_right he),
      map_one, orderOf_one, pow_zero]

namespace Window

variable (W : Window p E)

lemma signal_localPower {x : Idele E} (h : x ∈ W.signal) : LocalPower p W.Q x := by
  intro q hq v
  have hv : v.val.resPrime ∈ W.Q := (Subtype.ext v.property : v.val.resPrime = q).symm ▸ hq
  simpa only [W.boundary_Q v.val hv] using! mem_box.mp h (.fin v.val)

set_option maxHeartbeats 1200000 in
lemma constraint_eq (hp : p ∈ W.S) (h : Captured E (W.sub hp) W.Q) :
    W.constraint = targetUnits (W.sub hp) := by
  have lift (u : SUnits E W.T) (hu : u ∈ targetUnits (W.sub hp)) (hu' : u.val ∈ SUnits E W.S) :
      u ∈ W.constraint := by
    have huv : LocalPower p W.Q (diag u.val) :=
      (diag_localPower _).mpr (h.invisible.ge hu)
    change diag u.val ∈ W.signal
    apply mem_box.mpr
    rintro (_|v)
    · trivial
    by_cases hq : v.resPrime ∈ W.Q
    · rw [W.boundary_Q _ hq]
      exact huv _ hq ⟨v, rfl⟩
    by_cases hs : v.resPrime ∈ W.S
    · rw [W.boundary_S _ hs]
      trivial
    · exact W.subgroup_le v hq (mem_level.mp ((diag_mem_restricted ..).mpr hu') _ hs)
  refine le_antisymm (fun u hu => h.invisible.le
    ((diag_localPower _).mp (W.signal_localPower hu))) (sup_le (sup_le ?_ ?_) (zpowers_le.mpr ?_))
  · rintro _ ⟨x, rfl⟩
    exact W.pow_constraint _
  · intro u hu
    have hu' : IsOfFinOrder u := hu
    have hval : IsOfFinOrder (u.val : Eˣ) :=
      (SUnits E (W.T : Set Nat.Primes)).subtype_injective.isOfFinOrder_iff.mpr hu'
    have hS : u.val ∈ SUnits E (W.S : Set Nat.Primes) := torsion_SUnits hval _
    exact lift u (mem_sup_left (mem_sup_right hu)) hS
  · exact lift _ (mem_sup_right (mem_zpowers _)) (exceptional_SUnits hp)

/-- Dimension identity and ray class detecting a root tuple. -/
structure Optimal : Prop where
  balance (d : ℕ) : W.ray.index = p.val ^ d →
    d + nP E W.S + Nat.card (InfinitePlace E) = nP E W.Q + 1 + delta p
  avoids (he : p.val = 2) (x : Idele E) :
    x ∈ level ∅ → rootTuple W.Q x → x ∉ W.ray

lemma optimal_of_captured {ρ : Res p} (hs : SieveProperty ρ E)
    (hp : p ∈ W.S) (h : Captured E (W.sub hp) W.Q) :
    W.Optimal := by
  constructor
  · intro d hd
    have : Finite (places E (W.T : Set Nat.Primes)) := places_finite W.T.finite_toSet
    have hi := relIndex_mul_index
      (show core p (SUnits E W.T) ≤ targetUnits (W.sub hp) from le_sup_left)
    rw [target_relative hs, core_index, ← W.constraint_eq hp h] at hi
    let r := Module.finrank ℤ (Additive (SUnits E W.T))
    have eq : delta p + (nP E (W.T \ W.S) + nP E W.Q) = r + d := by
      apply (pow_right_strictMono₀ p.prop.one_lt).injective
      dsimp only
      rw [pow_add, ← W.count, hd, ← mul_assoc, hi, ← pow_add]
    have hr : r + 1 = Nat.card (InfinitePlace E) + nP E W.T := by
      unfold r
      rw [SUnits.rank, card_places _ _ W.T.finite_toSet, card_finitePlaces]; rfl
    have hP : nP E (W.T \ W.S) + nP E W.S = nP E W.T :=
      Finset.sum_sdiff W.sub
    omega
  · intro he x hx hr hx'
    obtain ⟨y, ⟨hy, hR⟩, _, ⟨u, rfl⟩, hu⟩ := mem_sup.mp hx'
    change y ∈ restricted E W.T at hR
    have hu' : u ∈ SUnits E W.T :=
      (diag_mem_restricted ..).mp ((mul_mem_cancel_left hR).mp
        (hu.symm ▸ level_mono (Set.empty_subset _) hx))
    apply h.avoids he (⟨u, hu'⟩ : SUnits E W.T)⁻¹ x hr
    rw [← hu, Subgroup.coe_inv, map_inv, mul_comm y, inv_mul_cancel_left]
    exact W.signal_localPower hy

end Window

lemma enforce_disjoint (ρ : Res p) (T : Finset Nat.Primes) :
    ∀ᶠ Q in Enforce ρ, Disjoint Q T :=
  (enforce_of_cofinite ρ T.finite_toSet.eventually_cofinite_notMem).mono
    fun _ h ↦ Finset.disjoint_left.mpr (fun _ hq => h _ hq)

lemma enforce_optimal {ρ : Res p} (hs : SieveProperty ρ E) {S : Finset Nat.Primes} (hp : p ∈ S) :
    ∀ᶠ Q in Enforce ρ, ∃ W : Window p E, W.S = S ∧ W.Q = Q ∧ W.Optimal := by
  obtain ⟨T, hST, hT⟩ := ((eventually_ge_atTop S).and (eventually_clears (K := E))).exists
  filter_upwards [enforce_captured hs (hST hp), enforce_disjoint ρ T, enforce_split ρ]
    with Q hc hd hq
  exact ⟨⟨S, Q, T, hST, hd, hq, hT, hs.imaginary⟩, rfl, rfl,
    Window.optimal_of_captured _ hs hp hc⟩

end OAI.NumberTheory.Transcendence.Modularity.Def.Selmer
