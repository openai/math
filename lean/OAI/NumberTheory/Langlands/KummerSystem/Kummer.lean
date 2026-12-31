module

public import OAI.ArithmeticGeometry.Langlands.Cyclo
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# Kummer cocycles for absolute Galois groups

Given systems of p-power roots `u` of an element, and primitive roots of unity `z`,
form the Kummer cocycle.
-/

noncomputable section

set_option autoImplicit false

public section

namespace OAI.NumberTheory.Langlands

open Topology Filter

structure KummerSystem (K : Type) [Field K] (p : ℕ) where
  x : K
  ne_zero : x ≠ 0
  u : ℕ → AlgClosure K
  val : u 0 = algebraMap K _ x
  compat (n : ℕ) : u (n+1) ^ p = u n
  z : ℕ → AlgClosure K
  primitive (n : ℕ) : IsPrimitiveRoot (z n) (p ^ n)
  compat_z (n : ℕ) : z (n+1) ^ p = z n

namespace KummerSystem

open ArithmeticGeometry.Langlands

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] (s : KummerSystem K p)

private theorem roots (x : AlgClosure K) :
    ∃ u : ℕ → AlgClosure K, u 0 = x ∧ ∀ n, u (n+1) ^ p = u n := by
  choose f hf using fun y : AlgClosure K =>
    IsAlgClosed.exists_pow_nat_eq y (Fact.out (p := p.Prime)).pos
  exact ⟨Nat.rec x (fun _ => f), rfl, fun n => hf _⟩

theorem exists_system [CharZero K] (x : K) (hx : x ≠ 0) :
    ∃ s : KummerSystem K p, s.x = x := by
  obtain ⟨u, hu0, hu⟩ := roots (p := p) (algebraMap K (AlgClosure K) x)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgClosure K) p
  obtain ⟨v, v0, hv⟩ := roots (p := p) ζ
  let z : ℕ → AlgClosure K
    | 0 => 1
    | n+1 => v n
  refine ⟨⟨x, hx, u, hu0, hu, z, ?_, ?_⟩, rfl⟩
  · rintro (_|n)
    · rw [pow_zero]; exact IsPrimitiveRoot.one
    change IsPrimitiveRoot (v n) _
    have hv' : v n ^ p ^ n = ζ := by
      induction n with
      | zero => simpa using v0
      | succ n ih => rw [pow_succ', pow_mul, hv, ih]
    have hord : orderOf (v n) = p ^ (n+1) := by
      apply orderOf_eq_prime_pow
      · rw [hv']
        exact hζ.ne_one (Fact.out (p := p.Prime)).one_lt
      · rw [pow_succ, pow_mul, hv', hζ.pow_eq_one]
    rw [← hord]; exact IsPrimitiveRoot.orderOf _
  · rintro (_|n)
    · change v 0 ^ p = 1; rw [v0, hζ.pow_eq_one]
    · exact hv n

omit [Fact p.Prime] in
lemma pow_u (n : ℕ) : s.u n ^ p ^ n = algebraMap K _ s.x := by
  induction n with
  | zero => simpa using s.val
  | succ n ih => rw [pow_succ', pow_mul, compat, ih]

lemma u_ne (n : ℕ) : s.u n ≠ 0 := by
  intro h
  have h' := s.pow_u n
  rw [h, zero_pow (NeZero.ne _)] at h'
  exact (map_ne_zero _).mpr s.ne_zero h'.symm

/-- Exponentiate in the Tate module using the chosen coordinates. -/
@[expose] def ζ (a : ℤ_[p]) (n : ℕ) : AlgClosure K :=
  s.z n ^ (a.toZModPow n).val

lemma ζ_ne (a : ℤ_[p]) (n : ℕ) : s.ζ a n ≠ 0 :=
  pow_ne_zero _ ((s.primitive n).ne_zero (NeZero.ne _))

lemma ζ_pow (a : ℤ_[p]) (n : ℕ) : s.ζ a n ^ p ^ n = 1 := by
  rw [ζ, pow_right_comm, (s.primitive n).pow_eq_one, one_pow]

lemma ζ_zero (n : ℕ) : s.ζ 0 n = 1 := by simp [ζ]

lemma ζ_natCast (m n : ℕ) : s.ζ (m : ℤ_[p]) n = s.z n ^ m := by
  rw [ζ, map_natCast, ZMod.val_natCast, (s.primitive n).eq_orderOf, pow_mod_orderOf]

omit [Fact p.Prime] in
private lemma mod_pow (n m : ℕ) : s.z n ^ (m % p ^ n) = s.z n ^ m := by
  rw [(s.primitive n).eq_orderOf, pow_mod_orderOf]

lemma ζ_add (a b : ℤ_[p]) (n : ℕ) : s.ζ (a + b) n = s.ζ a n * s.ζ b n := by
  rw [ζ, ζ, ζ, map_add, ZMod.val_add, ← pow_add]
  exact mod_pow s _ _

lemma ζ_mul_natCast (a : ℤ_[p]) (m n : ℕ) : s.ζ (a * m) n = s.ζ a n ^ m := by
  induction m with
  | zero => simp [ζ_zero]
  | succ m ih => rw [Nat.cast_succ, mul_add, mul_one, ζ_add, ih, pow_succ]

lemma act_ζ [CharZero K] (g : AbsGal K) (a : ℤ_[p]) (n : ℕ) :
    g (s.ζ a n) = s.ζ ((cyclo K p g).val * a) n := by
  rw [ζ, map_pow, cyclo_spec p g _ (s.primitive n).pow_eq_one, ζ,
    map_mul, ZMod.val_mul, mod_pow, pow_mul]

lemma compat_ζ (a : ℤ_[p]) (n : ℕ) : s.ζ a (n+1) ^ p = s.ζ a n := by
  rw [ζ, pow_right_comm, compat_z, ζ, ← a.cast_toZModPow n (n+1) (by omega),
    ZMod.cast_eq_val, ZMod.val_natCast, mod_pow]

lemma ζ_injective : Function.Injective s.ζ := by
  intro a b h
  apply PadicInt.ext_of_toZModPow.mp
  exact fun n => ZMod.val_injective _ <|
    (s.primitive n).pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (congrFun h n)

lemma ζ_eq_iff (n : ℕ) (a b : ℤ_[p]) :
    s.ζ a n = s.ζ b n ↔ dist a b ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow,
    ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero]
  constructor
  · exact fun h => ZMod.val_injective _ <|
      (s.primitive n).pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h
  · intro h; rw [ζ, ζ, h]

private lemma exists_c (g : AbsGal K) :
    ∃ a, ∀ n, g (s.u n) = s.ζ a n * s.u n := by
  let t (n : ℕ) := {a | g (s.u n) = s.ζ a n * s.u n}
  have hne (n : ℕ) : (t n).Nonempty := by
    have : (g (s.u n) / s.u n) ^ p ^ n = 1 := by
      rw [div_pow, ← map_pow, pow_u, g.commutes, div_self ((map_ne_zero _).mpr s.ne_zero)]
    obtain ⟨i, _, hi⟩ := (s.primitive n).eq_pow_of_pow_eq_one this
    refine ⟨(i : ℤ_[p]), ?_⟩
    show g _ = _
    rw [ζ_natCast, hi, div_mul_cancel₀ _ (s.u_ne n)]
  have hcl (n : ℕ) : IsClosed (t n) := by
    obtain ⟨a, ha : g _ = _⟩ := hne n
    have : t n = Metric.closedBall a ((p : ℝ) ^ (-(n : ℤ))) := by
      ext b
      simp only [t, Set.mem_ofPred_eq, ha, mul_left_inj' (s.u_ne n), Metric.mem_closedBall]
      rw [eq_comm, ζ_eq_iff]
    rw [this]; exact Metric.isClosed_closedBall
  have hsub (n : ℕ) : t (n+1) ⊆ t n := by
    rintro a (h : g _ = _)
    change g (s.u n) = _
    rw [← s.compat n, map_pow, h, mul_pow, compat_ζ]
  obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    t hsub hne (hcl 0).isCompact hcl
  exact ⟨a, Set.mem_iInter.mp ha⟩

/-- The Kummer cocycle in these coordinates. -/
def c (g : AbsGal K) : ℤ_[p] := (s.exists_c g).choose

lemma spec (g : AbsGal K) (n : ℕ) : g (s.u n) = s.ζ (s.c g) n * s.u n :=
  (s.exists_c g).choose_spec n

lemma unique (g : AbsGal K) (a : ℤ_[p]) (h : ∀ n, g (s.u n) = s.ζ a n * s.u n) :
    s.c g = a := by
  apply s.ζ_injective
  exact funext fun n => mul_right_cancel₀ (s.u_ne n) ((s.spec g n).symm.trans (h n))

lemma mul [CharZero K] (g h : AbsGal K) :
    s.c (g * h) = s.c g + (cyclo K p g).val * s.c h := by
  refine s.unique _ _ fun n => ?_
  change g (h (s.u n)) = _
  rw [spec, map_mul, act_ζ, spec, ζ_add]
  ac_rfl

lemma continuous : Continuous s.c := by
  refine continuous_iff_continuousAt.mpr fun g => Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out (p := p.Prime)).one_lt
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp)
  rw [inv_pow, ← zpow_natCast, ← zpow_neg] at hn
  have ht : Tendsto (g⁻¹ * ·) (𝓝 g) (𝓝 1) := by
    simpa using (show Tendsto (fun h => h) (𝓝 g) (𝓝 g) from tendsto_id).const_mul g⁻¹
  have ho := stabilizer_isOpen_of_isIntegral (K := K) (s.u n)
  filter_upwards [ht (ho.mem_nhds (Subgroup.one_mem _))] with h hh
  refine lt_of_le_of_lt ((s.ζ_eq_iff _ _ _).mp (mul_right_cancel₀ (s.u_ne n) ?_)) hn
  rw [← spec, ← spec]
  change g.symm (h (s.u n)) = _ at hh
  rw [← g.apply_symm_apply (h (s.u n)), hh]

end KummerSystem
end OAI.NumberTheory.Langlands
