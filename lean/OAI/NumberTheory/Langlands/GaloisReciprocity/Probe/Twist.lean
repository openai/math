module

public import Mathlib.Topology.Algebra.Group.Units

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.TwistAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Refinement
public import OAI.ArithmeticGeometry.Langlands.Sen.CycloUpperAPI
import OAI.NumberTheory.Langlands.PadicIndices
import OAI.NumberTheory.Langlands.CycloFrob
import OAI.ArithmeticGeometry.Langlands.CycloRes
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# Twists with exact last upper break

Single-prime twists via cyclotomy; square before testing to ensure even,
using conductor cutoffs ≥3 so that squaring works uniformly even at 2.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

open ArithmeticGeometry.Langlands
open Filter Set

private lemma sep {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (U : OpenSubgroup G) (g : G) (h : g ∉ U) :
    ∃ χ : G →* ℂ, IsLocallyConstant χ ∧ (∀ a, ‖χ a‖ = 1) ∧
      (∀ a ∈ U, χ a = 1) ∧ χ g ≠ 1 := by
  let f := QuotientGroup.mk' U.toSubgroup
  obtain ⟨ψ, hψ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity _ ℂ
    (show f g ≠ 1 from mt (QuotientGroup.eq_one_iff _).mp h)
  let χ := (Units.coeHom ℂ).comp ψ
  refine ⟨χ.comp f, (IsLocallyConstant.of_discrete χ).comp_continuous QuotientGroup.continuous_mk,
    fun a => (χ.isOfFinOrder (isOfFinOrder_of_finite (f a))).norm_eq_one, ?_,
    fun e => hψ (Units.ext e)⟩
  intro a ha
  rw [MonoidHom.comp_apply, show f a = 1 from (QuotientGroup.eq_one_iff _).mpr ha, map_one]

variable {p : ℕ} [Fact p.Prime]

private def ball {r : ℝ} (hr : 0 < r) : OpenSubgroup ℤ_[p]ˣ where
  carrier := {u | ‖(u : ℤ_[p]) - 1‖ < r}
  one_mem' := by simpa
  mul_mem' := by
    intro a b ha hb
    change ‖(a : ℤ_[p]) * b - 1‖ < _
    rw [show (a : ℤ_[p]) * b - 1 = a.val * (b.val - 1) + (a.val - 1) by ring]
    apply lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
    rw [norm_mul, PadicInt.norm_units, one_mul]
    exact max_lt hb ha
  inv_mem' := by
    intro a ha
    change ‖a⁻¹.val - 1‖ < _
    rw [← one_mul ‖_ - _‖, ← PadicInt.norm_units a, ← norm_mul, mul_sub,
      Units.mul_inv, mul_one, norm_sub_rev]
    exact ha
  isOpen' := isOpen_lt ((Units.continuous_val.sub continuous_const).norm) continuous_const

private lemma mem_ball {r : ℝ} (hr : 0 < r) (u : ℤ_[p]ˣ) :
    u ∈ ball hr ↔ ‖(u.val : ℚ_[p]) - 1‖ < r :=
  Iff.rfl

private lemma sep_even (u : ℤ_[p]ˣ) {d : ℝ}
    (hu : ‖(u.val : ℚ_[p]) - 1‖ = d) (hd : 0 < d) (hd' : d < ‖(2 : ℚ_[p])‖) :
    ∃ χ : ℤ_[p]ˣ →* ℂ, IsLocallyConstant χ ∧ (∀ v, ‖χ v‖ = 1) ∧ χ u ≠ 1 ∧
      (∀ v, v * v = 1 → χ v = 1) ∧
      (∀ v : ℤ_[p]ˣ, ‖(v.val : ℚ_[p]) - 1‖ < d → χ v = 1) := by
  have h2 := hd.trans hd'
  have h := mul_pos hd h2
  have hb (v : ℤ_[p]ˣ) (hv : ‖(v.val : ℚ_[p]) - 1‖ ≤ d) :
      v^2 ∈ ball h ↔ ‖(v.val : ℚ_[p]) - 1‖ < d := by
    set x : ℚ_[p] := (v.val : ℚ_[p])
    have he : ‖x + 1‖ = ‖(2 : ℚ_[p])‖ := by
      apply Padic.norm_eq_of_norm_sub_lt_right
      rw [show x+1-2=x-1 by ring]
      exact hv.trans_lt hd'
    rw [mem_ball]
    change ‖x^2 - 1‖ < _ ↔ _
    rw [show x^2 - 1 = (x-1)*(x+1) by ring, norm_mul, he, mul_lt_mul_iff_left₀ h2]
  obtain ⟨χ, hl, hn, hk, hu⟩ := sep _ _
    (mt (hb u hu.le).mp (not_lt.mpr hu.ge))
  exact ⟨χ.comp (powMonoidHom 2), hl.comp_continuous (continuous_pow 2),
    fun _ => hn _, hu, fun v hv => by change χ (v^2) = _; rw [sq, hv, map_one],
    fun v hv => hk _ ((hb v hv.le).mpr hv)⟩

private lemma norm_two_ge : (p : ℝ)⁻¹ ≤ ‖(2 : ℚ_[p])‖ := by
  have hp : p.Prime := Fact.out
  obtain rfl | h := eq_or_ne p 2
  · exact le_of_eq (by simpa using (Padic.norm_p (p := 2)).symm)
  have he : ‖(2 : ℚ_[p])‖ = 1 := by
    simpa using Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes hp Nat.prime_two).mpr h)
  rw [he]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_lt.le)

private def UpperImage : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (r : ℝ) (x : ℚ_[p]),
    (∃ g ∈ AbsGal.upper ℚ_[p] r, cycloQ ℚ_[p] p g = x) ↔
      ‖x‖ = 1 ∧ ‖x - 1‖ ≤ ((p : ℝ)^⌈r⌉₊)⁻¹

private def AwayUnram : Prop :=
  ∀ p q : Nat.Primes, q ≠ p → ∀ w ∈ AbsGal.inertia ℚ_[q.val], cyclo ℚ_[q.val] p.val w = 1

private lemma single (hi : UpperImage) (ha : AwayUnram) (P : Nat.Primes)
    (c : ℕ) (hc : 3 ≤ c) :
    ∃ ψ, Twist (fun q => if q = P then c else 0) ψ := by
  have hp : (1 : ℝ) < P.val := by exact_mod_cast P.prop.one_lt
  let k := c - 1
  have hk : 1 < k := by omega
  have he : (c : ℝ) - 1 = k := by
    dsimp [k]; rw [Nat.cast_sub (by omega), Nat.cast_one]
  let d := ((P.val : ℝ)^k)⁻¹
  have hd : 0 < d := by unfold d; positivity
  have hd' : d < (P.val : ℝ)⁻¹ := by
    unfold d
    apply inv_strictAnti₀ (by positivity)
    simpa using pow_lt_pow_right₀ hp hk
  let x : ℚ_[P.val] := 1 + (P.val : ℚ_[P.val])^k
  have hx : ‖x - 1‖ = d := by simp [x, d]
  have hu : ‖x‖ = ‖(1 : ℚ_[P.val])‖ := by
    apply Padic.norm_eq_of_norm_sub_lt_right
    rw [hx, norm_one]
    exact hd'.trans_le (inv_le_one_of_one_le₀ hp.le)
  obtain ⟨g, hg, hge⟩ := (hi P.val ((c : ℝ) - 1) x).mpr
    ⟨hu.trans (norm_one), by rw [hx, he, Nat.ceil_natCast]⟩
  obtain ⟨χ, hl, hn, hχ, hev, hker⟩ := sep_even (cyclo ℚ_[P.val] P.val g)
    (show ‖cycloQ ℚ_[P.val] P.val g - 1‖ = d by rw [hge, hx]) hd
    (hd'.trans_le norm_two_ge)
  have kplus : cutoff P c ≤ (χ.comp (cyclo ℚ_[P.val] P.val).toMonoidHom).ker := by
    refine AbsGal.upperPlus_le _ (isClosed_eq
      (hl.continuous.comp (cyclo ℚ_[P.val] P.val).continuous) continuous_const) ?_
    intro r hr w hw
    refine hker _ (((hi P.val r _).mp ⟨w, hw, rfl⟩).2.trans_lt ?_)
    unfold d
    rw [he] at hr
    exact inv_strictAnti₀ (by positivity) (pow_lt_pow_right₀ hp (Nat.lt_ceil.mpr hr))
  refine ⟨χ.comp (cyclo ℚ P.val).toMonoidHom,
    hl.comp_continuous (cyclo ℚ P.val).continuous, fun _ => hn _,
    fun {g} h => hev _ (by rw [← map_mul, h, map_one]), ?_, ?_⟩
  · intro q α w hw
    change χ (cyclo ℚ P.val (α.galMap w)) = _
    simp only [cyclo_galMap]
    by_cases h : q = P
    · subst q
      rw [ite_eq_left rfl] at hw
      exact kplus hw
    · rw [ha P q h w (cutoff_le q _ hw), map_one]
  · intro q h
    have heq : q = P := by_contra fun h' => h (ite_eq_right h')
    subst q
    refine ⟨ClosureHom.of (algebraMap _ _), g, by rw [ite_eq_left rfl]; exact hg, ?_⟩
    change χ (cyclo ℚ P.val (_)) ≠ 1
    simpa only [cyclo_galMap]

private lemma twist_of (hi : UpperImage) (ha : AwayUnram) : TwistAPI := by
  constructor
  intro C h
  let s := Function.support C
  let := Set.Finite.fintype (show s.Finite from h.sparse)
  choose ψ hψ using fun i : s => single hi ha i (C i) (h.high _ i.property)
  refine ⟨∏ i, ψ i, ?_, fun g => ?_, fun hg => ?_, ?_, ?_⟩
  · exact Finset.prod_induction ψ (fun f : AbsGal ℚ →* ℂ => IsLocallyConstant f)
      (fun _ _ h h' => h.mul h') (.const _) fun i _ => (hψ i).lc
  · rw [MonoidHom.finsetProd_apply, norm_prod]
    exact Finset.prod_eq_one fun i _ => (hψ i).norm g
  · rw [MonoidHom.finsetProd_apply]
    exact Finset.prod_eq_one fun i _ => (hψ i).even hg
  · intro q α w hw
    rw [MonoidHom.finsetProd_apply]
    apply Finset.prod_eq_one
    intro i _
    apply (hψ i).unram
    by_cases hq : q = i.val
    · subst q; rwa [ite_eq_left rfl]
    · rw [ite_eq_right hq, cutoff_zero]
      exact cutoff_le q _ hw
  · intro q hq
    let i : s := ⟨q, hq⟩
    have e := (hψ i).primitive q
    rw [ite_eq_left (show q = i.val from rfl)] at e
    obtain ⟨α, w, hw, hn⟩ := e hq
    refine ⟨α, w, hw, ?_⟩
    rw [MonoidHom.finsetProd_apply, Fintype.prod_eq_single i]
    · exact hn
    · intro j hj
      apply (hψ j).unram
      rw [ite_eq_right (show q ≠ j.val from fun e => hj (Subtype.ext e.symm)), cutoff_zero]
      exact AbsGal.upper_le_inertia _ _ hw

private def AwayValues : Prop :=
  ∀ p q : Nat.Primes, q ≠ p → ∀ j w, Deg q j w →
    cycloQ ℚ_[q.val] p.val w = ((q.val : ℚ_[p.val])^j)⁻¹

private lemma AwayValues.unram (h : AwayValues) : AwayUnram := by
  intro p q hp w hw
  have e := h p q hp 0 w (deg_zero.mpr hw)
  rw [pow_zero, inv_one] at e
  exact Units.ext (Subtype.ext e)

private lemma tiny {F : Type} [NormedField F] (x : ℕ → F) (hx : Function.Injective x)
    (hn : ∀ i, x i ≠ 0) (k : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ i ≤ k, ∀ j ≤ k, (‖(x i)⁻¹ * x j - 1‖ < r ↔ i = j) := by
  let s := (Function.uncurry fun i j => (x i)⁻¹ * x j) '' (Iic k ×ˢ Iic k)
  have hs : s.Finite := ((finite_Iic _).prod (finite_Iic _)).image _
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.mp (hs.sdiff (t := {1})).isClosed.isOpen_compl 1 (by simp)
  refine ⟨r, hr, fun i hi j hj => ⟨fun hlt => ?_, ?_⟩⟩
  · have hm : (x i)⁻¹*x j ∈ s := ⟨(i,j), ⟨hi, hj⟩, rfl⟩
    have he : (x i)⁻¹*x j = 1 := by_contra fun e =>
      h (show _ ∈ Metric.ball 1 r by rwa [Metric.mem_ball, dist_eq_norm]) ⟨hm, e⟩
    exact hx ((inv_mul_eq_one₀ (hn _)).mp he)
  · rintro rfl; simpa [hn]

private lemma gate_of (h : AwayValues) : GateAPI := by
  constructor
  intro q k
  obtain ⟨p, hp⟩ := exists_ne q
  let x (i : ℕ) := ((q.val : ℚ_[p.val])^i)⁻¹
  have hn (i) : x i ≠ 0 := inv_ne_zero (pow_ne_zero _ (by exact_mod_cast q.prop.ne_zero))
  have hx : Function.Injective x := by
    intro i j hij
    have : q.val^i = q.val^j := by exact_mod_cast inv_injective hij
    exact (pow_right_strictMono₀ q.prop.one_lt).injective this
  obtain ⟨r, hr, hsep⟩ := tiny x hx hn k
  have hzero j (hj : j ≤ k) : ‖x j - 1‖ < r ↔ j = 0 := by
    simpa [x, eq_comm] using hsep 0 (Nat.zero_le k) j hj
  let χ := cyclo ℚ p.val
  let N := (ball hr).comap χ.toMonoidHom χ.continuous
  have hN g : g ∈ N ↔ ‖cycloQ ℚ p.val g - 1‖ < r := Iff.rfl
  have hχ (α : ClosureHom ℚ ℚ_[q.val]) {j w} (hw : Deg q j w) :
      cycloQ ℚ p.val (α.galMap w) = x j := by
    rw [cycloQ_galMap]; exact h _ _ hp.symm j w hw
  refine ⟨N, Subgroup.normal_comap _, ?_, ?_, ?_⟩
  · intro α i w hw hi
    rw [hN, hχ α hw]; exact hzero i hi
  · intro α β i j w v hw hv hij
    have he : cycloQ ℚ p.val (α.galMap w)⁻¹ = (x i)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← hχ α hw, ← map_mul, inv_mul_cancel, map_one]
    rw [hN, map_mul, he, hχ β hv]
    exact hsep i (by omega) j (by omega)
  · intro α β i j w v hw hv hij
    rw [hN, map_mul, hχ α hw, hχ β hv,
      show x i * x j = x (i+j) by simp [x, pow_add, mul_comm]]
    exact hzero _ hij

private lemma away : AwayValues := by
  intro p q h j w hw
  rw [cycloQ_of_degree _ (-(j : ℤ))]
  · simp
  · apply Multiplicative.toAdd.injective; simpa [Deg] using hw
  · simpa using show q.val ≠ p.val from fun e => h (Subtype.ext e)

public instance [Sen.CycloUpperAPI] : TwistAPI :=
  twist_of Sen.CycloUpperAPI.mem away.unram

public instance : GateAPI := gate_of away

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
