module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Pin
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Comparing horizontal places with analytic places

Suppose v and w lie above the same geometric base point. If x
is integral at all SG-conjugates of w, the orbit polynomial shows
it is integral at v. By taking inverses this bounds the open
unit ball of v by the union of the conjugate open balls for w.
But the balls are rational vector spaces; on a fixed level there
are only finitely many conjugates. Thus one conjugate of w
refines v (its closed ball is contained in that of v).

Apply to give a description of places, also one suitable to
arbitrary value groups and smaller constant fields.

See `Pin` for the base case.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open FieldChart Auto
open scoped NNReal

variable {a b : AbsoluteValue X ℝ}

namespace XPlace

lemma trivial_le (h : XPlace a) (c : ℂ) : a (constX c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  exact (h.trivial _ hc).le

def val (h : XPlace a) : Valuation X ℝ≥0 where
  toFun x := ⟨_, a.nonneg x⟩
  map_zero' := Subtype.ext (map_zero a)
  map_one' := Subtype.ext (map_one a)
  map_mul' _ _ := Subtype.ext (map_mul a _ _)
  map_add_le_max' _ _ := h.nonarch _ _

lemma flat (h : XPlace a) (K : Subfield ℂ) : Flat K h.val :=
  fun c _ => h.trivial_le c

lemma change_vars (h : XPlace a) (f : X →+* X) (hf : Function.Surjective f)
    (hc : ∀ c, ∃ d, f (constX c) = constX d) :
    XPlace (a.comp f.injective) where
  nonarch x y := by
    change a (f (x+y)) ≤ _
    rw [map_add]
    exact h.nonarch _ _
  trivial c hn := by
    change a (f (constX c)) = 1
    obtain ⟨d,e⟩ := hc c
    rw [e]
    apply h.trivial
    rw [← map_ne_zero constX, ← e, map_ne_zero, map_ne_zero]
    exact hn
  nontriv := by
    obtain ⟨x,hx⟩ := h.nontriv
    obtain ⟨y,rfl⟩ := hf x
    exact ⟨y,hx⟩

lemma rat (h : XPlace a) (g : QG) : XPlace (a.comp (ratAct g).injective) :=
  h.change_vars _ (fun x =>
    ⟨ratAct g⁻¹ x, by rw [← ratAct_mul, mul_inv_cancel, ratAct_one]⟩)
    (fun c => ⟨c, ratAct_const ..⟩)

end XPlace

namespace FieldChart
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic

/-- A special-linear translate. -/
def turn (a : AbsoluteValue X ℝ) (γ : SG) : AbsoluteValue X ℝ :=
  a.comp (sgAct γ).injective

lemma turn_apply (a : AbsoluteValue X ℝ) (γ) (x) : turn a γ x = a (sgAct γ x) := rfl

lemma turn_place (h : XPlace a) (γ) : XPlace (turn a γ) := h.rat _

lemma turn_one (a : AbsoluteValue X ℝ) : turn a 1 = a :=
  DFunLike.ext _ _ fun x => by rw [turn_apply, sgAct_one]

lemma turn_mul (a : AbsoluteValue X ℝ) (γ δ) :
    turn a (γ*δ) = turn (turn a γ) δ :=
  DFunLike.ext _ _ fun x => by rw [turn_apply, sgAct_mul, turn_apply, turn_apply]

lemma turn_one_full {x} (hx : x ∈ full 1) (a : AbsoluteValue X ℝ) (γ) :
    turn a γ x = a x := by rw [turn_apply, full_one_iff.mp hx γ]

lemma cusp_turn (a : AbsoluteValue X ℝ) (γ) : Cusp (turn a γ) ↔ Cusp a := by
  rw [Cusp, turn_one_full jX_full, Cusp]

/-- Agreement on a subfield, as places. -/
def Agree (L : Subfield X) (a b : AbsoluteValue X ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ L → (a x ≤ 1 ↔ b x ≤ 1)

namespace Agree
variable {L : Subfield X} {x : X}

lemma refl : Agree L a a := fun _ _ => .rfl

lemma symm (h : Agree L a b) : Agree L b a := fun _ hx => (h hx).symm

lemma trans {c} (h : Agree L a b) (h' : Agree L b c) : Agree L a c :=
  fun _ hx => (h hx).trans (h' hx)

lemma mono {M} (h : Agree L a b) (e : M ≤ L) : Agree M a b :=
  fun _ hx => h (e hx)

lemma ball_iff : closedUnit L a = closedUnit L b ↔ Agree L a b := by
  constructor
  · intro e x hx
    have h : x ∈ closedUnit L a ↔ x ∈ closedUnit L b := e ▸ Iff.rfl
    simpa [closedUnit, hx] using h
  · intro h
    ext x
    exact and_congr_right (fun hx => h hx)

lemma ge (h : Agree L a b) (hx : x ∈ L) : 1 ≤ a x ↔ 1 ≤ b x := by
  by_cases hn : x = 0
  · rw [hn, map_zero, map_zero]
  have hi := h (inv_mem hx)
  rwa [map_inv₀, map_inv₀, inv_le_one₀ (a.pos hn), inv_le_one₀ (b.pos hn)] at hi

lemma lt (h : Agree L a b) (hx : x ∈ L) : a x < 1 ↔ b x < 1 := by
  rw [← not_le, ← not_le, h.ge hx]

lemma unit (h : Agree L a b) (hx : x ∈ L) : a x = 1 ↔ b x = 1 := by
  rw [le_antisymm_iff, h hx, h.ge hx, ← le_antisymm_iff]

lemma eq {y : X} (h : Agree L a b) (hx : x ∈ L) (hy : y ∈ L) :
    a x = a y ↔ b x = b y := by
  by_cases hn : y = 0
  · rw [hn, map_zero, map_zero, AbsoluteValue.eq_zero, AbsoluteValue.eq_zero]
  have hd := h.unit (div_mem hx hy)
  rwa [map_div₀, map_div₀, div_eq_one_iff_eq (a.pos hn).ne',
    div_eq_one_iff_eq (b.pos hn).ne'] at hd

lemma cusp {n : ℕ} (h : Agree (full n) a b) : Cusp a ↔ Cusp b := by
  rw [Cusp, Cusp, ← not_le, ← not_le, h (full_mono (one_dvd n) jX_full)]

lemma of_imp (h : ∀ x ∈ L, a x ≤ 1 → b x ≤ 1)
    (h' : ∃ x ∈ L, 1 < b x) : Agree L a b := by
  obtain ⟨t,ht,hb⟩ := h'
  intro x hx
  refine ⟨h _ hx, fun hw => ?_⟩
  by_contra! e
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (a t) e
  have hp := pow_pos (one_pos.trans e) n
  have hx' := a.pos_iff.mp (one_pos.trans e)
  have h₁ := h _ (div_mem ht (pow_mem hx n)) (by
    rw [map_div₀, map_pow, div_le_one hp]
    exact hn.le)
  rw [map_div₀, map_pow, div_le_one (pow_pos (b.pos hx') n)] at h₁
  exact (not_le.mpr hb) (h₁.trans (pow_le_one₀ (b.nonneg _) hw))

end Agree

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation X Γ} {K : Subfield ℂ}

/-- Open unit ball in a subfield as a rational subspace. -/
def ballLin (h : Flat K v) (L : Subfield X) : Submodule ℚ X where
  carrier := {x | x ∈ L ∧ v x < 1}
  zero_mem' := ⟨zero_mem _, by simp⟩
  add_mem' hx hy := ⟨add_mem hx.1 hy.1, v.map_add_lt hx.2 hy.2⟩
  smul_mem' := by
    intro q x hx
    rw [Algebra.smul_def, eq_ratCast]
    refine ⟨mul_mem (SubfieldClass.ratCast_mem L q) hx.1, ?_⟩
    rw [map_mul, ← map_ratCast constX q]
    exact (mul_le_of_le_one_left zero_le (h _ (SubfieldClass.ratCast_mem K _))).trans_lt hx.2

lemma cover_one {ι : Type*} [Finite ι] (P : Submodule ℚ X) (Q : ι → Submodule ℚ X)
    (h : ∀ x ∈ P, ∃ i, x ∈ Q i) :
    ∃ i, P ≤ Q i := by
  by_contra! hc
  let p (i) := (Q i).comap P.subtype
  obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p (by
    intro i hi
    apply hc i
    intro x hx
    have : (⟨x,hx⟩ : P) ∈ p i := hi.symm ▸ Submodule.mem_top
    exact this)
  obtain ⟨i,hi⟩ := h x x.prop
  exact hx i hi

variable [Weighted] {N : ℕ} [NeZero N] {x : X}

lemma refine_pointwise (hK : HasRoots K N) (ha : XPlace a)
    (h : ∀ y ∈ fiber 1 K, a y ≤ 1 → v y ≤ 1)
    (hx : x ∈ fiber N K) (hv : v x < 1) :
    ∃ γ, turn a γ x < 1 := by
  by_contra! hc
  have hn : x ≠ 0 := (turn a 1).pos_iff.mp (one_pos.trans_le (hc 1))
  let w := ha.val
  have e (γ) : sgAct γ x⁻¹ ∈ w.integer := by
    change turn a γ x⁻¹ ≤ 1
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ (hc γ)
  have hi := val_le_of_root (monic_conjugates x⁻¹)
    (fun i => h _ (conjugates_fiber hK (inv_mem hx) i) (conjugates_mem _ e i))
    (eval_conjugates _)
  rw [map_inv₀, inv_le_one₀ (v.pos_iff.mpr hn)] at hi
  exact (not_le.mpr hv) hi

lemma refine_turn (hK : HasRoots K N) (hv : Flat K v) (ha : XPlace a)
    (h : ∀ y ∈ fiber 1 K, a y ≤ 1 → v y ≤ 1) :
    ∃ γ, ∀ x ∈ fiber N K, turn a γ x ≤ 1 → v x ≤ 1 := by
  obtain ⟨s,hs⟩ := finite_sg N
  obtain ⟨γ,hγ⟩ := cover_one (ballLin hv (fiber N K))
    (fun γ : s => ballLin ((turn_place ha γ).flat K) (fiber N K)) (by
      rintro x ⟨hx,hv⟩
      obtain ⟨δ,hd⟩ := refine_pointwise hK ha h hx hv
      obtain ⟨γ,hγ,he⟩ := hs δ
      rw [turn_apply, he x hx.1] at hd
      exact ⟨⟨γ,hγ⟩, hx, hd⟩)
  refine ⟨γ,fun x hx hle => ?_⟩
  by_contra! hc
  have hn := v.pos_iff.mp (one_pos.trans hc)
  have e : turn a γ x⁻¹ < 1 :=
    (hγ (show x⁻¹ ∈ ballLin hv (fiber N K) from
      ⟨inv_mem hx, by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hc⟩)).2
  rw [map_inv₀, inv_lt_one₀ ((turn a γ).pos hn)] at e
  exact (not_le.mpr e) hle

lemma flat_pin (hK : HasRoots K N) (hv : Flat K v)
    (hn : ∃ x ∈ fiber N K, 1 < v x) :
    ∃ z, AlgPoint K z ∧ v (pin z) < 1 := by
  obtain ⟨x,hx,he⟩ := hn
  obtain ⟨_,_,h⟩ := finite_pins Γ hK hx (v.pos_iff.mp (one_pos.trans he))
  obtain ⟨z,_,hz,hp⟩ := h v hv he.ne'
  exact ⟨z,hz,hp⟩

lemma refine_center (hK : HasRoots K N) (hv : Flat K v)
    {z} (hz : AlgPoint K z) (hp : v (pin z) < 1) :
    ∃ γ, ∀ x ∈ fiber N K, turn (anchor z) γ x ≤ 1 → v x ≤ 1 :=
  refine_turn hK hv (anchor_place z)
    fun _ hx => (pin_agree hv ((anchor_place z).flat K) hz hp (anchor_pin z) hx).mpr

lemma refine_XPlace (hK : HasRoots K N) (hv : Flat K v) :
    ∃ w, XPlace w ∧ ∀ x ∈ fiber N K, w x ≤ 1 → v x ≤ 1 := by
  by_cases hn : ∃ x ∈ fiber N K, 1 < v x
  · obtain ⟨z,hz,hp⟩ := flat_pin hK hv hn
    obtain ⟨γ,hγ⟩ := refine_center hK hv hz hp
    exact ⟨_, turn_place (anchor_place z) γ, hγ⟩
  exact ⟨_, far_place, fun x hx _ => not_lt.mp fun he => hn ⟨x,hx,he⟩⟩

omit [Weighted] [NeZero N] in
lemma fiber_top : fiber N ⊤ = full N := by rw [fiber, based_top, inf_top_eq]

omit [Weighted] in
lemma algPoint_top : ∀ z, AlgPoint ⊤ z
  | none => trivial
  | some _ => alg_of_mem trivial

lemma XPlace_pin (ha : XPlace a) : ∃ z, a (pin z) < 1 := by
  obtain ⟨x,hx⟩ := ha.nontriv
  obtain ⟨n,hn,hm⟩ := full_cover x
  have : NeZero n := ⟨hn.ne'⟩
  rw [← fiber_top] at hm
  obtain ⟨z,_,hz⟩ := flat_pin (HasRoots.top n) (ha.flat ⊤) ⟨x,hm,hx⟩
  exact ⟨z,hz⟩

lemma nontriv_full (ha : XPlace a) (m : ℕ) : ∃ x ∈ full m, 1 < a x := by
  obtain ⟨z,hz⟩ := XPlace_pin ha
  refine ⟨_, inv_mem (full_mono (one_dvd m) (pin_full z)), ?_⟩
  rwa [map_inv₀, one_lt_inv₀ (a.pos (pin_ne z))]

variable (N)

lemma agree_pin (ha : XPlace a) {z} (hz : a (pin z) < 1) :
    ∃ γ, Agree (full N) a (turn (anchor z) γ) := by
  obtain ⟨γ,h⟩ := refine_center (HasRoots.top N) (ha.flat _) (algPoint_top z) hz
  rw [fiber_top] at h
  exact ⟨γ,(Agree.of_imp h (nontriv_full ha N)).symm⟩

lemma agree_cusp (ha : XPlace a) (hc : Cusp a) :
    ∃ γ, Agree (full N) a (turn far γ) :=
  agree_pin N ha (z := none) (by rw [pin, map_inv₀]; exact inv_lt_one_of_one_lt₀ hc)

lemma agree_anchor (ha : XPlace a) :
    ∃ z γ, Agree (full N) a (turn (anchor z) γ) := by
  obtain ⟨z,hz⟩ := XPlace_pin ha
  exact ⟨z,agree_pin N ha hz⟩

lemma agree_spot (ha : XPlace a) (hc : ¬ Cusp a) :
    ∃ τ γ, Agree (full N) a (turn (spot τ) γ) := by
  obtain ⟨z,hz⟩ := XPlace_pin ha
  cases z with
  | none =>
    rw [pin, map_inv₀, inv_lt_one₀ (a.pos jX_ne)] at hz
    exact (hc hz).elim
  | some _ => exact ⟨_,agree_pin N ha hz⟩

lemma residue (ha : XPlace a) (hx : a x ≤ 1) :
    ∃ c, a (x - constX c) < 1 := by
  obtain ⟨n,hn,hm⟩ := full_cover x
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨z,γ,h⟩ := agree_anchor n ha
  have hx' := (h hm).mp hx
  rw [turn_apply] at hx'
  obtain ⟨c,hc⟩ := anchor_residue hx'
  refine ⟨c,(h.lt (sub_mem hm (constX_mem_full _ c))).mpr ?_⟩
  rwa [turn_apply, map_sub, sgAct, ratAct_const]

lemma finite_support (hn : x ≠ 0) :
    (closedUnit (full N) '' {w | XPlace w ∧ w x ≠ 1}).Finite := by
  obtain ⟨m,hm,hx⟩ := full_cover x
  have : NeZero m := ⟨hm.ne'⟩
  rw [← fiber_top] at hx
  obtain ⟨A,hA,h⟩ := finite_pins ℝ≥0 (HasRoots.top m) hx hn
  obtain ⟨s,hs⟩ := finite_sg N
  let f (p : Option ℂ × SG) := closedUnit (full N) (turn (anchor p.1) p.2)
  refine ((hA.prod s.finite_toSet).image f).subset ?_
  rintro _ ⟨w,⟨hw,hne⟩,rfl⟩
  obtain ⟨z,hz,_,hp⟩ := h hw.val (hw.flat _) (fun he => hne (congrArg NNReal.toReal he))
  obtain ⟨γ,ha⟩ := agree_pin N hw hp
  obtain ⟨δ,hδ,he⟩ := hs γ
  refine ⟨(z,δ), ⟨hz,hδ⟩, Agree.ball_iff.mpr (Agree.symm (ha.trans ?_))⟩
  intro y hy
  change anchor z (sgAct γ y) ≤ 1 ↔ anchor z (sgAct δ y) ≤ 1
  rw [he y hy]

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
