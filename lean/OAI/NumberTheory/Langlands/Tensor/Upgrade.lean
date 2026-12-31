module

public import OAI.NumberTheory.Langlands.Tensor.GaugeAPI
import OAI.NumberTheory.Langlands.Tensor.GaugeBasic
import OAI.NumberTheory.Langlands.Tensor.Sharp
import OAI.NumberTheory.Langlands.Tensor.Fold
import OAI.NumberTheory.Langlands.Tensor.Test.Relabel
import OAI.NumberTheory.Langlands.Tensor.Format.Map
import OAI.NumberTheory.Langlands.Tensor.TensorChange
import OAI.NumberTheory.Langlands.Tensor.Tariff.Charge

/-! # Upgrading additive gauges -/

namespace OAI.NumberTheory.Langlands.Tensor

namespace Price.Gauge

variable {X K : Type} [Field K] [Nonempty X]
variable {p : Price X K} {τ : Tariff K} {c : Finset X → ℝ} (hp : p.Gauge τ c)
  (hm : ∀ x y, p (x * y) = p x + p y)

section Finite
variable [Fintype X]

include hp hm in
theorem semiPrice : SemiPrice p (c Finset.univ) := by
  refine ⟨hp.zero, hp.unit, hm, ?_, fun x y => hp.of_restricts (.incl x y)⟩
  intro x y
  induction x using Test.ind with
  | @h α _ A t =>
  induction y using Test.ind with
  | @h β _ B u =>
  rw [Test.mk_add]
  have pl : Test.mk A t = Test.mk (A.coprod B) (Sum.elim t 0) := by
    apply Test.pad Sum.inl
    refine ⟨fun _ _ _ => Iff.rfl, fun _ => rfl, ?_⟩
    rintro (a | _) hn
    · exact (hn ⟨a,rfl⟩).elim
    · rfl
  have pr : Test.mk B u = Test.mk (A.coprod B) (Sum.elim 0 u) := by
    apply Test.pad Sum.inr
    refine ⟨fun _ _ _ => Iff.rfl, fun _ => rfl, ?_⟩
    rintro (_ | b) hn
    · rfl
    · exact (hn ⟨b,rfl⟩).elim
  have e : Sum.elim t u = Sum.elim t (0 : β → K) + Sum.elim (0 : α → K) u := by
    funext a; cases a <;> simp
  rw [pl, pr, e]
  exact hp.crude_eval Finset.univ_nonempty (fun _ h => (h (Finset.mem_univ _)).elim) _ _

open Word
variable {ι α : Type} [Fintype ι] [Finite α]

include hp hm in
/-- Upper bound group-wise, accounting for the fold cost. -/
theorem group_le {w : ℝ} (hw : p 2 = ↑(w * Real.log 2))
    (A : Format X α) (t : ι → α → K) {n : ℕ}
    (r : Counts ι n) [Fintype (Word.Group r)] :
    p.eval (A.pow n) (∑ a : Word.Group r, tpi (fun j => t (a.val j))) ≤
      weight (w + Nat.card X * τ.side) (fun i => p.eval A (t i)) r := by
  let b := Nat.card X * τ.side
  have sp := hp.semiPrice hm
  have hw0 := sp.width_nonneg hw
  have hw' : 0 ≤ w + b := add_nonneg hw0 (mul_nonneg (by positivity) τ.side_nonneg)
  refine (hp.fold_sum ..).trans ?_
  simp only [Format.pow, Test.mk_pi]
  rw [sp.group hw (fun i => Test.mk A (t i)) r]
  cases isEmpty_or_nonempty (Word.Group r)
  · rw [weight_empty, WithBot.bot_add]; exact bot_le
  · let a := Classical.arbitrary (Word.Group r)
    rw [weight_eq hw0 _ a, weight_eq hw' _ a, add_mul, WithBot.coe_add, add_assoc]
    exact le_rfl

include hp hm in
theorem sharp_fold {w : ℝ} (hw : p 2 = ↑(w * Real.log 2))
    (A : Format X α) (t : ι → α → K) :
    p.eval A (∑ i, t i) ≤
      soft (w + Nat.card X * τ.side) (fun i => p.eval A (t i)) := by
  classical
  let s : Finset X := Finset.univ
  have sp := hp.semiPrice hm
  have hw0 : 0 ≤ w + Nat.card X * τ.side :=
    add_nonneg (sp.width_nonneg hw) (mul_nonneg (by positivity) τ.side_nonneg)
  apply wb_le_of_sq ((2 * Nat.card ι : ℕ) * c s)
  intro k
  let n := k*k
  let u (a : Fin n → ι) := tpi (fun j => t (a j))
  have e : tpow (∑ i, t i) n = ∑ r : Counts ι n, ∑ a : Word.Group r, u a := by
    rw [Fintype.sum_fiberwise counts u]
    funext z
    simp only [tpow, tpi, finprod_eq_prod_of_fintype, Finset.sum_apply, u]
    exact Fintype.prod_sum (fun j i => t i (z j))
  have hon : (A.pow n).On s := fun _ h => (h (Finset.mem_univ _)).elim
  rw [eval, ← sp.pow, ← Test.mk_pow, e, ← mul_assoc, ← Nat.cast_mul]
  refine hp.crude_eval_sum Finset.univ_nonempty hon _ _ _ ?_ (fun r _ => ?_)
  · rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact card_counts ..
  · exact (hp.group_le hm hw A t r).trans (weight_le hw0 ..)

end Finite

section

omit [Nonempty X] in
private theorem along_e (p : Price X K) {Y : Type} (f : Y → X) (z : Test Y K) :
    p.along f z = p (Test.relabel f z) := by
  induction z using Test.ind
  rw [Test.relabel_mk]
  exact p.along_eval ..

include hp in
omit [Nonempty X] in
theorem along [DecidableEq X] {Y : Type} (f : Y → X) :
    (p.along f).Gauge τ (fun s => c (s.image f)) where
  matrix := by
    intro α β _ _ y M γ _ C t
    simp only [along_eval, Format.map_prod, Format.map_single]
    exact hp.matrix (f y) M (C.map f) t
  unit := by rw [along_e, map_one]; exact hp.unit
  crude := by
    intro α _ s hs A hA t u z
    simp only [along_e, map_mul, Test.relabel_mk]
    exact hp.crude _ (hs.image f) _ (hA.map f) ..

include hm in
omit [Nonempty X] in
theorem alongMul {Y : Type} (f : Y → X) (x y) :
    p.along f (x*y) = p.along f x + p.along f y := by
  simp only [along_e, map_mul, hm]


variable {s : Finset X}

omit [Nonempty X] in
theorem roundtrip (g : X → s) (hg : ∀ x ∈ s, (g x).val = x)
    {α} [Finite α] {A : Format X α} (hA : A.On s) (t : α → K) :
    (p.along (Subtype.val : s → X)).eval (A.map g) t = p.eval A t := by
  rw [along_eval, Format.map_map, Format.map_congr _ _ (g := id), Format.map_id]
  exact fun x hx => hg x (Format.on_iff.mp hA hx)

include hp in
theorem bit (hs : s.Nonempty) [Nonempty s] [DecidableEq X]
    (g : X → s) (hg : ∀ x ∈ s, (g x).val = x) (hu : ∀ y, y ∈ s.image g) :
    p.along (Subtype.val : s → X) 2 = ↑((p.width τ s + τ.side)*Real.log 2) := by
  let D := Format.diag (α := Bool) s hs
  let t := fun _ : Bool => (1 : K)
  have bit : Test.mk (D.map g) t = 2 := by
    rw [Format.map_diag, Test.mk_diag _ _ hu]
    simp
  rw [← bit]
  change (p.along _).eval ((Format.diag s hs).map g) t = _
  rw [roundtrip g hg (Format.on_diag hs)]
  have ne : p.eval D t ≠ ⊥ := hp.finite (mt Test.mk_eq_zero.mp
    (Function.ne_iff.mpr ⟨true, one_ne_zero⟩))
  rw [width, dite_eq_left hs, sub_add_cancel,
    div_mul_cancel₀ _ (Real.log_pos (show (1:ℝ)<2 by norm_num)).ne']
  change p.eval D t = ↑((p.eval D t).unbotD 0)
  obtain ⟨_,e⟩ := WithBot.ne_bot_iff_exists.mp ne
  rw [← e]; rfl

end

omit [Nonempty X] in
theorem section_exists [DecidableEq X] (s : Finset X) (hs : s.Nonempty) :
    ∃ g : X → s, (∀ x ∈ s, (g x).val = x) ∧ ∀ y, y ∈ s.image g := by
  refine ⟨fun x => if h : x ∈ s then ⟨x,h⟩ else hs.to_subtype.some, ?_, ?_⟩
  · intro x hx; simp only [dite_eq_left hx]
  · intro y
    exact Finset.mem_image.mpr ⟨y,y.property,dite_eq_left y.property⟩

include hp hm in
theorem toWeakLaw : p.WeakLaw τ where
  toMatrixLaw := hp.toMatrixLaw
  bot_iff := by
    intro α _ A t
    rw [eval, ← (Test.mk_eq_zero (A := A) (t := t))]
    exact ⟨not_imp_not.mp hp.finite, fun h => h ▸ hp.zero⟩
  prod := by
    intro α β _ _ A B t u
    rw [eval, eval, eval, ← hm, Test.mk_mul]
    rfl
  scalar := hp.scalar_eq hp.unit
  single := hp.single_eq hp.unit
  direct := by
    intro ι α _ _ s hs A hA t
    classical
    let := hs.to_subtype
    let := Fintype.ofFinite ι
    obtain ⟨g,hg,hu⟩ := section_exists s hs
    let f : s → X := Subtype.val
    have sp := (hp.along f).semiPrice (alongMul hm f)
    rw [← roundtrip g hg (Format.on_direct ..), Format.map_direct,
      eval, Test.mk_direct _ _ hu, sp.sharp (hp.bit hs g hg hu)]
    exact congrArg _ (funext (fun i => roundtrip g hg (hA i) _))
  sum_le := by
    intro ι α _ _ s hs A hA t
    classical
    let := hs.to_subtype
    let := Fintype.ofFinite ι
    obtain ⟨g,hg,hu⟩ := section_exists s hs
    have h := (hp.along _).sharp_fold (alongMul hm _) (hp.bit hs g hg hu) (A.map g) t
    have e : (fun a => ∑ᶠ i, t i a) = ∑ i, t i := by
      ext; simp [finsum_eq_sum_of_fintype]
    rw [e, add_mul, one_mul, add_comm (_ * _) τ.side, ← add_assoc]
    simpa only [roundtrip g hg hA, Nat.card_eq_fintype_card, Fintype.card_coe] using h

end Price.Gauge

public theorem upgradeProof : UpgradeAPI where
  weakLaw := Price.Gauge.toWeakLaw

end OAI.NumberTheory.Langlands.Tensor
