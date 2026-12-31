module

public import OAI.NumberTheory.Langlands.Tensor.HeightProof.Tile
public import OAI.NumberTheory.Langlands.Tensor.HeightProof.Layout
public import OAI.NumberTheory.Langlands.Tensor.HeightProof.Binary

/-! Lay out a block of microscopic copies of a profitable tile. -/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.HeightProof

open Finset
open scoped Classical BigOperators


variable {X Y K I : Type} [Field K]

theorem value_prod {p : Price X K} (law : p.Law .trivial) {x : I → Test X K}
    (ne : ∀ i, x i ≠ 0) (s : Finset I) :
    value p (∏ i ∈ s, x i) = ∑ i ∈ s, value p (x i) := by
  induction s using Finset.induction_on with
  | empty => simp [value_one law]
  | @insert _ _ h ih =>
    rw [prod_insert h, sum_insert h, value_mul law (ne _) (prod_ne_zero_iff.mpr
      (fun i _ => ne i)), ih]

namespace Tile

variable [NumberField K] {S : Stage K} {H : Price X K} (t : Tile S H) {J : ℕ}

def test : Test X K := Test.mk t.A t.t

theorem value_test (hh : H.Law .trivial) : value H t.test = t.h :=
  WithBot.coe_eq_coe.mp ((eval_eq hh t.ne).symm.trans t.price)

def tests : Finset (Test X K) :=
  insert (bandwidth t.sites t.inhabited)
    (({Side.fin,.inf} ×ˢ univ).image (fun i => Test.mk t.A (t.u i.1 i.2)))

/-- Binary certificate: upper estimates on prices of the
four pieces, and width, suffice for an upper budget. -/
theorem menu (hh : H.Law .trivial) (hj : 0 < J) (f : X → Y)
    {σ : I → Price Y K} (law : ∀ i, (σ i).Law .trivial)
    (high : ∀ i T, T ∈ t.tests →
      J * value ((σ i).along f) T ≤ value H T + Real.log 2) :
    Menu S σ (t.l/J) (Test.relabel f t.test) (fun _ => (t.h-90)/J) := by
  rw [test, Test.relabel_mk]
  apply menu_binary law (t.inhabited.image f) (by apply Format.On.map; exact t.supported)
    t.u t.a t.eqn t.cost
  intro i s j
  rw [← Price.along_width, ← Price.along_eval]
  have hq := (law i).along f
  by_cases ne : t.u s j = 0
  · exact ((hq.bot_iff ..).mpr ne).trans_le bot_le
  have v := t.profit s j
  rw [eval_eq hh ne, WithBot.coe_le_coe] at v
  rw [eval_eq hq ne, WithBot.coe_le_coe]
  have width : J * ((σ i).along f).width .trivial t.sites ≤ H.width .trivial t.sites + 1 := by
    have w := high i _ (mem_insert_self ..)
    rw [value_bandwidth hq, value_bandwidth hh] at w
    apply le_of_mul_le_mul_right _ ln_pos
    linarith only [w]
  have term := high i (Test.mk t.A (t.u s j)) (mem_insert_of_mem (mem_image.mpr
    ⟨(s,j), by cases s <;> simp, rfl⟩))
  have jp : 0 < (J:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ jp
  rw [mul_sub,mul_sub,mul_sub,mul_div_cancel₀ _ jp.ne',mul_div_cancel₀ _ jp.ne',
    ← mul_assoc,mul_div_cancel₀ _ jp.ne']
  linarith only [width,term,v,ln_le,t.small]

variable {R : Comparisons K} {W : Window R} {A Z : ℝ}

theorem block (hh : H.Law .trivial) (hj : 0 < J)
    (L : Layout H t.test t.tests W A Z J) :
    ∃ (N : ℕ) (d : Test L.Y K) (σ : W.Spec → Price L.Y K),
      0 < N ∧ d ≠ 0 ∧
      (∀ q : Price L.Y K, q.Law .trivial → q.Respects R → W.Has (q.along L.j) →
        (∀ y, q.gap .trivial y (L.j (L.π y)) ≤ Z) → N * (t.h-1) ≤ value q d) ∧
      (∀ p, (σ p).Law .trivial) ∧ (∀ p, (σ p).along L.j = p.1) ∧
      (∀ p y, (σ p).gap .trivial y (L.j (L.π y)) ≤ W.move A p) ∧
      Menu S σ (t.l/J) d (fun _ => N * (t.h-90)) := by
  choose σ law eq near high using L.upper
  let x i := Test.relabel (L.f i) t.test
  have ne i : x i ≠ 0 := by unfold x test; rw [Test.relabel_mk]; simpa using t.ne
  have nz : (∏ i, x i) ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => ne i)
  refine ⟨Fintype.card L.I, (∏ i, x i)^J, σ, Fintype.card_pos, pow_ne_zero _ nz,
    ?_, law,eq,near,?_⟩
  · intro q hq respects mem close
    have h := L.lower q hq respects mem close
    rw [t.value_test hh,Fintype.expect_eq_sum_div_card] at h
    rw [value_pow hq nz,value_prod hq ne,mul_sum]
    simp_rw [x,value_relabel]
    exact (le_div_iff₀' (by positivity)).mp h
  · apply ((menu_prod law (fun i => t.menu hh hj (L.f i) law (fun p => high p i))
      univ).pow law J).mono
    intro _
    rw [sum_const, card_univ, nsmul_eq_mul]
    apply le_of_eq; field_simp

end Tile

end OAI.NumberTheory.Langlands.Tensor.HeightProof
