module

public import OAI.NumberTheory.Langlands.Tensor.HeightProof.Flash
public import OAI.NumberTheory.Langlands.Tensor.HeightProof.Menu
import OAI.NumberTheory.Langlands.Tensor.Modular.Round

import Mathlib.Topology.UrysohnsLemma

/-! Preparing boundary challenges via continuous functions. -/

public section

namespace OAI.NumberTheory.Langlands.Tensor.HeightProof

open _root_.NumberField
open scoped Classical

variable {X Z K : Type} [Field K]

/-- Representable by an integral array. -/
structure Normal (D : Test X K) : Prop where
  ne : D ≠ 0
  rep : ∃ (α : Type) (_ : Finite α) (A : Format X α) (t : α → K),
    A.IsFull ∧ (∀ i, IsIntegral ℤ (t i)) ∧ D = Test.mk A t

variable [NumberField K] {D : Test X K}

private theorem int_cost (S : Stage K) {α} [Finite α] {t : α → K}
    (ht : ∀ i, IsIntegral ℤ (t i)) :
    ∃ c, 0 ≤ c ∧ ∀ s, Cost S s t c := by
  by_cases h : t = 0
  · subst t; exact ⟨0,le_rfl,fun _ => .zero⟩
  obtain ⟨c,hc⟩ := (S.places.finite_toSet.image (fun v => v.logF t)).bddAbove
  refine ⟨max c 0,le_max_right ..,fun s v _ => ?_⟩
  rw [v.tariff_vec h,WithBot.coe_le_coe]
  split
  · exact (hc (Set.mem_image_of_mem _ ‹_›)).trans (le_max_left ..)
  · cases v with
    | infinite => exact absurd (S.arch _) ‹_›
    | finite v => exact v.logF_nonpos_iff.mpr fun i => v.abv_int_le_one ⟨_,ht i⟩

variable [Finite X] {w h b : ℝ}

theorem Normal.menu [Nonempty X] (hn : Normal D) (S : Stage K) (w : ℝ) :
    ∃ c, 0 ≤ c ∧ ∀ {Z : Type} (j : X → Z) {σ : spectrum X K w → Price Z K},
      (∀ p, (σ p).Law .trivial ∧ (σ p).along j = p.1) →
      ∀ l : ℝ, Menu S σ l (Test.relabel j D) (fun p => value p.1 D + l*c) := by
  obtain ⟨α,_,A,t,-,ht,rfl⟩ := hn.rep
  obtain ⟨c,hc,cost⟩ := int_cost S ht
  refine ⟨c,hc,fun {_} j {_} hj l => ?_⟩
  rw [Test.relabel_mk]
  refine menu_atomic (fun p => (hj p).1) cost _ (fun p => ?_)
  rw [WithBot.coe_add,← Price.along_eval,(hj p).2]
  exact add_le_add (price_le ..) le_rfl

private theorem normalized (h : D ≠ 0) :
    ∃ D', Normal D' ∧
      ∀ p : Price X K, p.Law .trivial → value p D' = value p D := by
  induction D using Test.ind_legs with
  | _ t =>
    obtain ⟨c,hc,-,ht⟩ := Modular.clear t
    refine ⟨Test.mk (Format.legs id) (c • t), ⟨?_,_,inferInstance,_,_,
      Format.isFull_legs _,ht,rfl⟩,?_⟩
    · simpa [hc] using h
    intro p hp
    unfold value
    exact congrArg _ (eval_smul hp hc)

variable [Nonempty X] [SpectrumAPI]

private theorem approx_normal (hw : 0 < w) {ι : Type} [Finite ι]
    (f : ι → spectrum X K w → ℝ) (hf : ∀ i, Continuous (f i)) :
    ∃ (m : ℕ) (C : Test X K) (D : ι → Test X K),
      0 < m ∧ Normal C ∧ (∀ i, Normal (D i)) ∧ ∀ i p,
        let diff := value p.val (D i) - value p.val C
        m * (f i p - 1) ≤ diff ∧ diff ≤ m * (f i p + 1) := by
  obtain ⟨m,C,D,hm,hC,hD,k⟩ := SpectrumAPI.approximate hw f hf 1 zero_lt_one
  obtain ⟨C',hC',eC⟩ := normalized hC
  choose D' hD' eD using fun i => normalized (hD i)
  refine ⟨m,C',D',hm,hC',hD',fun i p => ?_⟩
  dsimp only
  rw [eD i _ p.2.1,eC _ p.2.1]
  have a : |(value p.1 (D i) - value p.1 C)/m - f i p| < 1 := k i p.1 p.2
  have he : (value p.1 (D i) - value p.1 C)/m*m = _ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨a₁,a₂⟩ := abs_lt.mp a
  constructor <;> nlinarith

omit [NumberField K] in
private theorem bump (center : spectrum X K w) {U : Set (spectrum X K w)}
    (op : IsOpen U) (mem : center ∈ U) :
    ∃ f, Continuous f ∧ f center = (1:ℝ) ∧
      (∀ p, f p ∈ Set.Icc 0 1) ∧ ∀ p ∉ U, f p = 0 := by
  have := isCompact_iff_compactSpace.mp (SpectrumAPI.isCompact_spectrum X K w)
  obtain ⟨f,h0,h1,k⟩ := exists_continuous_zero_one_of_isClosed op.isClosed_compl
    (isClosed_singleton (X := spectrum X K w) (x := center)) (by simpa)
  exact ⟨f,f.continuous,h1 rfl,k,fun _ hp => h0 hp⟩

@[expose]
noncomputable def low {I : Type} (U : Set I) (h : ℝ) (p : I) : ℝ :=
  if p ∈ U then max (h-1) 0 else 0

theorem challenges (hw : 0 < w) {U : Set (spectrum X K w)}
    (op : IsOpen U) {center} (mem : center ∈ U) (h b : ℝ) :
    ∃ (m : ℕ) (C D Y : Test X K),
      0 < m ∧ Normal C ∧ Normal D ∧ Normal Y ∧
      value center.1 Y < value center.1 D ∧
      (∀ p : spectrum X K w, value p.1 D ≤ value p.1 C + m * low U h p) ∧
      (∀ p : spectrum X K w, value p.1 C + m * (upper U h b p + 5) ≤ value p.1 Y) := by
  obtain ⟨f,hf,h1,range,h0⟩ := bump center op mem
  let a := max (h-1) 0
  let H := max a b
  let d (p) := a*f p - 1
  let y (p) := a - 6 + (H - a + 16)*(1-f p)
  have ha : 0 ≤ a := le_max_right ..
  have ha' : h-1 ≤ a := le_max_left ..
  have hH : a ≤ H := le_max_left ..
  have hH' : b ≤ H := le_max_right ..

  let g (i : Bool) := if i then d else y
  obtain ⟨m,C,T,hm,hC,hT,k⟩ := approx_normal hw g (by
    rintro (_|_)
    · change Continuous y; unfold y; fun_prop
    · change Continuous d; unfold d; fun_prop)
  refine ⟨m,C,T true,T false,hm,hC,hT _,hT _,?_,fun p => ?_,fun p => ?_⟩
  · have le : g false center + 1 < g true center - 1 := by
      simp [g,y,d,h1]; linarith
    linarith only [(k false center).2,(k true center).1,
      mul_lt_mul_of_pos_left le (show (0:ℝ) < m by positivity)]
  · have le : g true p + 1 ≤ low U h p := by
      change a*f p - 1 + 1 ≤ if p ∈ U then a else 0
      split
      · linarith only [mul_le_mul_of_nonneg_left (range p).2 ha]
      · simp [h0 p ‹_›]
    linarith only [(k true p).2,mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α := ℝ) m)]
  · have le : upper U h b p + 5 ≤ g false p - 1 := by
      change _ ≤ a - 6 + (H - a + 16)*(1-f p) - 1
      unfold upper
      split
      · linarith only [ha', mul_nonneg (show 0 ≤ H-a+16 by linarith) (sub_nonneg.mpr (range p).2)]
      · rw [h0 p ‹_›]; linarith
    linarith only [(k false p).1,mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α := ℝ) m)]

end OAI.NumberTheory.Langlands.Tensor.HeightProof
