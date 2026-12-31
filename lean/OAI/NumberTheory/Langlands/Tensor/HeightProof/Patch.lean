module

public import OAI.NumberTheory.Langlands.Tensor.HeightProof.Cost
public import OAI.NumberTheory.Langlands.Tensor.HeightProof.Value

import OAI.NumberTheory.Langlands.FinPlace.StrongApprox
import OAI.NumberTheory.Langlands.Place.Approximation

/-! Combining local cheap approximations per side. -/

public section

namespace OAI.NumberTheory.Langlands.Tensor.HeightProof

open _root_.NumberField
open scoped Classical

open Filter

variable {X α K : Type} [Field K] [NumberField K]

private theorem approx (s : Side)
    (y : Place K → K) (d : Place K → ℝ)
    (h : ∀ᶠ v in cofinite, y v = 0 ∧ d v = 0) :
    ∃ x, ∀ v, side v = s → v.tariff.charge (y v - x) ≤ d v := by
  let U (v : Place K) := Metric.ball (algebraMap K v.Comp (y v)) (Real.exp (d v))
  have op (v) : IsOpen (U v) := Metric.isOpen_ball
  have ne (v) : (U v).Nonempty := ⟨_,Metric.mem_ball_self (Real.exp_pos _)⟩
  have ok (v x) (hx : algebraMap K v.Comp x ∈ U v) :
      v.tariff.charge (y v - x) ≤ d v := by
    rw [Tariff.charge_le_iff,Place.tariff_abs,← Place.norm_algebraMap,map_sub]
    unfold U at hx
    rw [Metric.mem_ball,dist_comm,dist_eq_norm] at hx
    simpa [Tariff.size,mass] using hx.le
  cases s with
  | inf =>
    let j : InfinitePlace K → Place K := .infinite
    obtain ⟨_,hu,x,rfl⟩ := (Place.denseRange_pi j (fun _ _ => Place.infinite_inj.mp)).inter_open_nonempty
      (Set.univ.pi fun v => U (j v)) (isOpen_set_pi (Set.toFinite _) fun _ _ => op _)
      ⟨fun v => (ne (j v)).choose,fun _ _ => (ne _).choose_spec⟩
    refine ⟨x,?_⟩
    rintro (_|v) hv
    · cases hv
    · exact ok _ x (hu v (Set.mem_univ v))
  | fin =>
    let bad := {v : FinPlace K | ¬(y v.toPlace = 0 ∧ d v.toPlace = 0)}
    have hf : bad.Finite := eventually_cofinite.mp (Place.eventually_iff_finite.mp h)
    have := hf.fintype
    obtain ⟨x,hx,hout⟩ := FinPlace.exists_strong (fun v : bad => v.val)
      Subtype.val_injective (fun v => U v.val.toPlace) (fun _ => op _) (fun _ => ne _)
    refine ⟨x,?_⟩
    rintro (v|_) hv
    · by_cases hb : v ∈ bad
      · exact ok _ x (hx ⟨v,hb⟩)
      have k := hout v (by simpa)
      obtain ⟨hy,hd⟩ := not_not.mp hb
      rw [hy,hd,zero_sub,Tariff.charge_neg,Tariff.charge_le_iff]
      simpa
    · cases hv

variable [Finite α] {S : Stage K}

private theorem isolate (s : Side) (w : S.places) (u : α → K) (c : ℝ) :
    ∃ x : K, ∀ v, side v = s →
      v.tariff.vec ((if w.val = v then u else 0) - x • u) ≤
        ↑(if v ∈ S.places then c else 0) := by
  let b (v) := if v ∈ S.places then c else 0
  let y (v) : K := if w.val = v then 1 else 0
  have e : ∀ᶠ v in cofinite, v ∉ S.places := eventually_cofinite.mpr (by simp)
  obtain ⟨x,hx⟩ := approx s y (fun v => b v - v.logF u) (by
    filter_upwards [e,Place.eventually_logF_eq_zero u] with v hv h
    have : w.val ≠ v := by rintro rfl; exact hv w.property
    simp [b,hv,y,h,this])
  refine ⟨x,fun v hv => ?_⟩
  by_cases hu : u = 0
  · simp [hu]
  rw [show (if w.val = v then u else 0) = y v • u by simp [y,ite_smul], ← sub_smul]
  change v.tariff.vec (fun a => (y v - x) * u a) ≤ _
  rw [Tariff.vec_smul,v.tariff_vec hu]
  exact (add_le_add (hx v hv) le_rfl).trans (by rw [← WithBot.coe_add,sub_add_cancel])

/-- For each side one cheap vector meets all the approximations,
up to logarithmic overhead in number of places. -/
theorem patch {H : Price X K} (law : H.Law .trivial)
    {A : Format X α} {r : Finset X} (hr : r.Nonempty) (on_r : A.On r)
    {t : α → K} (outside : ∀ v : Place K, v ∉ S.places → v.tariff.vec t ≤ 0)
    {b c : ℝ} (h : ∀ v ∈ S.places, ∃ z, H.eval A z ≤ b ∧ v.tariff.vec (t-z) ≤ c)
    (s : Side) :
    ∃ z, H.eval A z ≤ ↑(b + H.width .trivial r * Real.log S.places.card) ∧
      Cost S s (t-z) (c + Real.log ((S.places.card:ℝ)+1)) := by
  choose u price cost using fun v : S.places => h v v.property
  choose x hx using fun w => isolate s w (u w) c
  refine ⟨∑ w, x w • u w,?_,fun v hv => ?_⟩
  · rw [← Fintype.card_coe]
    exact eval_sum law hr on_r (fun w => (eval_smul_le law _).trans (price w))
  let f (w : S.places) := if w.val = v then u w else 0
  let g : Option S.places → α → K
    | some w => f w - x w • u w
    | none => t - ∑ w, f w
  rw [show t - ∑ w, x w • u w = ∑ j, g j by simp [g,Finset.sum_sub_distrib]]
  have k (j) : v.tariff.vec (g j) ≤ ↑(if v ∈ S.places then c else 0) := by
    cases j with
    | some w => exact hx w _ hv
    | none =>
      dsimp only [g,f]
      by_cases hv' : v ∈ S.places
      · rw [ite_eq_left hv']
        rw [Finset.sum_eq_single_of_mem ⟨v,hv'⟩ (Finset.mem_univ _)
              (fun w _ ne => ite_eq_right (mt Subtype.ext ne)), ite_eq_left rfl]
        exact cost ⟨v,hv'⟩
      · have ne (w : S.places) : w.val ≠ v := by rintro rfl; exact hv' w.property
        simpa [hv',ne] using outside v hv'
  by_cases hw : v ∈ S.places
  · simpa [hw] using vec_sum' k
  have : side v = .fin := by
    cases v
    · rfl
    · exact (hw (S.arch _)).elim
  simpa [this,hw] using vec_sum k

end OAI.NumberTheory.Langlands.Tensor.HeightProof
