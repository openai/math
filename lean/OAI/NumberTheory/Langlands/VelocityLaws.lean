module

public import OAI.NumberTheory.Langlands.Velocity
public import OAI.NumberTheory.Langlands.ScoreProd2
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-! Rays from square integrable score space. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open scoped Ac
open EBT

universe u
variable [GenericKit.{u}] [VelocityKit.{u}]
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {P Q R : FG C}

namespace CForm

theorem advance_sum (x : CForm P) (y : CForm Q) (F : Score2 (Sb P)) (G : Score2 (Sb Q)) :
    advance (sum x y) (F.prod G) = sum (advance x F) (advance y G) := by
  apply le_antisymm
  · rw [← integral_aid, integral_to_sum, Mor.aid_seq, Mor.aid_seq]
    exact ⟨(integral_fst ..).advance fun _ _ h ↦ h.1,
      (integral_snd ..).advance fun _ _ h ↦ h.2⟩
  · rw [← integral_aid, integral_from_sum, Mor.seq_aid, Mor.seq_aid]
    refine ⟨(integral_inl ..).advance ?_, (integral_inr ..).advance ?_⟩ <;> simp

theorem advance_reframe (e : IsoA P Q) (x : CForm P)
    {F : Score2 (Sb P)} {G : Score2 (Sb Q)}
    (h : ∀ t a, e.hom a ∈ G.ge t ↔ a ∈ F.ge t) :
    advance (reframe e x) G = reframe e (advance x F) := by
  rw [eq_comm, reframe_eq]
  exact ⟨(integral_reframe ..).advance (fun _ _ ↦ (h ..).mpr),
    (integral_reframe_inv ..).advance fun t a ha ↦ (h ..).mp (by simpa)⟩

omit [VelocityKit] in
private theorem ge_chip (U : Sb P) {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    ((Score2.ind U).scale t).ge s = if s ≤ 0 then ⊤ else if s ≤ t then U else ⊥ := by
  rcases ht.eq_or_lt with rfl|ht
  · by_cases h : s ≤ 0 <;> simp [Score.zero_def,h]
  simp [Score.ge_scale _ ht, div_le_iff₀ ht]

theorem advance_chip_le {x y : CForm P} (U : Sb P) {t : ℝ} (ht : 0 ≤ t) :
    advance x ((Score2.ind U).scale t) ≤ y ↔
      x ≤ y ∧ eshift (restrict U.incl_monic x) t ≤ restrict U.incl_monic y := by
  constructor
  · intro h
    refine ⟨le_trans ?_ h, (restrict_advance _ ?_ x).trans (mono_restrict _ h)⟩
    · rw [← integral_aid]
      refine Integral.to_advance (t := 0) (by simp [integral_aid]) ?_
      rw [ge_chip U ht]
      simp
    · rw [ge_chip U ht, Sb.range_incl]
      by_cases ht' : t ≤ 0 <;> simp [ht']
  · rintro ⟨h,k⟩
    rw [advance_le]
    intro s
    rw [ge_chip U ht s]
    by_cases hs : s ≤ 0
    · rw [ite_eq_left hs]
      refine mono_restrict _ ?_
      simpa using eshift_mono h hs
    rw [ite_eq_right hs]
    by_cases hs' : s ≤ t
    · rw [ite_eq_left hs', restrict_eshift]
      exact le_trans (eshift_mono le_rfl hs') k
    · rw [ite_eq_right hs', le_restrict]
      have e : (⊥ : Sb P).incl = 0 := by
        apply Mor.ext; intro a
        simpa [-Sb.incl_mem] using (⊥ : Sb P).incl_mem a
      exact (congrArg (Integral _ y) e).mpr (integral_zero ..)

theorem advance_chip (x : CForm P) (U : Sb P) {t : ℝ} (ht : 0 ≤ t) :
    advance x ((Score2.ind U).scale t) =
      push U.incl (eshift (restrict U.incl_monic x) t) x :=
  eq_of_forall_ge_iff fun _ ↦ by rw [advance_chip_le U ht, push_le, le_restrict, and_comm]

theorem advance_inRange (x : CForm P) {F : Score2 (Sb P)} {a b : ℝ}
    (h : F.InRange a b) : eshift x a ≤ advance x F ∧ advance x F ≤ eshift x b := by
  rw [← advance_constant, ← advance_constant]
  exact ⟨mono_advance le_rfl h.1, mono_advance le_rfl h.2⟩

end CForm

open CForm
namespace LForm

open Geometry.Langlands

theorem Chart.exists_advance {L : LForm P} {A : FB C} (a : L.Chart A)
    (T : BL A) {F : Score2 (Sb P)} (hf : F.Bounded) :
    ∃ U, Finish.mk (a.put U) = advance (Finish.mk (a.put T)) F := by
  obtain ⟨l,r,h⟩ := hf
  obtain ⟨h,k⟩ := advance_inRange (Finish.mk (a.put T)) h
  rw [Finish.eshift_mk, ebt_eshift, ← a.put_move] at h k
  exact a.put_interval _ _ _ h k

theorem exists_advance (L : LForm P) {F : Score2 (Sb P)} (hf : F.Bounded) :
    ∃ M, Finish.mk M = advance (Finish.mk L) F := by
  obtain ⟨T,hT⟩ := L.chart.exists_advance (BL.base _) hf
  rw [Chart.put_base] at hT
  exact ⟨_,hT⟩

variable {L : LForm P} {x y : L.Cell} {F G : Score2 (Sb P)}

theorem mono_velocity_ray (h : F ≤ G) (k : x ≤ y) (t : ℝ) :
    (L.velocity F).ray x t ≤ (L.velocity G).ray y t := by
  change (Tits.ray _ x t).val ≤ (Tits.ray _ y t).val
  rw [velocity_ray_val, velocity_ray_val]
  exact mono_advance k (Score.scale_mono h t)

theorem velocity_ray_shift (F : Score2 (Sb P)) (x : L.Cell) (t s : ℝ) :
    (L.velocity F).ray (BT.shift x s) t = BT.shift ((L.velocity F).ray x t) s :=
  EBT.Cell.ext (by simp [velocity_ray_val, advance_eshift])

theorem velocity_scale_ray_one (F : Score2 (Sb P)) (x : L.Cell) (s : ℝ) :
    (L.velocity (F.scale s)).ray x 1 = (L.velocity F).ray x s :=
  EBT.Cell.ext (by rw [velocity_ray_one_val, velocity_ray_val])

theorem velocity_scale_ray (F : Score2 (Sb P)) (x : L.Cell)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (L.velocity (F.scale s)).ray x t = (L.velocity F).ray x (t*s) := by
  have e : (F.scale s).scale t = F.scale (t*s) :=
    Score2.toScore_injective (Score.scale_scale _ hs ht)
  exact EBT.Cell.ext (by rw [velocity_ray_val, velocity_ray_val, e])

theorem velocity_addConst_ray (F : Score2 (Sb P)) (x : L.Cell)
    (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (L.velocity (F.addConst s)).ray x t = BT.shift ((L.velocity F).ray x t) (t*s) := by
  rcases ht.eq_or_lt with rfl|ht
  · simp
  have e : (F.addConst s).scale t = (F.scale t).addConst (t*s) := by
    apply Score2.toScore_injective
    ext r
    simp [Score.ge_scale _ ht, sub_div, ht.ne']
  exact EBT.Cell.ext (by simp [velocity_ray_val, e, advance_addConst])

theorem velocity_displacement (F : Score2 (Sb P)) (x : L.Cell) (t : ℝ) :
    displacement x ((L.velocity F).ray x t) = (F.scale t).law := by
  rw [← velocity_scale_ray_one, velocity_displacement_one]

end LForm
end OAI.NumberTheory.Langlands
