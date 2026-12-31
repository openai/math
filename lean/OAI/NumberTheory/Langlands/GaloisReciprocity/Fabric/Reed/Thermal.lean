module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Heat
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.DL
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Woven

/-!
# Thermal colength: integrate the time shutters
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas}
  (r : Reed A) {X : B.R.N}

open _root_.MeasureTheory TimeGroup Topology Filter
open Arith.Bundle.Panel

variable {x y : r.Pan X} {p q : Profile T.K}
variable [r.DL] [HaveDiagLength] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
  [r.M.R.IsDense]

theorem shutters (hx : r.Woven x) (p q : Profile T.K) :
    x ⊔ r.slot (p ⊔ q) X = (x ⊔ r.slot p X) ⊓ (x ⊔ r.slot q X) := by
  suffices closure (Set.range r.pan) ⊆ {x | x ⊔ r.slot (p ⊔ q) X =
      (x ⊔ r.slot p X) ⊓ (x ⊔ r.slot q X)} from this hx
  refine closure_minimal (fun x hx => ?_) ?_
  · obtain ⟨m,rfl⟩ := hx
    rw [← red_bot, ← red_bot, ← red_bot]
    change r.pan (m.join (.red (p ⊔ q) ⊥)) =
      r.pan (.meet (m.join (.red p ⊥)) (m.join (.red q ⊥)))
    refine r.eq_of_sight le_rfl ?_ (fun z => ?_)
    · simp only [Stencil.extent]
      exact sup_le (sup_le_sup_left le_sup_left _) (sup_le_sup_left le_sup_right _)
    rw [sight_meet, sight_join, sight_join, sight_join, sight_mark, sight_mark,
      sight_mark, Profile.sup_apply]
    rcases le_total (p z) (q z) with hp|hq
    · rw [max_eq_right hp, inf_eq_right.mpr
        (sup_le_sup_left ((r.good _ _).anti hp X) _)]
    · rw [max_eq_left hq, inf_eq_left.mpr
        (sup_le_sup_left ((r.good _ _).anti hq X) _)]
  · exact isClosed_eq (by fun_prop) (by fun_prop)

theorem split_colen (h : p ⊓ q = 0) (hx : r.Fits (p ⊔ q) x) :
    (x ⊔ r.slot p X).colen + (x ⊔ r.slot q X).colen = x.colen := by
  have k := rk_sup_add_rk_inf (x ⊔ r.slot p X) (x ⊔ r.slot q X)
  have hs : r.slot p X ⊔ r.slot q X = ⊤ := by
    rw [slot, slot, ← r.L.slot_inf, h, r.L.slot_zero]
  rw [← r.shutters hx.woven, sup_eq_left.mpr hx.le,
    sup_sup_sup_comm, hs, sup_top_eq, Arith.Bundle.Panel.rk_top] at k
  unfold colen
  linarith

theorem shutter_inf (h : p ⊓ q = 0) (hx : r.Fits (p ⊔ q) x) (hy : r.Fits (p ⊔ q) y) :
    (x ⊓ y) ⊔ r.slot p X = (x ⊔ r.slot p X) ⊓ (y ⊔ r.slot p X) := by
  have le (z : r.Pan X) : (x ⊓ y) ⊔ z ≤ (x ⊔ z) ⊓ (y ⊔ z) :=
    le_inf (sup_le_sup_right inf_le_left _) (sup_le_sup_right inf_le_right _)
  apply eq_of_le_of_rk_ge (le _)
  have eq (z) := rk_sup_add_rk_inf (x ⊔ z) (y ⊔ z)
  simp only [sup_sup_sup_comm x _ y _, sup_idem] at eq
  have a := r.split_colen h hx
  have b := r.split_colen h hy
  have c := r.split_colen h (hx.sup hy.woven)
  have d := r.split_colen h (hx.inf hy)
  unfold colen at *
  linarith [eq (r.slot p X), eq (r.slot q X), rk_mono (le (r.slot q X)), rk_sup_add_rk_inf x y]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas}
  (r : Reed A) {X : B.R.N}

open _root_.MeasureTheory Set
open Arith.Bundle.Panel

variable (p : Profile T.K) (x : r.Pan X)

def heat (t : ℝ) : ℝ :=
  (x ⊔ r.slot (hot p t) X).colen

/-- Exponentially weighted colength, for panels containing a slot. -/
def thermal (x : r.Pan X) : ℝ :=
  let p := Classical.epsilon (fun p => r.slot p X ≤ x)
  ∫ t in Ioi (0 : ℝ), r.heat p x t

theorem heat_nonneg (t : ℝ) : 0 ≤ r.heat p x t := colen_nonneg _

theorem heat_anti : Antitone (r.heat p x) :=
  fun _ _ h => colen_anti (sup_le_sup_left (r.L.slot_anti _ (hot_anti p h)) _)

theorem heat_tail (p : Profile T.K) (X) :
    ∃ b : ℝ, ∀ t ≥ b, ∀ x : r.Pan X, r.heat p x t = 0 := by
  obtain ⟨b,h⟩ := hot_tail p
  exact ⟨b,fun t ht x => by rw [heat, h t ht, slot, r.L.slot_zero, sup_top_eq, colen_top]⟩

omit [B.R.NeutralTensor] in
private theorem hot_le (p : Profile T.K) (t : ℝ) : hot p t ≤ p :=
  le_sup_left.trans_eq (restrict_sup_compl p _)

private theorem heat_bound (p : Profile T.K) (X) :
    ∃ g, IntegrableOn g (Ioi (0 : ℝ)) ∧ ∀ (x : r.Pan X) t, ‖r.heat p x t‖ ≤ g t := by
  obtain ⟨b,h⟩ := r.heat_tail p X
  refine ⟨(Iio b).indicator (fun _ => (r.slot p X).colen), ?_, ?_⟩
  · rw [integrableOn_indicator_iff measurableSet_Iio, inter_comm, Ioi_inter_Iio]
    exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  · intro x t
    rw [Real.norm_of_nonneg (r.heat_nonneg p x t)]
    by_cases k : t ∈ Iio b
    · rw [indicator_of_mem k]
      exact colen_anti ((r.L.slot_anti _ (hot_le p t)).trans le_sup_right)
    · rw [indicator_of_notMem k, h t (not_lt.mp k) x]

theorem heat_integrable : IntegrableOn (r.heat p x) (Ioi (0 : ℝ)) := by
  obtain ⟨_,i,h⟩ := r.heat_bound p X
  exact Integrable.mono' i (r.heat_anti p x).measurable.aestronglyMeasurable (.of_forall (h x))

theorem continuous_integral_heat :
    Continuous (fun x : r.Pan X => ∫ t in Ioi (0 : ℝ), r.heat p x t) := by
  obtain ⟨_,i,h⟩ := r.heat_bound p X
  exact continuous_of_dominated (fun x => (r.heat_integrable p x).1)
    (fun x => .of_forall (h x)) i (.of_forall fun _ =>
      continuous_const.sub (continuous_rk.comp (continuous_id.sup continuous_const)))

variable {p x} {q : Profile T.K} {y : r.Pan X}

theorem heat_eq (hp : r.slot p X ≤ x) (hq : r.slot q X ≤ x) : r.heat p x = r.heat q x := by
  funext t
  have k (p q) (hp : r.slot p X ≤ x) : r.heat q x t = r.heat (p ⊓ q) x t := by
    rw [heat, heat, hot, hot, ← inf_restrict, slot, slot,
      r.L.slot_inf, ← sup_assoc, sup_eq_left.mpr hp]
  rw [k _ _ hq, inf_comm, ← k _ _ hp]

theorem thermal_eq (hp : r.slot p X ≤ x) :
    r.thermal x = ∫ t in Ioi (0 : ℝ), r.heat p x t := by
  dsimp [thermal]
  rw [r.heat_eq (Classical.epsilon_spec (show ∃ q, r.slot q X ≤ x from ⟨p,hp⟩)) hp]

theorem continuousOn_thermal (p : Profile T.K) :
    ContinuousOn (r.thermal (X := X)) (Ici (r.slot p X)) :=
  (r.continuous_integral_heat p).continuousOn.congr (fun _ h => r.thermal_eq h)

theorem thermal_anti (hp : r.slot p X ≤ x) (h : x ≤ y) :
    r.thermal y ≤ r.thermal x := by
  rw [r.thermal_eq hp, r.thermal_eq (hp.trans h)]
  exact integral_mono (r.heat_integrable ..) (r.heat_integrable ..)
    (fun _ => colen_anti (sup_le_sup_right h _))

theorem thermal_red [r.M.R.IsDense] [r.M.R.FormComplete]
    (p : Profile T.K) (z : (duo T).pred X) :
    r.thermal (r.red p z) = p.moment * ((duo T).mass X - rk z) := by
  rw [r.thermal_eq (r.fits_red p z).le, ← moment_cake, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with t
  rw [heat, slot, red, r.L.sup_redSlot_slot, r.L.colen_redSlot,
    inf_eq_right.mpr (hot_le p t), ← r.M.mass_bundle]
  rw [show rk (r.M.cut z) = rk z from r.M.emb.rk_app z]

theorem thermal_modular [r.DL] [HaveDiagLength] [B.Valid] [T.Valid]
    [SecondCountableTopology T.K] [r.M.R.IsDense] (hx : r.Fits p x) (hy : r.Fits p y) :
    r.thermal (x ⊔ y) + r.thermal (x ⊓ y) = r.thermal x + r.thermal y := by
  rw [r.thermal_eq (hx.sup hy.woven).le, r.thermal_eq (hx.inf hy).le, r.thermal_eq hx.le,
    r.thermal_eq hy.le, ← integral_add (r.heat_integrable ..) (r.heat_integrable ..),
    ← integral_add (r.heat_integrable ..) (r.heat_integrable ..)]
  apply integral_congr_ae
  filter_upwards with t
  simp only [heat, hot]
  rw [r.shutter_inf (restrict_inf_compl ..)
    (by rwa [restrict_sup_compl]) (by rwa [restrict_sup_compl])]
  have e := rk_sup_add_rk_inf (x ⊔ r.slot (hot p t) X) (y ⊔ r.slot (hot p t) X)
  rw [sup_sup_sup_comm, sup_idem] at e
  unfold hot at e
  unfold colen
  linear_combination -e

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
