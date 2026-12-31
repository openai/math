module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Panel.WidenOps
public import OAI.NumberTheory.Langlands.FundamentalCurve.Lines.SurfaceLines
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormOperations
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Slot panel of a profile

Starting point for the P8 Fabric construction, aiming at §72.

Lines (later, diagonal lines) give a curtain for each slot (profile).
This gives panel operations, the scalar slot panel `slot` and the
reduction of a cut into the slot.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Lines

open ArithmeticIntersections Arith Arith.Bundle
open _root_.MeasureTheory TimeGroup

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [Group G]
    [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]
    {R : Arith} (L : Lines G R) (p q : Profile G)

def curtain : R.Curtain :=
  ⟨⟨L.negative p, _, L.path_opposite p (-1)⟩, L.negative_le p⟩

@[simp] theorem mass_curtain : (L.curtain p).mass = p.mass :=
  (congrArg Neg.neg (L.deg_negative p)).trans (neg_neg _)

variable (A : R.Bundle)

abbrev slot := (L.curtain p).panel A

theorem form_slot : (L.slot p A).form = L.negative p +ᵥ A.form := (L.curtain p).form_panel A

theorem bound_slot : (L.slot p A).Bound := (L.curtain p).bound A

theorem colen_slot : (L.slot p A).colen = p.mass * A.rank := by
  rw [Panel.colen, slot, Curtain.rk_panel, mass_curtain]; ring

theorem slot_anti : Antitone (fun p => L.slot p A) :=
  fun _ _ h => Curtain.panel_mono A (L.negative_anti h)

theorem slot_ae_anti {p q : Profile G} (h : p.toFun ≤ᵐ[kappa G] q.toFun) :
    L.slot q A ≤ L.slot p A :=
  Curtain.panel_mono A (L.negative_le_iff.mpr h)

@[simp] theorem slot_zero : L.slot 0 A = ⊤ := by
  apply top_unique
  rw [← Panel.form_le_form, form_slot, L.negative_zero, zero_vadd, Panel.form_top]

theorem slot_inf : L.slot (p ⊓ q) A = L.slot p A ⊔ L.slot q A := by
  have h : IsLUB {(L.slot p A).form, (L.slot q A).form} (L.slot (p ⊓ q) A).form := by
    simp only [form_slot, Form.vadd_def]
    exact Form.lub_reframe (Form.lub_tensor (L.negative_inf p q) _) _
  rw [A.isLUB_iff_shadow (Panel.form_le _) (Panel.form_le _) (Panel.form_le _),
    Panel.shadow_form, Panel.shadow_form, Panel.shadow_form, ← Panel.sb_sup, Panel.sb_inj] at h
  exact h

theorem gap_slot : gap (L.slot p A) (L.slot q A) = (q - p).mass * A.rank := by
  rw [Panel.gap_colen, ← slot_inf, colen_slot, colen_slot, Profile.mass_sub]
  rw [inf_comm, sub_mul]

theorem slot_sup : L.slot (p ⊔ q) A = L.slot p A ⊓ L.slot q A := by
  apply eq_of_le_of_rk_ge (le_inf (L.slot_anti A le_sup_left) (L.slot_anti A le_sup_right))
  have h := L.gap_slot p q A
  rw [gap, Profile.mass_sub, inf_comm q] at h
  have hp := L.colen_slot p A
  have hs := L.colen_slot (p ⊔ q) A
  rw [Panel.colen] at hp hs
  linarith only [h,hp,hs, congrArg (· * A.rank) (p.mass_sup_add_mass_inf q)]

theorem dist_slot : dist (L.slot p A) (L.slot q A) = dist p q * A.rank := by
  rw [dist_eq_rdist, rdist, gap_slot, gap_slot, Profile.dist_eq_mass_sub_add]
  ring

theorem continuous_slot : Continuous (fun p => L.slot p A) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨A.rank, R.rank_nonneg _⟩)
    (fun p q => ((L.dist_slot p q A).trans (mul_comm ..)).le)).continuous

variable {A}

abbrev redSlot (X : A.Cut) : A.Panel := (L.slot p A).widen X

variable [IsDense R] [FormComplete R] (X Y : A.Cut)

theorem slot_le_redSlot : L.slot p A ≤ L.redSlot p X := (L.bound_slot p A).le_widen X

theorem colen_redSlot : (L.redSlot p X).colen = p.mass * (A.rank - rk X) := by
  have h := (L.curtain p).cost X
  rw [Panel.cost, mass_curtain] at h
  have g := L.colen_slot p A
  rw [Panel.colen] at g ⊢
  unfold redSlot slot at *
  linarith only [g,h]

theorem gap_redSlot_le : gap (L.redSlot p X) (L.redSlot p Y) ≤ p.mass * gap X Y := by
  rw [← L.mass_curtain]
  exact Panel.gap_widen_le le_rfl X Y

theorem sup_redSlot_slot :
    L.redSlot p X ⊔ L.slot q A = L.redSlot (p ⊓ q) X := by
  rw [redSlot, redSlot, slot_inf, (L.bound_slot p A).widen_eq le_sup_left X,
    ← sup_assoc, sup_eq_left.mpr ((L.bound_slot p A).le_widen X)]

theorem gap_redSlot : gap (L.redSlot p X) (L.redSlot q X) = (q - p).mass * (A.rank - rk X) := by
  have e : L.redSlot p X ⊔ L.redSlot q X = L.redSlot (p ⊓ q) X := le_antisymm
    (sup_le ((L.bound_slot p A).widen_le (L.slot_anti A inf_le_left) X)
      ((L.bound_slot q A).widen_le (L.slot_anti A inf_le_right) X))
    (by rw [← sup_redSlot_slot]; exact sup_le_sup_left (L.slot_le_redSlot q X) _)
  rw [Panel.gap_colen, e, colen_redSlot, colen_redSlot, Profile.mass_sub, inf_comm, sub_mul]

theorem continuous_redSlot :
    Continuous (fun t : Profile G × A.Cut => L.redSlot t.1 t.2) := by
  rw [continuous_iff_continuousAt]
  intro x
  let f (t : Profile G × A.Cut) :=
    dist (L.slot t.1 A) (L.slot x.1 A) + dist (L.redSlot x.1 t.2) (L.redSlot x.1 x.2)
  have hf : Continuous f :=
    (((L.continuous_slot A).comp continuous_fst).dist continuous_const).add
      (((L.bound_slot _ _).continuous_widen.comp continuous_snd).dist continuous_const)
  have hx : f x = 0 := by simp [f]
  have h := hf.tendsto x
  rw [hx] at h
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) ?_ h)
  intro t
  apply (dist_triangle _ (L.redSlot x.1 t.2) _).trans
  apply add_le_add _ le_rfl
  rw [dist_eq_rdist, dist_eq_rdist]
  exact add_le_add ((L.bound_slot _ _).gap_widen (L.bound_slot _ _) _)
    ((L.bound_slot _ _).gap_widen (L.bound_slot _ _) _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Lines
