module
public import OAI.NumberTheory.EllipticRank.FQ.Forge.Collect

/-!
# Local selector plans
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Forge

open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine Classical
set_option synthInstance.maxSize 4096

variable {z : Input} {a b : z.sig.Wire}

/-- Extra output test outside a selected set of hot modes. -/
def outEye (F : Frame) (a : Shape F.g) (s : F.K.V → Prop) :
    (letters F).Sensor (port F a) :=
  fun i => if s i then 0 else eye F a i

lemma outEye_ok {F : Frame} {a : Shape F.g} {s} :
    SensorOk (outEye F a s) := by
  intro i
  unfold outEye; split
  · exact Frame.Valid.zero (r:=Voice.std a) i
  · exact ok_eye i

@[internal] def outSensor (a : z.Reg) (s : IPred z.loc) : Sensor (socket a) :=
  ★[F := z.f, a := a.val](outEye F a s)

namespace Plan
variable (E : Plan a) (s : IPred z.loc)

def filter : Plan a :=
  E.plus (Budget.see_ok (r := outSensor a s)
    ⟨((layout z).sense_eye a).1, by standardize; exact outEye_ok⟩ z.G.mod_zero E.good)

lemma zone_filter (i : z.loc) : (localAt i).zone (E.filter s) =
    if i ∈ s then (localAt i).zone E else ⊥ := by
  split_ifs with h
  · apply HX.Zone.eq_of_le_of_dim_ge ((localAt i).motor.plus_le E _)
    change Lab.length _ _ _ ≤ Lab.length _ _ _
    rw [Lab.length_eq_cost, Lab.length_eq_cost]
    refine sub_le_sub (Firing.mono _ _ (E.filter s).ok_lockup (sup_le_sup le_sup_left le_rfl)) ?_
    apply Firing.compare _ _ (E.filter s).ok E.ok
    change ∀ x p, Firing.panel (x := x) p _
      (E.g ⊔ {see (outSensor a s) 0 E.x}) ≤ _
    standardize with h
    intro x p; apply Assign.add_claim
    simp [Assign.probe,outEye,h]
  · symm; apply HX.Zone.eq_of_le_of_dim_ge bot_le
    rw [HX.Zone.dim_bot]
    change Lab.length _ _ _ ≤ _
    rw [Lab.length_eq_cost, sub_nonpos]
    apply Firing.compare _ _ (E.filter s).ok_lockup (E.filter s).ok
    let g : Guard (abc z) := E.g ⊔ {see (outSensor a s) 0 E.x}
    change ∀ x p, Firing.panel (x := x) p _
      (g ⊔ {see (seeAll a) 0 E.x}) ≤ Firing.panel _ _ g
    unfold g
    standardize with h
    intro x p; apply Assign.add_claim
    refine le_trans ?_ (p.probe_le _ _
      (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
    simp only [Assign.probe,ping_some,outEye, ite_eq_right h,le_refl]

lemma filter_mono {E F : Plan a}
    (h : (ambient z).zone E ≤ (ambient z).zone F) :
    (ambient z).zone (E.filter s) ≤ (ambient z).zone (F.filter s) := by
  have key : (ambient z).zone (E.filter s) ⊓ (ambient z).zone F ≤
      (ambient z).zone (F.filter s) := by
    rw [← Lab.zone_both]; apply ambient_le; intro i
    rw [Lab.zone_both, zone_filter, zone_filter]; split <;> simp
  apply le_trans _ key
  exact le_inf le_rfl (le_trans ((ambient z).motor.plus_le E _) h)

end Plan
end OAI.NumberTheory.EllipticRank.Forge
