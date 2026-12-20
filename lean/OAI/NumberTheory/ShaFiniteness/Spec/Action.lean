module

public import OAI.NumberTheory.ShaFiniteness.Spec.Lifts
public import OAI.NumberTheory.ShaFiniteness.Jets.Arena
public import OAI.NumberTheory.ShaFiniteness.Twist.Inertia
import OAI.NumberTheory.ShaFiniteness.Pad.Global

/-!
# Transport of the offsets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Spec

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

attribute [local instance] pads

variable {K : Amb} [NumberField K] (E : Geo) {u : Param} (i : u.Γ ≃+ Grid u.D)

def gridAuto (g : AutC) : Grid u.D ≃+ Grid u.D :=
  { (E.auto g).toEquiv.subtypeEquiv (fun _ => (E.auto_grid g).symm) with
    map_add' := fun x y => Subtype.ext (map_add (E.auto g) x.val y.val) }

def action (σ : Gal(K/ℚ)) : u.Γ ≃+ u.Γ :=
  i.trans ((gridAuto E (above σ)).trans i.symm)

lemma action_def (σ : Gal(K/ℚ)) (t) :
    (i (action E i σ t)).val = E.auto (above σ) (i t) :=
  congrArg Subtype.val (i.apply_symm_apply _)

lemma action_eq (hD : grid u.D ≤ Defined E K)
    {q} (good : E.Good q) (w : FinEmb K q) (σ τ : Gal(K/ℚ))
    (h : IsInertia w (σ * τ⁻¹)) :
    action E i σ = action E i τ := by
  obtain ⟨e,rfl⟩ := padRes_surjective K q w
  obtain ⟨g,hg,hc⟩ := lift_inertia h
  have hn : ¬ q.val ∣ u.D := by
    rw [u.D_dyadic]
    exact fun hd => Nat.not_dvd_of_pos_of_lt (by decide)
      (lt_of_lt_of_le (by decide) good.1) (q.property.dvd_of_dvd_pow hd)
  have hf := Pads.unram_iff_inertia.mp (unram_gridField good hn) e g hg
  have cv := hc.mul (covers_above τ)
  rw [inv_mul_cancel_right] at cv
  refine AddEquiv.ext fun t => i.injective (Subtype.ext ?_)
  rw [action_def, action_def, (covers_above σ).auto cv (hD (i t).property), E.auto_mul]
  exact fixes_gridField.mp hf _ ((E.auto_grid _).mpr (i t).property)

end OAI.NumberTheory.ShaFiniteness.Spec
