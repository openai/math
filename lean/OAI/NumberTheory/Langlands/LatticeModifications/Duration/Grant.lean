module

public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Profit
public import OAI.NumberTheory.Langlands.CForm.Chip
public import OAI.NumberTheory.Langlands.Velocity
public import OAI.NumberTheory.Langlands.CTensor
public import OAI.NumberTheory.Langlands.TensorSb
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
## Saturation granted over generic cuts

A *gate* condition on local lattices `x ≤ o` and generic cut U:
restriction of x to U contains restriction of o.
Here `o` is typically the integral model.
This property is preserved under taking tensor rectangles.
Also we have the gate condition for any `clip` of a straightened
point minus the price; on the price-or-higher subobject.

Thus an array offer contains the ideal chip on the rectangle.
No estimate, top atom continuity or margin is needed for this
containment. (For recorded paths not equal to straightened paths,
we can use auxiliary offers dominating both.)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Duration

open scoped Ac
open EBT CForm

universe u
section
variable [GenericKit.{u}]
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {P Q : FG C}

def Grants (o x : CForm P) (U : Sb P) : Prop :=
  restrict U.incl_monic o ≤ restrict U.incl_monic x

namespace Grants

open CategoryTheory.Langlands

variable {o x y : CForm P} {U : Sb P}

theorem mono (h : Grants o x U) (k : x ≤ y) : Grants o y U :=
  le_trans h (mono_restrict _ k)

theorem of_range {i : Mor Q P} (hi : i.Monic) (hr : U ≤ i.range)
    (h : restrict hi o ≤ restrict hi x) : Grants o x U :=
  restrict_le_of _ hi (by rwa [Sb.range_incl]) h

theorem reframe (e : IsoA P Q) (h : Grants o x U) :
    Grants (reframe e o) (reframe e x) (e.hom.push U) := by
  have hi := U.incl_monic.seq e.hom_monic
  apply of_range hi (by simp [Mor.range_seq])
  rw [le_restrict, integral_to_reframe]
  simp only [Mor.seq_assoc, e.hom_inv, Mor.seq_aid]
  rw [← le_restrict U.incl_monic]
  refine le_trans ?_ h
  rw [le_restrict]
  have k := integral_restrict_self hi (CForm.reframe e o)
  rw [integral_to_reframe, Mor.seq_assoc, e.hom_inv, Mor.seq_aid] at k
  exact k

theorem tensor [LocalCore C] [SemTensor C] [TailTensor C]
    {o' x' : CForm Q} {U' : Sb Q} (h : Grants o x U) (k : Grants o' x' U') :
    Grants (tensor o o') (tensor x x') (U.tensor U') := by
  have h₁ := (tLeft_exact U.obj).map_monic U'.incl_monic
  have h₂ := (tRight_exact Q).map_monic U.incl_monic
  apply of_range (h₁.seq h₂)
  · rw [Sb.tensor, ← wl_seq_wr]
    exact le_rfl
  rw [← restrict_seq h₁ h₂, ← restrict_seq h₁ h₂,
    ← restrict_tensor _ _ U.incl_monic, ← restrict_tensor _ _ U.incl_monic,
    ← tensor_restrict _ _ U'.incl_monic, ← tensor_restrict _ _ U'.incl_monic]
  unfold Grants at h k
  refine le_trans (b := CForm.tensor (restrict U.incl_monic x) (restrict U'.incl_monic o')) ?_ ?_
  · rw [← sup_eq_right, ← sup_tensor, sup_eq_right.mpr h]
  · rw [← sup_eq_right, ← tensor_sup, sup_eq_right.mpr k]

variable {L : LForm P}

theorem chip_packet {o x : L.Cell} (h : Grants o.val x.val U) (d : ℝ) :
    chip o.val U d ≤ (packet o x d).val := by
  change _ ≤ (eshift x.val d ⊔ o.val)
  rw [chip_le]
  refine ⟨le_sup_right, le_trans ?_ (mono_restrict _ le_sup_left)⟩
  rw [restrict_eshift, restrict_eshift, eshift_le_eshift]
  exact h

theorem velocity [VelocityKit.{u}] (o : L.Cell) (F : Score2 (Sb P)) (s : ℝ)
    {t : ℝ} (ht : 0 < t) (b : ℝ) :
    Grants o.val (clip o (shift ((L.velocity F).ray o t) (-(s * t))) b).val (F.ge s) := by
  change Grants _ (eshift o.val (-b) ⊔ (eshift ((L.velocity F).ray o t).val (-(s*t)) ⊓ o.val)) _
  refine mono ?_ le_sup_right
  rw [Grants, restrict_inf, le_inf_iff, and_iff_left le_rfl,
    LForm.velocity_ray_val, restrict_eshift]
  rw [← eshift_le_eshift _ _ (s * t), eshift_add, neg_add_cancel, eshift_zero]
  apply restrict_advance
  simp [Score.ge_scale _ ht, ht.ne']

end Grants

end
section

open BF BL FB

variable {C : Ac.{u}} [Abel C] [Tau C]
variable {A : FB C} {d : ℝ}

theorem recover_sup (hd : 0 ≤ d) (S T : Sb (win d A)) :
    ofSb (S ⊔ T) = ofSb S ⊔ ofSb T :=
  congrArg Subtype.val (OrderIso.map_sup ((baseLayer A d).intervalIso (floor_le A hd)) S T)

theorem recover_tau (hd : 0 ≤ d) (S : Sb (win d A)) {t : ℝ} (ht : 0 ≤ t) :
    ofSb ((tau t _).push S) = (ofSb S).move (-t) ⊔ (BL.base A).move (-d) := by
  rw [← win_tau, ofSb_push hd, bd_tau, ← tauIso_hom ht]
  refine eq_of_forall_ge_iff fun L => ?_
  rw [BF.push_le, sup_le_iff, ← BF.act_le, act_tauIso]

end

end OAI.NumberTheory.Langlands.LatticeModifications.Duration
