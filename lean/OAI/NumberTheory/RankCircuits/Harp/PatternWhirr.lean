/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.PatternBase
public import OAI.NumberTheory.RankCircuits.Spectral.Entry

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive

open Square NSA Growth Igneous Arena Harp Harp.Pattern
set_option synthInstance.maxSize 4096
variable (z : Archive) [z.Ukulele]
variable {I J C : NSA.Obj.{0}} {m : ℕˢ}
variable {c : ToneSpace z.E ⟶ᵢ C} {h : Book z.E J} {x : Book z.E I} {e : Ink z.E I J}
  {P Q : z.Z.Pt}

variable {a b : Line z.E}

theorem whirr_sub (ha : Soft a) (hb : Soft b) :
    z.whirr (a-b) = z.whirr a - z.whirr b := by
  rw [show a-b = a + -b by standardize; exact sub_eq_add_neg ..,
    z.whirr_add ha hb.neg,z.whirr_neg hb,sub_eq_add_neg]

theorem whirr_comm (ha : Soft a) (hb : Soft b) :
    (z.whirr a).comp (z.whirr b) = (z.whirr b).comp (z.whirr a) := by
  rw [← z.whirr_mul ha hb, ← z.whirr_mul hb ha, show a*b = b*a by standardize; exact mul_comm ..]

theorem untune {j k : HFin m} (M : heightS.Mod m) (ne : j ≠ k)
    (ha : Soft a) (hb : Soft b) (r)
    (eq : a - b = (tick z.E j - tick z.E k) * r) :
    z.whirr r = (z.whirr (tick z.E j - tick z.E k)⁻¹).comp (z.whirr a - z.whirr b) := by
  rw [← z.whirr_sub ha hb, ← z.whirr_mul
    (((soft_tick _ M _).sub (soft_tick _ M _)).inv) (ha.sub hb), eq]
  have h := tick_ne z.E ne
  congr 1
  standardize with h
  funext p; exact (inv_mul_cancel_left₀ (h p) _).symm

variable {z}

theorem Transmits.entry (t : z.Transmits a P Q) : P.Entry (z.whirr a) Q := t.noise

theorem Mellow.untune (mild : z.Mellow c P) (M : heightS.Mod m) (j k : HFin m) :
    z.Transmits (tick z.E j - tick z.E k)⁻¹ P P := by
  refine mild.transmits ?_ (((soft_tick _ M _).sub (soft_tick _ M _)).inv)
  standardize; intros; rfl

theorem Mellow.tap_in (mild : z.Mellow c P) (M : heightS.Mod m) (j : HFin m) :
    z.Transmits (Pattern.tick z.E j) P P :=
  mild.transmits (dyed_tick _ _) (soft_tick _ M _)

/-- At the empty active set the form travels freely (whirred frame). -/
theorem Mellow.start [sz : topS.Small J] (small : alto.Small I)
    (mild : z.Mellow c P) (M : heightS.Mod m)
    (high : ∀ j, z.Transmits (h j) P Q)
    (cheap : CheapBook x) (p : Tab I m) (hw : SoftInk e) (u) :
    z.Transmits (sing c h (mix x IPred.emptyP p) u e) P Q := by
  have := sz.finite
  have := small.finite
  rw [sing_unpack]
  apply Transmits.chant
  intro j
  let b := bed c (mix x IPred.emptyP p) u e
  rw [show (opack fun j => bed c (mix x IPred.emptyP p) u e j * h j) j = b j * h j by
    unfold b; standardize; rfl]
  exact (mild.transmits (dyed_bed _ _ _ _ (dyed_mix_empty _ _ _) j)
    (soft_bed _ _ _ _ small (cheap_mix cheap M _ _) hw j)).mul (high j)

variable (z)

theorem whirr_step {A T B B' X t : Line z.E} {p : Prop} [Decidable p]
    (hT : Soft T) (hB : Soft B) (hB' : Soft B') (hX : Soft X) (ht : Soft t)
    (eq : A = T + ((if p then X * B' else 0) - t * B)) :
    z.whirr A = z.whirr T +
      ((if p then (z.whirr X).comp (z.whirr B') else 0) - (z.whirr t).comp (z.whirr B)) := by
  rw [eq]
  split
  · rw [z.whirr_add hT ((hX.mul hB').sub (ht.mul hB)),
      z.whirr_sub (hX.mul hB') (ht.mul hB), z.whirr_mul hX hB', z.whirr_mul ht hB]
  · rw [z.whirr_add hT (soft_zero.sub (ht.mul hB)), z.whirr_sub soft_zero (ht.mul hB),
      whirr_zero,z.whirr_mul ht hB]

end OAI.NumberTheory.RankCircuits.Archive
