module

public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Witness
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesBook

/-!
# Secant comparison for affordable witnesses
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Capsule
open Filter
set_option autoImplicit false
universe u
variable {I : Type u} {U : UFrame I} [GenericKit.{0}] [Serre.Available.{u}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {sites : I → Type*} {c : Capsule C sites} {v : Viewport U}

theorem Witness.le_gap {s : Set (Σ i, sites i)} {a b y}
    (w : c.Witness v s a b y) (hab : a ≤ b) (hv : c.Valid U)
    {x} (h : (c.book hv v).book.surface.Covers x (U.sees s) (fun _ => b)) :
    y ≤ gap x (lower (b-a) x) := by
  classical
  let B := c.book hv v
  obtain ⟨K, hw⟩ := w
  obtain ⟨l, hl⟩ := U.eventually_exists.mp hw
  let t := {z : Σ i, sites i | z ∈ s ∧ z.2 ∈ l z.1}
  have ht : B.Writes t := (c.writes_iff hv v t).mpr
    ⟨K, hl.mono fun _ hi => ⟨_,fun _ hx => hx.2,hi.2.1⟩⟩
  let p := t.indicator fun _ => b
  have fp : B.book.Files p := B.book.files_tab ht b

  have le : B.book.take p ≤ x := OrderSheet.covers_sees.mp h ht (fun _ hz => hz.1)
  refine le_trans (b := gap (B.book.take p) (lower (b-a) (B.book.take p))) ?_ ?_
  swap
  · simpa only [clip_eq_gap, sup_bot_eq] using clip_mono_left le ⊥ (b-a)
  have hd := sub_nonneg.mpr hab
  rw [← fp.take_sub hd]
  apply ge_of_tendsto ((B.shows_take fp).gap (B.shows_take (fp.sub hd)))
  filter_upwards [hl] with i hi
  apply (le_div_iff₀ ((c.sound v).scale_pos i)).mpr
  have pos (z : sites i) (hz : 0 < p ⟨i,z⟩) : z ∈ l i := by
    by_cases hm : Sigma.mk i z ∈ t
    · exact hm.2
    · simp [p,hm] at hz
  have eq (z : sites i) (hz : z ∈ l i) : p ⟨i,z⟩ = b :=
    t.indicator_of_mem ⟨hi.1 z hz,hz⟩ _
  rw [B.basket_eq _ _ pos, B.basket_eq _ _ (fun z hz => pos z (hd.trans_lt (sub_pos.mp hz)))]
  refine le_trans hi.2.2 (le_of_eq (congrArg₂ gap (Finset.sup_congr rfl ?_) (Finset.sup_congr rfl ?_)))
  · intro z hz
    rw [eq z hz]
    rfl
  · intro z hz
    rw [eq z hz, sub_sub_cancel]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Capsule
