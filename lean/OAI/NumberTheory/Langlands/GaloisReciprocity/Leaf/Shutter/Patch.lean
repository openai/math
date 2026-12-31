module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Charge
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Sky.SlabLaw
public import OAI.NumberTheory.Langlands.Profile.Crossing
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.Profile.InteractionLemmas

/-! Mask crossings. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Shutter

open _root_.MeasureTheory

variable {K : Sky} (X : Shape K) {p q : Shutter K}

/-- The scalar packet on a mask. -/
def patch (p : Shutter K) (X : Shape K) := (p.shape X).thick

theorem patch_le (p : Shutter K) : p.patch X ≤ X.thick := by
  intro z; by_cases h : z ∈ p.set <;> simp [patch, h]

theorem patch_mem {z} (h : p.patch X z ≠ 0) : z ∈ p.set := by
  by_contra hz
  simp [patch,hz] at h

theorem patch_add (hd : Disjoint p.set q.set) :
    p.patch X + q.patch X = (p ⊔ q).patch X := by
  ext z
  simpa [patch] using (congrFun (Set.indicator_union_of_disjoint hd X.thick) z).symm

theorem patch_disjoint (hd : Disjoint p.set q.set) :
    Disjoint (Function.support (p.patch X)) (Function.support (q.patch X)) :=
  hd.mono (fun _ => patch_mem X) (fun _ => patch_mem X)

theorem patch_mass (p : Shutter K) : (p.patch X).mass ≤ X.thick.mass :=
  Profile.mass_le_mass (p.patch_le X)

theorem patch_pair (hd : Disjoint p.set q.set) :
    (p.patch X).mass + (q.patch X).mass ≤ X.thick.mass := by
  rw [← Profile.mass_add, patch_add X hd]; exact patch_mass ..

def crossing (X : Shape K) (p q : Shutter K) := (p.patch X).crossing (q.patch X)

theorem crossing_support {z} (hz : crossing X p q z ≠ 0) :
    ∃ a, p.patch X a ≠ 0 ∧ q.patch X (a * z) ≠ 0 := by
  by_contra! h
  apply hz
  exact Profile.interaction_eq_zero _ _ (.of_forall fun a => or_iff_not_imp_left.mpr (h a))

theorem crossing_add (hd : Disjoint p.set q.set) :
    crossing X (p ⊔ q) (p ⊔ q) =
      crossing X p p + crossing X p q + (crossing X q p + crossing X q q) := by
  ext z
  simp only [crossing, Profile.add_apply, ← patch_add X hd, Profile.crossing_apply]
  rw [Profile.interaction_add_left, Profile.interaction_add_right,
    Profile.interaction_add_right]
  rfl

variable {S : Static} {F : Surface K S} (hf : F.SlotLaw) {X}

include hf

theorem charge_eq (hx : X.Regular) (hp : (p.shape X).Regular) (A : Alphabet) :
    charge (p.cut (⊤ : (F.slot X).Cut A)) =
      K.slotIntercept (p.patch X) + X.otherMass * X.side.mass (p.patch X) := by
  rw [charge_scalar hf p hx hp]
  rcases X with ⟨s,f⟩
  cases s <;>
    simp [Sky.slotIntercept, patch, Shape.energy, Shape.spread,
      Shape.mass, Shape.otherMass, shape] <;> ring

theorem defect_eq (hd : Disjoint p.set q.set)
    (hx : X.Regular) (hp : (p.shape X).Regular) (hq : (q.shape X).Regular)
    (hw : ((p ⊔ q).shape X).Regular) (A : Alphabet) :
    defect (p.cut (⊤ : (F.slot X).Cut A)) (q.cut ⊤) =
      K.slotIntercept (p.patch X) + K.slotIntercept (q.patch X) -
      K.slotIntercept (p.patch X + q.patch X) := by
  rw [defect, ← sup_cut _ _ hf, charge_eq hf hx hp, charge_eq hf hx hq,
    charge_eq hf hx hw, ← patch_add _ hd, Side.mass_add]
  ring

end OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Shutter
