module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps

/-! Cutting the slot at a Borel mask. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf

open Set _root_.MeasureTheory

@[ext] structure Shutter (K : Sky) where
  set : Set K.Z
  meas : MeasurableSet set

namespace Shutter

variable {K : Sky}

instance : Top (Shutter K) := ⟨⟨univ, .univ⟩⟩
instance : Bot (Shutter K) := ⟨⟨∅, .empty⟩⟩
instance : Max (Shutter K) := ⟨fun p q => ⟨p.set ∪ q.set, p.meas.union q.meas⟩⟩
instance : Min (Shutter K) := ⟨fun p q => ⟨p.set ∩ q.set, p.meas.inter q.meas⟩⟩

variable (p q : Shutter K) (X : Shape K)

@[simp] theorem set_top : (⊤ : Shutter K).set = univ := rfl
@[simp] theorem set_bot : (⊥ : Shutter K).set = ∅ := rfl
@[simp] theorem set_sup : (p ⊔ q).set = p.set ∪ q.set := rfl
@[simp] theorem set_inf : (p ⊓ q).set = p.set ∩ q.set := rfl

def shape : Shape K := ⟨X.side, X.thick.restrict p.meas⟩

@[simp] theorem thick (z) : (p.shape X).thick z = p.set.indicator X.thick z := rfl

theorem mask : (p.shape X).Mask X :=
  .of_forall fun z => by by_cases h : z ∈ p.set <;> simp [h]

variable {S : Static} {F : Surface K S} {X} {A : Alphabet}

/-- The cut on this mask, in the same ambient slot. -/
def cut (x : (F.slot X).Cut A) : (F.slot X).Cut A :=
  F.into (p.mask X).starts ⊤ ⊓ x

variable (hf : F.SlotLaw) (x y : (F.slot X).Cut A)

theorem cut_le : p.cut x ≤ x := inf_le_right

theorem cut_mono : Monotone (p.cut (A := A) (F := F) (X := X)) :=
  fun _ _ h => inf_le_inf le_rfl h

theorem cut_inf : p.cut (x ⊓ y) = p.cut x ⊓ p.cut y := by
  simp only [cut]
  rw [← inf_assoc, ← inf_assoc, inf_right_comm _ x (F.into _ ⊤), inf_idem]

@[simp] theorem cut_top :
    p.cut (⊤ : (F.slot X).Cut A) = F.into (p.mask X).starts ⊤ := inf_top_eq _

include hf

theorem cut_into :
    p.cut x = F.into (p.mask X).starts ((F.res (p.mask X)).cut x) :=
  (hf.into_crop _ _).symm

theorem occ_cut :
    ∀ᵐ z ∂K.κ, F.occ (p.cut x) z = p.set.indicator (F.occ x) z := by
  let y := (F.crop (p.mask X).starts).cut x
  rw [p.cut_into hf]
  filter_upwards [hf.occ_crop (p.mask X).starts x, hf.occ_into (p.mask X).starts y, hf.occ_le y]
    with z hc hi hy
  refine hi.trans ?_
  by_cases h : z ∈ p.set
  · rw [indicator_of_mem h]
    exact hc (by simp [h])
  rw [indicator_of_notMem h]
  exact le_antisymm (hy.trans (by simp [h])) ((F.occ y).nonneg_apply z)

private theorem occ_ext {x y : (F.slot X).Cut A} (h : x ≤ y)
    (he : ∀ᵐ z ∂K.κ, F.occ y z ≤ F.occ x z) : x = y := by
  apply hf.eq_of_len h
  rw [hf.len_eq, hf.len_eq]
  exact (X.side.mass_congr ((he.and (hf.occ_mono h)).mono fun _ k => le_antisymm k.1 k.2)).le

/-- A cut carried by the mask. -/
def Carries : Prop := ∀ᵐ z ∂K.κ, z ∉ p.set → F.occ x z ≤ 0

theorem carries_cut : p.Carries (p.cut x) :=
  (p.occ_cut hf x).mono fun _ h hz => by rw [h, indicator_of_notMem hz]

variable {p q x y}

omit hf in
theorem Carries.subset (h : p.Carries x) (hp : p.set ⊆ q.set) : q.Carries x :=
  h.mono fun _ h hz => h (fun hh => hz (hp hh))

theorem Carries.mono (h : p.Carries x) (hy : y ≤ x) : p.Carries y :=
  ((hf.occ_mono hy).and h).mono fun _ h hz => h.1.trans (h.2 hz)

theorem Carries.cut (h : p.Carries x) : p.cut x = x := by
  apply occ_ext hf (p.cut_le x)
  filter_upwards [h, p.occ_cut hf x] with z hz e
  rw [e]
  by_cases h : z ∈ p.set
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h]; exact hz h

theorem Carries.le (h : p.Carries x) (hy : x ≤ y) : x ≤ p.cut y :=
  (h.cut hf).symm.le.trans (p.cut_mono hy)

theorem Carries.disjoint (hx : p.Carries x) (hy : q.Carries y)
    (hd : Disjoint p.set q.set) : x ⊓ y = ⊥ := by
  symm
  apply occ_ext hf bot_le
  filter_upwards [hx.mono hf (inf_le_left (b := y)), hy.mono hf (inf_le_right (a := x)),
    hf.occ_bot (X := X) (A := A)] with z hp hq e
  rw [e]
  by_cases h : z ∈ p.set
  · exact hq (Set.disjoint_left.mp hd h)
  · exact hp h

variable (x)

theorem cut_subset (h : p.set ⊆ q.set) : p.cut x ≤ q.cut x :=
  ((p.carries_cut hf x).subset h).le hf (p.cut_le x)

theorem top_cut : (⊤ : Shutter K).cut x = x :=
  Carries.cut hf (.of_forall fun z h => (h (mem_univ z)).elim)

theorem bot_cut : (⊥ : Shutter K).cut x = ⊥ := by
  symm
  apply occ_ext hf bot_le
  filter_upwards [occ_cut ⊥ hf x, hf.occ_bot (X := X) (A := A)] with z h e
  simp [h,e]

variable (p q)

theorem inf_cut : (p ⊓ q).cut x = p.cut (q.cut x) := by
  have h : (p ⊓ q).cut x ≤ p.cut (q.cut x) :=
    (((p ⊓ q).carries_cut hf x).subset inter_subset_left).le hf
      (cut_subset hf x inter_subset_right)
  apply occ_ext hf h
  filter_upwards [(p ⊓ q).occ_cut hf x, p.occ_cut hf (q.cut x), q.occ_cut hf x] with z e f g
  rw [e, f]
  by_cases h : z ∈ p.set
  · rw [indicator_of_mem h, g]
    by_cases g : z ∈ q.set
    · rw [indicator_of_mem g, indicator_of_mem (show z ∈ (p ⊓ q).set from ⟨h,g⟩)]
    · rw [indicator_of_notMem g, indicator_of_notMem (show z ∉ (p ⊓ q).set from fun e => g e.2)]
  simp [indicator, h]

theorem sup_cut : (p ⊔ q).cut x = p.cut x ⊔ q.cut x := by
  symm
  apply occ_ext hf (sup_le (cut_subset hf x subset_union_left) (cut_subset hf x subset_union_right))
  filter_upwards [(p ⊔ q).occ_cut hf x, p.occ_cut hf x, q.occ_cut hf x,
    hf.occ_mono (le_sup_left (a := p.cut x) (b := q.cut x)),
    hf.occ_mono (le_sup_right (a := p.cut x) (b := q.cut x))]
    with z e a b ha hb
  rw [e]
  by_cases h : z ∈ (p ⊔ q).set
  · rw [indicator_of_mem h]
    rcases h with h | h
    · rwa [a, indicator_of_mem h] at ha
    · rwa [b, indicator_of_mem h] at hb
  rw [indicator_of_notMem h]
  exact Profile.nonneg_apply _ _

theorem cut_disjoint (hd : Disjoint p.set q.set) (y : (F.slot X).Cut A) :
    p.cut x ⊓ q.cut y = ⊥ :=
  (p.carries_cut hf x).disjoint hf (q.carries_cut hf y) hd

end Shutter
end OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf
