module

public import OAI.NumberTheory.Langlands.AG.Picked
public import OAI.NumberTheory.Langlands.Axis
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Chip

/-!
# Reeds for slots and the roll-down maps
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Set _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R} {a : ℕ} {q r s : Eon}

lemma Reed.Map.eq_of_picked {l : ℕ} {Z : Space R.k} {f : Z ⟶ S.atlas l}
    {P : (S.gd l).Action f} {r : Reed S} {α : Type} {u v : r.Map (Reed.palette P α)}
    (h : ∀ ⦃A : R.Alg⦄, IsField A → ∀ (x : r.Y A) z d,
      palette.Picked (u.f.app x) z d ↔ palette.Picked (v.f.app x) z d) :
    u = v := by
  have : u.f = v.f :=
    palette.hom_ext_picked (hom_ext fun _ x => (u.base x).trans (v.base x).symm) h
  cases u
  cases v
  cases this
  rfl

namespace Eon.Valid

abbrev project (h : q.Valid S a) (i : R.I) : h.piece i ⟶ S.atlas q.l :=
  pb.snd ..

abbrev reed (h : q.Valid S a) (i : R.I) (α : Type) : Reed S :=
  Reed.palette (h.ppAct i) α

abbrev layer (h : q.Valid S a) (i : R.I) (α : Type) : Layer S :=
  (h.reed i α).layer

abbrev band (h : q.Valid S a) (i : R.I) (α : Type) : Set (h.reed i α).Y.Pt :=
  palette.cap (h.project i) α

def Rolls (h : q.Valid S a) (h' : r.Valid S a) (e : q ≤ r) (i : R.I)
    {α β : Type} (c : β → Option α)
    (u : (h'.reed i β).Map (h.reed i α)) : Prop :=
  ∀ ⦃A : R.Alg⦄, IsField A → ∀ (x : (h'.reed i β).Y A) z d,
    palette.Picked (u.f.app x) z d ↔
      ∃ w b, palette.Picked x w b ∧ (h.lower h' e i).app w = z ∧ c b = some d

end Eon.Valid

class ReelBase (R : Roster) : Prop where
  branch {S : Shape R} {q : Eon} {a : ℕ} (h : q.Valid S a) (i : R.I) :
    Branch (h.project i)
  clear {S : Shape R} {q : Eon} {a : ℕ} (h : q.Valid S a) (i : R.I) :
    ClearGlass (h.ppAct i)
  closed {S : Shape R} {q : Eon} {a : ℕ} (h : q.Valid S a) (i : R.I) (α : Type) [Finite α] :
    IsClosed (h.band i α)
  exists_roll {S : Shape R} {a : ℕ} {q r : Eon} (h : q.Valid S a)
    (h' : r.Valid S a) (e : q ≤ r) (i : R.I)
    {α β : Type} [Finite α] [Finite β] (c : β → Option α) :
    ∃ u, h.Rolls h' e i c u

namespace Eon.Valid

alias branch := ReelBase.branch
alias clear := ReelBase.clear
alias band_closed := ReelBase.closed

variable (h : q.Valid S a) (h' : r.Valid S a) (e : q ≤ r) (i : R.I)

lemma band_stable (α : Type) : (h.reed i α).act.gd.Stable (h.band i α) := by
  have p := (palette.stable_cap (h.ppAct i) α).preimage
    (Reed.repeatMap (palette.action (h.ppAct i) α))
  intro x
  specialize p x
  rw [mem_preimage, mem_preimage, ptMap_id, ptMap_id] at p
  exact p

variable [ReelBase R]

lemma reed_valid (α : Type) [Finite α] : (h.reed i α).Valid :=
  (h.clear i).palette α

def roll {α β : Type} [Finite α] [Finite β] (c : β → Option α) :
    (h'.reed i β).Map (h.reed i α) :=
  (ReelBase.exists_roll h h' e i c).choose

lemma rolls_roll {α β : Type} [Finite α] [Finite β] (c : β → Option α) :
    h.Rolls h' e i c (h.roll h' e i c) :=
  (ReelBase.exists_roll h h' e i c).choose_spec

def down (α : Type) [Finite α] : (h'.reed i α).Map (h.reed i α) :=
  h.roll h' e i some

def fold {α β : Type} [Finite α] [Finite β] (c : β → Option α) :
    (h.reed i β).Map (h.reed i α) :=
  h.roll h le_rfl i c

variable {α β : Type} [Finite α] [Finite β]

lemma picked_down {A : R.Alg} (hA : IsField A) (x : (h'.reed i α).Y A) z d :
    palette.Picked ((h.down h' e i α).f.app x) z d ↔
      ∃ w, palette.Picked x w d ∧ (h.lower h' e i).app w = z := by
  unfold down
  rw [h.rolls_roll h' e i some hA]
  simp

lemma picked_fold (c : β → Option α) {A : R.Alg} (hA : IsField A) (x) z d :
    palette.Picked ((h.fold i c).f.app (A := A) x) z d ↔
      ∃ b, palette.Picked x z b ∧ c b = some d := by
  unfold fold
  rw [h.rolls_roll h le_rfl i c hA]
  simp

variable (α)

lemma down_refl : h.down h le_rfl i α = Reed.Map.refl _ := by
  apply Reed.Map.eq_of_picked
  intro A hA x z d
  simpa [Reed.Map.refl] using h.picked_down h le_rfl i hA x z d

lemma down_trans (h'' : s.Valid S a) (e' : r ≤ s) :
    (h'.down h'' e' i α).trans (h.down h' e i α) = h.down h'' (e.trans e') i α := by
  apply Reed.Map.eq_of_picked
  intro A hA x z d
  simp only [Reed.Map.trans, comp_app]
  rw [h.picked_down h' e i hA, h.picked_down h'' _ i hA]
  simp [h'.picked_down h'' e' i hA, ← comp_app]
  rw [h.lower_lower]

lemma down_band :
    ptMap (h.down h' e i α).f ⁻¹' h.band i α = h'.band i α := by
  refine Subset.antisymm (palette.preimage_cap_subset _ ?_) (palette.cap_subset ?_)
  · intro A hA x z d hx
    obtain ⟨_,hy,_⟩ := (h.picked_down h' e i hA x z d).mp hx
    exact hy.cap
  · intro A hA x z d hx p
    rw [mem_preimage, ptMap_point]
    exact ((h.picked_down h' e i hA x _ d).mpr ⟨_,hx,rfl⟩).cap p

variable {α}

lemma fold_band (c : β → Option α) :
    ptMap (h.fold i c).f ⁻¹' h.band i α ⊆ h.band i β := by
  apply palette.preimage_cap_subset
  intro A hA x z d hx
  obtain ⟨_,hy,_⟩ := (h.picked_fold i c hA x z d).mp hx
  exact hy.cap

end Eon.Valid
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
