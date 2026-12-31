module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedLoft
public import OAI.NumberTheory.Langlands.LatticeModifications.Acyclic
public import OAI.NumberTheory.Langlands.AG.Op.RightFactor

/-! Definition of marker orientation by stabilization. -/

@[expose] public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.uBranch
open AG Space
noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
  [PerfectRing k p] {n : ℕ} {E : Type} {σ : Equiv.Perm E}
  {w : List (Step n E)} {X : Space k}

variable {f : X ⟶ marked p k σ w}
  [BM (Space k)] [Biv (Space k)] [JetOrientation p k n E]
  {a t l u : ℕ}
  (r : MarkRange w a t l) (hf : marked.MapsBounded f a)
  (s : (l : ℕ∞) + a + a ≤ u) (e : (t : ℕ∞) ≤ u)

variable (l f) in
def joist (e : (t : ℕ∞) ≤ u) : Op (pb.snd (isoJet.lower e) (tagKey t l f)) :=
  (isoJet.orientLower ..).base (pb.isPullback ..)

variable [Finite E]

def rafter : Op (pane r hf s e) :=
  (isoJet.orientLower ..).base (loft_pb ..)

def roof : Op (pb.snd (isoJet.lower e) (tagKey t l f) ≫ portal ..) :=
  (isoBundle.orient ..).thenAs (rafter r hf s e) (pane_base ..)

def floor (e : (t : ℕ∞) ≤ u) : Op (portal t l f) :=
  (joist f l e).rdivide rfl (roof r hf s e)


variable {a' : ℕ}

-- No dependence on auxiliary radius.
lemma floor_eq (r' : MarkRange w a' t l) (hf' : marked.MapsBounded f a')
    (s' : (l : ℕ∞) + a' + a' ≤ u) :
    floor r hf s e = floor r' hf' s' e := by
  rfl

omit [Finite E] in
include r in
lemma stage_le : (l : ℕ∞) + a + a ≤ (↑(l+l : ℕ)) :=
  calc
    _ = (l : ℕ∞) + (a + a) := add_assoc ..
    _ ≤ l + l := add_le_add le_rfl (r.room.trans r.le)
    _ = _ := (Nat.cast_add ..).symm

omit [Finite E] in
include r in
lemma level_le : (t : ℕ∞) ≤ (↑(l+l : ℕ)) := r.le.trans (Nat.cast_le.mpr (by omega))

open Classical in
variable (p k n E) in
@[instance_reducible] def canonical : MarkerOrientation p k n E where
  orient {_} {w} t l {_} f :=
    if h : ∃ a, MarkRange w a t l ∧ marked.MapsBounded f a then
      floor h.choose_spec.1 h.choose_spec.2 (stage_le h.choose_spec.1) (level_le h.choose_spec.1)
    else 0

variable (p k n E) in
class LoftLaw [MarkerOrientation p k n E] : Prop where
  formula {σ : Equiv.Perm E} {w : List (Step n E)} {X : Space k}
    {f : X ⟶ marked p k σ w} {a t l : ℕ}
    (r : MarkRange w a t l) (hf : marked.MapsBounded f a) :
    orient t l f = floor r hf (stage_le r) (level_le r)

attribute [local instance] canonical

lemma loftLaw : LoftLaw p k n E := by
  constructor
  intro σ w X f a t l r h
  unfold orient canonical
  dsimp
  rw [dite_eq_left (show ∃ a, MarkRange w a t l ∧ marked.MapsBounded f a from ⟨_,r,h⟩)]
  exact floor_eq ..

end
end OAI.NumberTheory.Langlands.LatticeModifications.uBranch

