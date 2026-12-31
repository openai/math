module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Proud

/-!
# Walk at constant sight: tile cost and passport
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply Travel _root_.CategoryTheory Filter Topology
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {D : Depot K}
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
variable {β : TempoBand U} {γ : TempoBand V}
variable {A : S.Patch} {B : T.Patch} {g F : Face}

/-- Ratio-one inheritance across a square with an invertible second inclusion. -/
structure Depot.Step (D : Depot K) (U : UFrame I) (x : Years K S) (p : x.Buttons)
    (s : ℕ → ℕ) (g : Face) (m n t : S.Records)
    (f : (D.Venue U x g m).C ⟶ (D.Venue U x g n).C) : Prop where
  left : x.Incl U p s g m t 1
  right : x.Incl U p s g n t 1
  iso : IsIso (D.incl U x g n t)
  eq : f ≫ D.incl U x g n t = D.incl U x g m t

lemma Depot.Step.passport {m n t f} (h : D.Step U x p s g m n t f) (l : D.BasicLaw) :
    (D.Venue U x g m).Passport (D.Venue U x g n) (.id _) 1 f := by
  apply (l.base.incl h.right).cancel (l.base.incl h.left).safe
  rw [h.eq, one_mul]
  exact l.base.incl h.left

namespace Years.Ground
variable [Theme.GrowLaw]
variable (h : x.Ground β p s A g F) (l : D.BasicLaw) {i j : S.Pad U}
include h l

private lemma along {n} (t : ((A.sector U g F).zone β).Tile i j n) :
    D.Step U x p s g i.data j.data n
      (((D.fleet U x).tram.see (fun _ => g)).direct i j n) := by
  have v := h.proud D
  have pv := v.valid.pair_active t.toLink
  have iso := (v.tram l).tile_tgt_iso t
  refine ⟨v.incl t.inc₁ t.src.active pv, v.incl t.inc₂ (v.valid.tgt_active t.toLink) pv, iso, ?_⟩
  have e : ((D.fleet U x).tram.see (fun _ => g)).enter i.face j.face j.data = 𝟙 _ :=
    l.base.enter_id (h.grown t.tgt)
  rw [Tram.direct_eq,e,Category.comp_id]
  exact Tram.along_incl iso

lemma step {n} (t : ((A.sector U g F).zone β).Tile i j n) :
    D.Step U x p s g i.data j.data n (D.walk x A g F i j) := by
  rw [(h.tracks l).edge t]
  exact along h l t

lemma passport (hi : A.Fits β g F i) (hj : A.Fits β g F j) (a : i.tempo ≤ j.tempo) :
    (D.hub x g i).Passport (D.hub x g j) (.id _) 1 (D.walk x A g F i j) := by
  refine Tram.Road.rec (motive := fun i j f _ =>
    (D.hub x g i).Passport (D.hub x g j) (.id _) 1 f)
    (edge := fun t => (along h l t).passport l)
    (refl := fun _ => .refl _)
    (symm := ?_) (trans := ?_) ((h.tracks l).road hi hj a)
  · intro i j f _ _ _ p
    have := p.inv
    rw [inv_one] at this
    exact this
  · intro i j k f e _ _ p q
    have := p.comp q
    rw [one_mul] at this
    exact this

end Years.Ground
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
