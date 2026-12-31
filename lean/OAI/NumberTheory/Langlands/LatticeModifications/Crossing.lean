module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PortRules
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Walk

/-!
# Crossing in constant visibility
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

omit [Serre.Available] in
lemma _root_.OAI.NumberTheory.Langlands.LatticeModifications.Theme.Patch.fits {i : S.Pad U}
    (pal : g ⊆ i.pal ∧ i.pal ⊆ F) (time : β.time i.tempo)
    (ok : A.OK {i.card} i.data) : A.Fits β g F i := by
  refine ⟨⟨pal, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ok⟩
  · simp
  · simpa [Stop.card] using β.valid time
  · simp
  · simpa [Stop.card] using (β.valid time).separated
  · simpa [Stop.card] using time
  · simp only [Finset.mem_singleton, forall_eq]
    exact ⟨_, pal, le_rfl, rfl⟩
  · exact ⟨_, Finset.mem_singleton_self _, rfl⟩

variable {i : S.Pad U}

omit [Serre.Available] in
lemma Years.Ground.over (h : x.Ground β p s A g F) (hi : A.Fits β g F i) :
    β.Over {i.card} F :=
  (h.era.under hi.toLayout).mono hi.pal.2

lemma Shift.Boarded.fits {n} (a : k.Boarded B i n) (hi : OnRamp b β γ A g F i) :
    B.Fits γ g F (i.roll b n) :=
  Theme.Patch.fits hi.fits.pal hi.time a.ok

omit [Serre.Available] in
lemma sector_connected (A : S.Patch) (B : T.Patch) (sub : g ⊆ F)
    (u : Seam ((A.sector U g F).zone β) ((B.sector V g F).zone γ))
    (w : u.weld F F) : u.Connected := by
  have t : u.Match F F := ⟨⟨sub,le_rfl⟩,⟨sub,le_rfl⟩,rfl,w⟩
  intro _ _ _ _ v z
  exact ⟨_,_,_,_,_,_, t,t,t,v.left.2,v.right.2,le_rfl,le_rfl,z.left.2,z.right.2,le_rfl,le_rfl⟩

namespace Shift

/-- Eligibility to move in sectors. No universal band compatibility:
the on-ramp will check destination band at the specific source. -/
structure Crossing (k : Shift x b y) (β : TempoBand U) (γ : TempoBand V)
    (p : x.Buttons) (q : y.Buttons) (s : ℕ → ℕ) (A : S.Patch) (B : T.Patch)
    (g F : Face) (r : Face → ℝ) : Prop where
  left : x.Ground β p s A g F
  right : y.Ground γ q s B g F
  ignited : k.Ignited p q
  lets : k.Lets β γ A B F r

namespace Crossing
variable {r : Face → ℝ} (h : k.Crossing β γ p q s A B g F r)
  {j : T.Pad V}
include h

private lemma c : (k.lane β γ A B g F).Connected :=
  sector_connected A B h.left.sub _ rfl

lemma air (hi : OnRamp b β γ A g F i) {n} (a : k.Boarded B i n) :
    k.Air p q s g i.data n (r g) := by
  have sy : i.card.Sync b.base (i.roll b n).card :=
    ⟨(β.valid hi.fits.in_time).sync_roll b, rfl,rfl⟩
  exact ⟨h.ignited, h.left.grown hi.fits, h.right.grown (a.fits hi), a.links,
    h.lets.rate (h.left.over hi.fits) (h.right.over (a.fits hi)) (Deck.sync_singleton sy)
      hi.fits.works a.ok h.left.ne (fun _ t => hi.fits.pal.1.trans (hi.fits.active.covers _ t))⟩

variable [CableKit]

lemma board (hi : A.Fits β g F i) : k.Boarded B i (k.board B i) := by
  have sy : i.card.Sync b.base (i.roll b (k.board B i)).card :=
    ⟨(β.valid hi.in_time).sync_roll b, rfl,rfl⟩
  obtain ⟨n,ok,t⟩ := h.ignited.stable.board (Deck.sync_singleton sy)
    (h.lets.passage (h.left.over hi)) hi.works
  exact Classical.epsilon_spec (p := k.Boarded B i) ⟨n,ok,t⟩

variable [Theme.GrowLaw]

lemma channel (l : D.BasicLaw) : D.Channel k β γ A B g F :=
  ⟨Depot.Passage.valid (p := p) (q := q) (s := s)
    ⟨h.left.proud D,h.right.proud D,h.c,h.ignited,
      fun t => ⟨r,h.lets.sub t.left.2⟩⟩ l⟩

lemma passport (l : D.BasicLaw) (hi : OnRamp b β γ A g F i) (hj : B.Fits γ g F j)
    (le : i.tempo.roll b ≤ j.tempo) :
    (D.hub x g i).Passport (D.hub y g j) (.id _) (r g) (D.dispatch k B g F i j) := by
  have t := h.board hi.fits
  have v := (l.air.passport (h.air hi t)).comp (h.right.passport l (t.fits hi) hj le)
  rw [mul_one] at v
  exact v

end Crossing
end Shift
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
