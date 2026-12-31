module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Junction.Span
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Candidate.Ripe.Lift
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Split

/-! Joint row arrows uniquely form a second positive panel. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory Supply PIT Emission Cuisine DG Rees

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
    [Serre.Available.{0}]
    {h : Perch x U F G m} {M : Type} [GeneralizedBooleanAlgebra M]
    {t : Trolley h M}
    {D : Stand.Gleaner x U m} {n : Tint t → XNick h M}
    {r : Gilt t → Row M h.Y.Obj}
    (d : Relay t D) (l : ∀ a, LY a (r a)) (s : ∀ q, StampX q (n q))

def seeEnh (h : Perch x U F G m) (D : Stand.Gleaner x U m) (q : h.tY.Packet) :=
  (h.tY.atPacket _ q).enh.comp (h.glanceY D).rep

lemma seeEnh_h (q : h.tY.Packet) : (seeEnh h D q).h = seeY h D q := by
  rw [seeEnh, DGCat.Obj.comp_h, Strict.enh_h]
  rfl

namespace Relay

-- Keep high-level observations (on positive panels and in the metal) opaque for speed.
attribute [local irreducible] DGCat.instCategoryObj Rees.Aisle.glance seeY

section
attribute [local irreducible] DGCat.instPreadditiveObj tw panel seedPanel Row.mapHom Junction.span

variable {a b : Gilt t}

@[instance_reducible]
def island : Candidate (X := Gilt t) (fun q : Tint t => Row.mapF (M := M) (seeY h D q.1)) where
  obj := r
  target q := portico t D (n q)
  iso q a := d.junction.some.span (s q) (l a)
  faith {a b f g} := d.faith (l a) (l b) f g

lemma go (g : Shift a b) :
    ∃ f : r a ⟶ r b, (d.island l s).Matches g.hom f ∧ MovedY (l a) (l b) g f.src := by
  obtain ⟨u, m⟩ := d.move (l _) (l _) g
  obtain ⟨f,rfl⟩ := d.pass (l _) (l _) u fun q => d.junction.some.seen_pass (s q) m
  exact ⟨f, fun q => d.junction.some.spans (s q) d f m, m⟩

lemma ripe (c : Clear t) : (d.island l s).Ripe := by
  intro a b f
  let (q : Tint t) : (seeY h D q.val).Additive := by
    rw [← seeEnh_h]
    infer_instance
  rcases split c.hinge f with hx | ⟨g,rfl⟩
  · exact ⟨0, Candidate.matches_zero (fun q =>
      (panel_bi (sill t) ((n q).post (lookX h D))).zero_of_s f hx)⟩
  obtain ⟨u,hu,_⟩ := d.go l s g
  exact ⟨u,hu⟩

def post (c : Clear t) : YSeal (Candidate.Ripe.make (d.ripe l s c)) where
  letY := l
  move g := by
    obtain ⟨u, hu, m⟩ := d.go l s g
    rwa [(Candidate.Ripe.matches_map (d.ripe l s c) _).uniq hu]

end
include d l s
lemma moor [MoritaLaw] (c : Clear t) :
    ∃ y, Nonempty (StampY t y) := by
  obtain ⟨y, ⟨i⟩⟩ := Candidate.Ripe.aisle (r := sill t) (w := fun q : Tint t => seeY h D q.1)
    (d.ripe l s c) c.sill (fun q => seeEnh h D q.1)
    (funext fun q => seeEnh_h q.1) d.detect (fun a b => d.quiet (l a) (l b))
    (fun q a b => d.quietSeen (l a) (l b) q) (fun q => panel_good (sill t) ((n q).post (lookX h D)))
  exact ⟨y, ⟨(d.post l s c).back i⟩⟩

end Relay
end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
