module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TentMeasure
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Block

/-!
# Geometry of tents and centered membership

Starting with straightness on tents (and the diagonal speed),
obtain centered membership by chord duplication, hence
Pythagoras and the full single-sheet metric by tent rigidity.
Adapts Conjecture.Template.Compass (Pivot, Survey).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Screen

open OAI.NumberTheory.Transcendence.Schanuel Circuit CAT GHZ.Apartment Deck

variable [OperatorBounds] {ι : Type} {m : ValuedScale ι} {X Y : Safe m} {s : Screen m}

def Passing (s : Screen m) (X : Safe m) (z : Room s.C (s.row X)) : Prop :=
  ∃ a : Hall s.C (s.row X), z = a.point ∧ Balanced (hallO ..) a

lemma Passing.chord {z w} (hz : s.Passing X z) (hw : s.Passing X w) (t) :
    s.Passing X (chord z w t) := by
  obtain ⟨a,rfl,h⟩ := hz
  obtain ⟨b,rfl,k⟩ := hw
  exact ⟨_,(Zone.point_chord ..).symm,by simpa using h.chord k t⟩

structure Gem (s : Screen m) (x : Track X) : Prop where
  sharp : s.Sharp x
  balanced : Balanced (hallO ..) (s.cell x)

namespace Gem
variable {x x' : Track X} {y y' : Track Y}

lemma frame (h : s.Gem x) : s.InFrame x := h.sharp.frame

lemma pass (h : s.Gem x) : s.Passing X (s.view x) :=
  ⟨_,h.sharp.point.symm,h.balanced⟩

lemma of_pass (h : s.InFrame x) (k : s.Passing X (s.view x)) : s.Gem x := by
  obtain ⟨a,e,k⟩ := k
  have eq : s.display x = a.val := by rw [← h.val,e]
  exact ⟨sharp_of_cell a eq.symm, (show s.cell x = a from Track.realize_eq _ _ eq).symm ▸ k⟩

lemma zero (e : s.display x = zeroPt ..) : s.Gem x := by
  refine ⟨sharp_of_cell (hallO ..) e.symm, ?_⟩
  rw [show s.cell x = hallO .. from Track.realize_eq _ _ e]

lemma congr (h : s.Gem x) (e : s.display x = s.display x') : s.Gem x' :=
  of_pass (by rw [InFrame, ← e]; exact h.frame) (by rw [← s.view_eq e]; exact h.pass)

lemma link (h : s.Gem x) {g} (l : s.Link x y g) : s.Gem y :=
  ⟨l.sharp h.sharp, by rw [l.cell h.sharp]; exact (Anchor.run_balanced g).trans (h.balanced.run g)⟩

lemma prod (h : s.Gem x) (k : s.Gem y) : s.Gem (x.prod y) := by
  refine ⟨h.sharp.prod k.sharp, ?_⟩
  rw [← h.sharp.cell_prod k.sharp]
  change Balanced (hallO _ (s.row X ◇ s.row Y)) _
  rw [Hall.hallO_pair]
  exact h.balanced.pack k.balanced

lemma dist_prod_sq (h : s.Gem x) (h' : s.Gem x') (k : s.Gem y) (k' : s.Gem y') :
    dist (s.view (x.prod y)) (s.view (x'.prod y')) ^ 2 =
      dist (s.view x) (s.view x') ^ 2 + dist (s.view y) (s.view y') ^ 2 := by
  rw [← (h.prod k).sharp.dist (h'.prod k').sharp,
    ← h.sharp.cell_prod k.sharp, ← h'.sharp.cell_prod k'.sharp,
    ← h.sharp.dist h'.sharp, ← k.sharp.dist k'.sharp]
  exact (h.balanced.symm.trans h'.balanced).sq_pack_left ..

end Gem

/-- Tents carry straightness data. -/
structure TentGeometryLaws (s : Screen m) : Prop extends s.Floor where
  cold {X : Safe m} (hX : X.Warm) (g : Color X) : (s.camp X g).Cold

abbrev hue (X : Safe m) : Color X := fun _ => someAdd _

omit [OperatorBounds] in
lemma solo_curtain (g : Color X) {a b} (k : a ≤ b) :
    solo X g (a,b) = Track.curtainAt X a b :=
  Track.signed_eq_curtain _ _ (fun _ => k) _ _

lemma solo_diag (g : Color X) (a : ℝ) :
    s.display (solo X g (a,a)) = s.display (Track.wireAt X a) :=
  pennant_diag ..

lemma Floor.frame_wire (f : s.Floor) (hx : X.Warm) (a : ℝ) :
    s.InFrame (Track.wireAt X a) := by
  rw [InFrame, ← solo_diag (hue X)]
  exact f.frame_solo hx ..

namespace TentGeometryLaws

variable (l : s.TentGeometryLaws) (hx : X.Warm)
include l hx

lemma wire (a b : ℝ) :
    dist (s.view (Track.wireAt X a)) (s.view (Track.wireAt X b)) ^ 2 =
      X.rate * (a-b)^2 := by
  rw [← single_diag (hue X), ← single_diag (hue X), (l.cold hx _).wire]

lemma gem_wire (a : ℝ) : s.Gem (Track.wireAt X a) := by
  have h := sharp_wire (l.frame_wire hx a)
  have o := s.sharp_zero (X := X)
  refine ⟨h, ?_⟩
  rw [← s.cell_zero, Circuit.Balanced, o.cell_prod o, h.cell_prod h,
    (o.prod o).dist (h.prod h), o.dist h]
  have e (t) : s.view ((Track.wireAt X t).prod (Track.wireAt X t)) =
      s.view (Track.wireAt (X ◇ X) t) :=
    s.view_eq (s.display_wire_prod ..)
  rw [e, e, l.wire (hx.pair hx), l.wire hx, (hx.hasRate.pair hx.hasRate).rate]
  ring

variable (g : Color X)

lemma gem_double (u v : ℝ) :
    s.Gem (duo X g ((u,v),(u,v))) := by
  refine Gem.of_pass (l.frame_duo hx ..) ?_
  have w (a b) : s.Gem (duo X g ((a,a),(b,b))) :=
    ((l.gem_wire hx a).congr (solo_diag g a).symm).prod
      ((l.gem_wire hx b).congr (solo_diag g b).symm)
  refine (l.cold hx g).duplicate (l.pitch hx g).toBase (s.Passing (X ◇ X))
    (fun _ _ ha hb => ha.chord hb _) ?_ ?_ (fun a b => (w a b).pass) ?_ u v
  · intro a b h
    exact ((Gem.of_pass (l.frame_duo hx g (a,b)) h).link (s.link_swap ..)).pass
  · intro x a d h
    obtain ⟨_,r⟩ := s.has_reversal l.armed hx g
    exact ((Gem.of_pass (l.frame_duo hx g (x,(a,d))) h).link
      ((s.link_id _).prod (r _ _))).pass
  · intro a d h
    rw [l.east hx g h h]
    exact ((w a d).link (s.link_relabel ..)).pass

lemma display_zero (z : X.rate = 0) (x) :
    s.display (solo X g x) = zeroPt .. := by
  rw [← (l.frame_solo hx ..).val,
    l.agree hx (plays_solo ..) (onePos (0,0)) (Or.inl z),
    ← l.single hx, single_diag, view_zero]
  rfl

lemma gem_pos {a b : ℝ} (k : a ≤ b) : s.Gem (Track.curtainAt X a b) := by
  obtain ⟨Y,Z,hy,hz,z,-,⟨e⟩⟩ := Block.halves hx
  let c (X : Safe m) := Track.curtainAt X a b
  have d {U V} : s.display ((c U).prod (c V)) = s.display (c (U ◇ V)) :=
    s.display_curtain_prod ..
  have y : s.Gem ((c Y).prod (c Y)) := by
    rw [show c Y = _ from (solo_curtain (hue Y) k).symm]
    exact l.gem_double hy ..
  have r : s.Gem (c Z) := by
    rw [show c Z = _ from (solo_curtain (hue Z) k).symm]
    exact .zero (l.display_zero hz _ z.rate _)
  exact (((y.congr d).prod r).congr d).link (s.link_curtain e a b)

lemma gem_solo (x) : s.Gem (solo X g x) := by
  obtain ⟨a,b⟩ := x
  rcases le_total a b with h|h
  · rw [solo_curtain g h]
    exact l.gem_pos hx h
  · obtain ⟨_,r⟩ := s.has_reversal l.armed hx g
    have z : s.Gem (solo X g (b,a)) := by rw [solo_curtain g h]; exact l.gem_pos hx h
    exact z.link (r _ _)

lemma gem_pennant (b t : Drop m) : s.Gem (pennant X g b t) :=
  Gem.of_pass (l.frame hx (plays_one ..))
    (by rw [l.view_pennant hx]; exact (l.gem_solo hx g _).pass)

lemma full : (s.camp X g).Full :=
  (l.cold hx g).full (l.pitch hx g).toBase
    (fun _ _ => Gem.dist_prod_sq (l.gem_solo hx g _) (l.gem_solo hx g _)
      (l.gem_solo hx g _) (l.gem_solo hx g _))

lemma dist_pennant (b t a u : Drop m) :
    dist (s.view (pennant X g b t)) (s.view (pennant X g a u)) ^ 2 =
      X.rate / 2 * ((b.lim-a.lim)^2 + (t.lim-u.lim)^2) := by
  rw [l.view_pennant hx,l.view_pennant hx,mul_add]
  exact (l.full hx g).single ..

end TentGeometryLaws
end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Screen
