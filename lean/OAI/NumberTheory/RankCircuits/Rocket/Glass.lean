/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Tunnel.Rails
public import OAI.NumberTheory.RankCircuits.Rocket.Bare

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX Arena Tunnel
set_option synthInstance.maxSize 4096
variable (z : Archive)
variable [PlaceAPI] [Rails] {s : Slot}


/-- Delivery from Sharp to the pool. Not necessarily surjective;
"onto" as in onto a screen. -/
def onto (l : Low s) (x : z.Z.Pt) : (z.Pool s).Pt :=
  z.ferry l (z.Zdrop x)

theorem onto_eq (l : Low s) (x) : z.onto l x = (z.express l).ship (z.forward x) := rfl

abbrev ontoFit (l : Low s) (x : z.Z.Pt) (_ : x.Fits gS) := z.onto l x

@[legal] theorem legal_ontoFit : Legal (fun s (l : Low s) => z.ontoFit l) := by
  change Legal (fun s (l : Low s) x h => z.ferry l (z.Zdrop.map' x h))
  legal

structure Exposed (l : Low s) (x : z.Z.Pt) : Prop where
  fits : x.Fits gS
  visible : z.Visible l (z.Zdrop x)

namespace Exposed

variable {z} {l : Low s} {x y : z.Z.Pt}
variable (p : z.Exposed l x) (q : z.Exposed l y)
include p

lemma link : (z.express l).Link (z.forward x) (z.onto l x) := p.visible.1
lemma lower : ∃ u, (z.localTube l).Link u (z.onto l x) := p.visible.2

variable {a : topS.R} {b : gS.R}

lemma box (t : Tracks a b) (u : x.box a) : (z.onto l x).box b :=
  (p.link.box_iff _).mp (z.forward.box t u)

lemma tr : Tracks x.tr (z.onto l x).tr := by
  rw [← p.link.tr]
  exact z.forward.tr p.fits

lemma norm : Tracks x.norm (z.onto l x).norm := by
  rw [← p.link.norm]
  exact z.forward.norm p.fits

include q

lemma d : Tracks (x.d y) ((z.onto l x).d (z.onto l y)) := by
  rw [← p.link.d q.link]
  exact z.forward.d p.fits q.fits

lemma pair : Tracks (x.pair y) ((z.onto l x).pair (z.onto l y)) := by
  rw [← p.link.pair q.link]
  exact z.forward.pair p.fits q.fits

lemma d₁ : Tracks (x.d₁ y) ((z.onto l x).d₁ (z.onto l y)) := by
  rw [← p.link.d₁ q.link]
  exact z.forward.d₁ p.fits q.fits

lemma owe (t : Tracks a b) : Tracks (x.owe y a) ((z.onto l x).owe (z.onto l y) b) := by
  rw [← p.link.owe q.link]
  exact z.forward.owe p.fits q.fits t

lemma tail (t : Tracks a b) : Tracks (x.tail y a) ((z.onto l x).tail (z.onto l y) b) := by
  rw [← p.link.tail q.link]
  exact z.forward.tail p.fits q.fits t

lemma owe_zero : Tracks (x.owe y 0) ((z.onto l x).owe (z.onto l y) 0) :=
  p.owe q (by rtrop)

lemma eq_iff : z.onto l x = z.onto l y ↔ gS.Tiny (x.d y).val := by
  rw [← p.link.eq_iff q.link,z.forward.eq_iff p.fits q.fits]

omit p q

lemma of_link (f : x.Fits gS) {v u}
    (e : (z.express l).Link (z.forward x) v) (k : (z.localTube l).Link u v) :
    z.Exposed l x := by
  obtain ⟨_,rfl⟩ := ((z.express l).link_iff _ _).mp e
  exact ⟨f,e,u,k⟩

lemma onto_of_link {v} (e : (z.express l).Link (z.forward x) v) : z.onto l x = v :=
  (((z.express l).link_iff _ _).mp e).2

include p q

lemma onto_add : z.onto l (x + y) = z.onto l x + z.onto l y := by
  apply onto_of_link; rw [z.forward.add p.fits q.fits]; exact p.link.add q.link

lemma add : z.Exposed l (x + y) := by
  obtain ⟨u,j⟩ := p.lower
  obtain ⟨v,k⟩ := q.lower
  apply of_link (p.fits.add q.fits) _ (j.add k)
  rw [z.forward.add p.fits q.fits]; exact p.link.add q.link

end Exposed

@[simp] lemma onto_zero (l : Low s) : z.onto l 0 = 0 := by
  apply Exposed.onto_of_link; rw [z.forward.zero]; exact (z.express l).zero

lemma exposed_zero (l : Low s) : z.Exposed l 0 := by
  apply Exposed.of_link Pt.fits_zero _ (z.localTube l).zero
  rw [z.forward.zero]; exact (z.express l).zero

end OAI.NumberTheory.RankCircuits.Archive
