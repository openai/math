module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ProductFrames
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ApartmentTracks
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Isometries
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Carrying tracks to tracks

Adapts Conjecture.Template.Close (Radio, Stereo). Includes simultaneous
reversal with the same Fourier gate, using abstract finite
abelian group self-duality.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit ShiftedLattice
open GHZ (Tile)

-- Use self-duality to obtain a Fourier gate implementing reversal.
-- Cf. DigitWindows.PairedData.finite_chars (target ℚ/ℤ; here ℂ).
lemma Table.has_freq {X : Type} [Fintype X] (g : AddCommGroup X) :
    ∃ F : Table g, F.freq = g := by
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity
    (Multiplicative X) ℂ
  let d : AddChar X ℂ ≃+ X :=
    ((AddChar.toMonoidHomMulEquiv.trans MonoidHom.toHomUnitsMulEquiv).trans e).toAdditive
  refine ⟨⟨d.symm.toEquiv⟩, ?_⟩
  ext a b
  change d (d.symm a + d.symm b) = a + b
  simp

namespace Screen

variable [OperatorBounds] {ι : Type} {m : ValuedScale ι}
variable (s : Screen m) {X Y A B : Safe m}

def Link (x : Track X) (y : Track Y) (g : s.row X ⇝ s.row Y) : Prop :=
  g.twist.move s.C (s.display x) = s.display y

lemma link_id (x : Track X) : s.Link x x idG :=
  Twist.move_ident ..

lemma link_relabel (x : Track X) (e : ∀ i, X i ≃ Y i) :
    s.Link x (x.relabel e) (s.rename e) :=
  (s.display_relabel ..).symm

namespace Link

variable {s} {x x' : Track X} {y y' : Track Y} {g : s.row X ⇝ s.row Y} (h : s.Link x y g)
include h

lemma frame (hx : s.InFrame x) : s.InFrame y := by
  rw [InFrame, ← h]
  exact (g.active s.C).apply hx

lemma view (hx : s.InFrame x) :
    s.view y = g.twist.enter s.C (g.active s.C) (s.view x) :=
  Component.ext (by rw [(h.frame hx).val,Twist.val_enter,hx.val,h])

lemma dist (k : s.Link x' y' g) (hx : s.InFrame x) (hx' : s.InFrame x') :
    dist (s.view y) (s.view y') = dist (s.view x) (s.view x') := by
  rw [h.view hx, k.view hx']
  exact (Twist.isometry_enter _ _ _).dist_eq ..

lemma sharp (hx : s.Sharp x) : s.Sharp y :=
  sharp_of_cell (run g (s.cell x)) (by rw [Hall.val_run,hx.val,h])

lemma cell (hx : s.Sharp x) : s.cell y = run g (s.cell x) :=
  Zone.ext (by rw [(h.sharp hx).val,Hall.val_run,hx.val,h])

lemma drive :
    ((s.play x).drive g.twist).lat s.C = s.display y :=
  (Track.lat_drive ..).trans h

lemma prod {a : Track A} {b : Track B} {f : s.row A ⇝ s.row B} (k : s.Link a b f) :
    s.Link (x.prod a) (y.prod b) (g ⨷ f) := by
  have e : ((s.play x).prod (s.play a)).drive (g ⨷ f).twist =
      ((s.play x).drive g.twist).prod ((s.play a).drive f.twist) :=
    Track.ext fun _ => (Tile.prod_push ..).symm
  exact (Track.lat_drive _ ((s.play x).prod (s.play a)) _).symm.trans (by
    rw [e]
    exact display_prod_eq (s := .live s.C) (x' := s.play y) (y' := s.play b) h.drive k.drive)

omit [OperatorBounds] in
lemma change_left (e : s.display x' = s.display x) : s.Link x' y g := by rw [Link,e,h]

omit [OperatorBounds] in
lemma change_right (e : s.display y' = s.display y) : s.Link x y' g := h.trans e.symm

end Link

-- As in OperatorBounds.Greave.
lemma link_swap (x : Track X) (y : Track Y) :
    s.Link (x.prod y) (y.prod x) (swapG : s.row X ◇ s.row Y ⇝ _) := by
  rw [Link,display_prod,display_prod]
  exact Twist.move_perm_track _ (.of_forall fun _ => PP.track_swap ..)

lemma InFrame.dist_left {s : Screen m} {x : Track X} {y z : Track Y}
    (h : s.InFrame x) (k : s.InFrame y) (l : s.InFrame z) :
    dist (s.view (x.prod y)) (s.view (x.prod z)) = dist (s.view y) (s.view z) := by
  rw [← (s.link_swap x y).dist (s.link_swap x z) (h.prod k) (h.prod l)]
  exact k.dist_prod l h

lemma link_curtain (e : ∀ i, X i ≃ Y i) (b t : ℝ) :
    s.Link (Track.curtainAt X b t) (Track.curtainAt Y b t) (s.rename e) :=
  (s.link_relabel ..).change_right
    (Track.lat_dub _ (.of_forall fun _ => (TileEquivalent.curtain_rows ..).symm))

lemma link_pennant (g : ∀ i, AddCommGroup (X i)) (k : ∀ i, AddCommGroup (Y i))
    (e : ∀ i, X i ≃ Y i) (b t : Drop m)
    (he : ∀ i, t.seq i < b.seq i → ∀ x y, e i (x + y) = e i x + e i y) :
    s.Link (pennant X g b t) (pennant Y k b t) (s.rename e) :=
  (s.link_relabel ..).change_right (Track.lat_dub _ (.of_forall fun _ =>
    (TileEquivalent.pane_rows _ _ _ _ _ (fun h => he _ ((mul_lt_mul_iff_left₀ (m.step_pos _)).mp h))).symm))

variable (hs : s.C.fire.Armed) (hx : X.Warm)

abbrev shot (hs : s.C.fire.Armed) (hx : X.Warm)
    {g : ∀ i, AddCommGroup (X i)} (F : ∀ i, Table (g i)) : s.row X ⇝ s.row X :=
  FlagTests.wing (s.row X) hs (s.warm hx) (fun j => F (s.atIndex j))

lemma link_wing {g : ∀ i, AddCommGroup (X i)} (F : ∀ i, Table (g i)) (b t : Drop m) :
    s.Link (pennant X (fun i => (F i).freq) b t)
      (pennant X g t b) (s.shot hs hx F) := by
  rw [Link,display,display,Track.showOn,Track.showOn,pennant,pennant,play_signed,play_signed]
  exact Track.lat_turn ..

include hs hx

lemma has_reversal (g : ∀ i, AddCommGroup (X i)) :
    ∃ G : s.row X ⇝ s.row X,
      ∀ b t, s.Link (pennant X g b t) (pennant X g t b) G := by
  choose F e using fun i => Table.has_freq (g i)
  refine ⟨s.shot hs hx F, fun b t => ?_⟩
  have h := s.link_wing hs hx F b t
  rwa [funext e] at h

end Screen
end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
