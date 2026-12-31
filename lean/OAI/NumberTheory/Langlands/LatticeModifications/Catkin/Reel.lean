module

public import OAI.NumberTheory.Langlands.LatticeModifications.Catkin.Register
public import OAI.NumberTheory.Langlands.LatticeModifications.Catkin.Law
public import OAI.NumberTheory.Langlands.LatticeModifications.Hatch
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
import OAI.NumberTheory.Langlands.LatticeModifications.Strict
import OAI.NumberTheory.Langlands.LatticeModifications.SaleBook.Shift

/-!
# The reel plays the sights

Change marking window per slot to register sightings actually linked.
Vibes and cuts are unchanged. Hence the reel covers the height request
on the **original** sight domain.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Catkin

open Link Tags.String MGL Filter Insertion FieldSetup

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {L : Patch l} {h : L.Fit} {K : Type*} {M : Program h K}
  {I : Type} {U : UFrame I} {q : ℕ → S.QuakeShape} {r : Station I l q}
  {A : Badges} {d δ : ℝ} {a : L.Around d δ r A}
  {Ω : Set (Offset S.n F)} {ρ : ℝ}

  [GenericKit.{0}] [VelocityKit.{0}]
  {N : LabelKit} {R : RateAtlas N} {f : Fleet R p} {T : f.Round I}

variable [ShellAPI] (rig : f.Rigorous) (kin : l.Kinematics) (det : l.Detection)
include rig kin det

section
variable (T) {i : I} {P Q : r.poses A i}
  (e : Peek P Q)
  (s : (r.s i).Strict p (fun z => (q z).order) A)
include e s

lemma Peek.vibe (b : Badge) (hb : b ∈ A) hb' m j :
    (T.D i).vibe (Q.songs (r.s i) b hb' m j) = (T.D i).vibe (P.songs (r.s i) b hb' m j) := by
  obtain ⟨w,hw,eq⟩ := e.pair ⟨_,hb'⟩
  unfold Venue.Pose.songs Venue.Pose.site
  rw [eq, e.offset, Scope.Quake.Pair.site_window]
  exact (Choir.window_offset_vibe kin det hw
    (rig.consistent (T.has i)).choir ((P.pair ⟨_,hb'⟩).site ((r.s i).side b.col)) _ (s b hb) ..).symm

private lemma same_cut :
    (T.cap r A).cut i Q = (T.cap r A).cut i P := by
  refine (T.D i).weave.tuck_congr _ _ _ fun j hj => ?_
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hj
  unfold Vox.signalCut
  split
  · unfold Vox.chip
    refine (T.D i).weave.tuck_congr _ _ _ fun j _ => ?_
    unfold Vox.leaf Vox.signal
    rw [Peek.vibe T rig kin det e s b hb]
  · rfl

end

namespace Program
variable [U.CI] [Serre.Available.{0}]

lemma reel_bears (hr : r.Valid U A) (hv : T.Valid r U A) {v : Viewport U}
    (hw : ∀ i, v.width i = 1)
    (rich : ((T.cap r A).book hv v).book.surface.Rich (r.Home U A))
    {n} (tier : M.Tier ρ Ω n) (close : M.Close ρ)
    (x : U.Sky (r.poses A))
    (hx : ∀ᶠ p in x.f, ∃ y, M.Sight a Ω ρ p.2 y) :
    ((T.cap r A).book hv v).book.surface.bears
      ((T.cap r A).reel hv v (r.berth U A n)
        L.base L.arm L.w (M.depth ρ) Ω (M.height ρ)) x (M.height ρ) := by
  have g : (T.cap r A).HasReel hv v (r.berth U A n)
      L.base L.arm L.w (M.depth ρ) Ω (M.height ρ) :=
    Capsule.hasReel (rich.subset (r.berth_subset_home ..)) (r.isOpen_berth ..)
  have e := g.forms.covers
  rw [Station.inlet, Station.berth, ← U.sees_inter] at e
  refine SaleBook.covers_of_matching (t := {p | ∃ y, M.Sight a Ω ρ p.2 y}) e ?_ x hx
  filter_upwards [hr.keeps_strict] with i hi P hp
  obtain ⟨_,s⟩ := hp
  obtain ⟨Q,peek,spot⟩ := s.spot
  refine ⟨Q, ⟨spot.quay tier,?_⟩, ?_, rfl⟩
  · simpa only [Station.mem_cables,hw,one_mul] using spot.linked close
  · rw [Capsule.book_item,Capsule.book_item,same_cut T rig kin det peek hi]

end Program
end OAI.NumberTheory.Langlands.LatticeModifications.Catkin
