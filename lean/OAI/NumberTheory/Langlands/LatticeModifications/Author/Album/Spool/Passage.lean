module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool.Playbill
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool.Payload
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Welcome
import OAI.NumberTheory.Langlands.LatticeModifications.HatchWeather

/-!
# Presenting an earlier bill in Finale

We have the same arrangement as `Multiplex`:
* isomorphic bridge (with Pan for all active stages)
* then widening through ticket (with Pan to the intended joint stage).
We can use any ride; we get direct entry when admitted.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool

open CategoryTheory.Langlands

open Supply _root_.Filter Lander Emission _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab _root_.CategoryTheory DG
open Wall Wall.Ordnance
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {border : Legend.Patch l}
  {I Kyr : Type} {U : UFrame I} {V : UFrame Kyr}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {b : Album x U} {a a' : b.Snap} {p₀ : a.Photo} {p₁ : a'.Photo}

variable [Serre.Available.{0}]
    (r : Spool x U V)


open Snap _root_.Topology

/-- Entry to a wider palette, tracking wages. -/
structure Passage (border : Legend.Patch l) (f g : Face) (j : ℕ) (J : S.Jog)
    (a a' : b.Snap) (c : Seal.Mode) (k : ℝ)
    (ψ : (r.finale f a c).C ⟶ (r.finale f a' c).C) : Prop
    extends r.Bridge border f j J a a' c k ψ where
  compare {B B' : Forecourt l} {O : B.Stage f} {O' : B'.Stage f} {X Z} :
    O.Active border a.t j → O'.Active border a'.t j →
    (ψ.obj X ≅ Z) →
    Matinee.Pan ((a.angle j O).compare (a'.angle j O') J) LinearMap.id k
      (r.showing (a.angle j O) c X) (fun _ => r.showing (a'.angle j O') c Z)
  sale : r.saleAt f a' g a' c 1
  ride (Z) : ∃ Y, r.Via f g a' c Z Y
  direct : (r.finale g a' c).P.Admits f.cone (f.route g) →
    ∀ Z, r.Via f g a' c Z (fun _ => (r.enter f a' g a' c).obj Z)
  fare {X Y} : r.Via f g a' c (ψ.obj X) Y →
    ∀ {z}, z ∈ f.cone.ctube →
      Tendsto (fun i => (r.finale g a' c).P.fare (f.route g z) (Y i)) UFrame.omega.f
        (𝓝 (k • (r.finale f a c).P.fare z X))
  joint {X Y} {B : Forecourt l} {O : B.Stage f}
      {q : l.Quake} {hs : q.SoundWave} {A : Ordnance (q.form hs)} {T : q.Table hs A} :
    r.Via f g a' c (ψ.obj X) Y →
    O.Active border a.t j → T.Worthy border → a'.t.venue.quake j = q →
    Matinee.Pan ((a.angle j O).compare (a'.joint j g T) J) (f.extendTo g) k
      (r.showing (a.angle j O) c X) (fun i => r.showing (a'.joint j g T) c (Y i))

variable {r}
    [LocalCore C] [SemTensor C] [TailTensor C]
    [DayLaw] [PrintLaw] [AlbumLaw] [BookLaw] [Price.InitialAPI] [SealLaw] [TillLaw] [Collapse.RateTheorem]

theorem OnStage.passage {f g : Face} {j} {J : S.Jog}
    (h : r.OnStage border) (e : b.Enlisted border) (clear : P.ClearSkies)
    (x : a.Lane f) (y : a'.Lane g)
    (tempo : a.lastTempo = a'.lastTempo)
    (sub : f ⊆ g) (s : f.slots = {j}) (s' : g.slots = {j})
    (jog : J.Runs f a.t a'.t j) (c : Seal.Mode) :
    ∃ ψ, r.Passage border f g j J a a' c (J.settlement p) ψ := by
  have t := h.toTurning
  have l := y.mono sub x.nonempty
  obtain ⟨ψ,b⟩ := t.bridge c e x l tempo (clear.crosses e.warm x.fits l.fits s jog) jog
  have a := t.sale l y (.self _ sub (s.trans s'.symm)) c
  exact ⟨ψ, {
    toBridge := b
    compare := by
      intro _ _ _ _ _ _ o o' i
      have v := h.playbill (l.admitted o') c
      exact ((b.delivers o o').paysToward v.pays.toStable b.passport.pos.ne' i).pan
        ((h.playbill (x.admitted o) c).valid _) v.valid
    sale := a
    ride := a.soldAt.vehicle a.license
    direct := fun adm =>
      (Theme.Show.Admission.points ⟨a,adm⟩).call a.source.staffed a.license
    fare := by
      intro X Y v z hz
      have fare := v.fare a.license a.source.staffed hz
      rw [one_smul] at fare
      rwa [← (b.passport.quotes hz).fare X]
    joint := by
      intro _ _ _ _ _ _ _ _ v o w eq
      exact (t.paid b l y sub s s' o w eq v).pan
        ((h.playbill (x.admitted o) c).valid _)
        (h.playbill (joint_admitted y s' w eq) c).valid }⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool
