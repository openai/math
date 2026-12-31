module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Keys
public import OAI.NumberTheory.Langlands.LatticeModifications.Angle
import OAI.NumberTheory.Langlands.LatticeModifications.HatchTower
import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Snap.Photo.QuoteSync

/-!
# Angles for comparison at paid poses

This is the situation for using Parlay. Compact earlier prices can even be
prices of any earlier healthy counter mapping into the earlier leg.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Wall _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab

namespace Teller

open Emission

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R R' R'' : Roster} {S : Wall.Shape R} {S' : Wall.Shape R'} {S'' : Wall.Shape R''}
    {x : Years K T} {U : UFrame I} {F G : Face} {m n : T.Records} {p : x.Wide}
    {C : Counter S'' F} {P : Counter S F} {Q : Counter S' G}
    {D : Deposit (m.station U F) (x.wide p m) P}
    {E : Deposit (n.station U G) (x.wide p n) Q}
    {b : x.Buttons} {j : ℕ → ℕ}
    {f : Counter.Map C P} {g : Counter.Map C Q}

lemma Angle.trim {R₀ : Roster} {S₀ : Wall.Shape R₀} {C₀ : Counter S₀ F}
    {e : Counter.Map C₀ C} (k : Angle D E f g)
    (h : e.Incl) (c : C₀.Healthy) (p : P.Healthy) (q : Q.Healthy) :
    Angle D E (f.comp e) (g.comp e) where
  center := c
  left := k.left.comp h
  right := k.right.comp h
  growth := k.growth
  sync w a l := by
    rw [k.left.good.yaw_transitive h.good k.center p,
      k.right.good.yaw_transitive h.good k.center q]
    exact k.sync _ _ (h.live k.center l)

end Teller

namespace Author.Album.Enlisted

open CategoryTheory.Langlands

open Lander Snap
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p}
    {I : Type} {U : UFrame I}
    {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
    [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {D : Vox R p C} {x : Tape P D}
    {border : Legend.Patch l} {b : Album x U}
    {a a' : b.Snap} {p₀ : a.Photo} {p₁ : a'.Photo}
    [LocalCore C] [SemTensor C] [TailTensor C] [U.CI]

/-- Along the same leg-comparisons as for Link. For the Fits results on both
sides, use `page`. -/
theorem angle (h : b.Enlisted border)
    (hp : p₀.Admitted border) (hp' : p₁.Admitted border) {J : S.Jog} {r : ℝ}
    (jog : J.Runs p₀.g a.t a'.t p₀.j) (sub : a.d ⊆ a'.d)
    (rate : Theme.Records.Augment U p₀.g a.m p₁.g a'.m r)
    {d : p₀.B.A.Quote p₀.g}
    {X Y} {hx : p₀.stage.book.shelf.Active X} {hy : p₁.stage.book.shelf.Active Y}
    (i : d.Leg (p₀.stage.book.quote X hx) Eq LinearMap.id)
    (j : d.Leg (p₁.stage.book.quote Y hy) (p₀.compare p₁ J) (p₀.g.extendTo p₁.g)) :
    Teller.Angle (p₀.deposit X) (p₁.deposit Y) i.map j.map :=
  Photo.angle (h.visible _ hp) (h.visible _ hp') (h.neighbor hp hp' jog sub rate) rate h.folio i j

end Author.Album.Enlisted
end OAI.NumberTheory.Langlands.LatticeModifications
