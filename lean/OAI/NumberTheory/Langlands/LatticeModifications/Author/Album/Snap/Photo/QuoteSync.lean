module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Link

/-!
# Matching call quotes synchronizes wage prices

Unary rigs with matching quotes at two pictures send a common bill.
We compare at each live yaw; no price amplification is needed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author

open Lander Supply _root_.Filter Custodian
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}

namespace Album

variable {b : Album x U}

variable {a a' : b.Snap}

namespace Snap.Photo

open Wall Ordnance _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab

variable {p₀ : a.Photo} {p₁ : a'.Photo}
    {J : S.Jog} {border : Legend.Patch l}

lemma at_yaw {R' : Roster} {S' : Wall.Shape R'} {A : Ordnance S'}
    {σ : Type} [Finite σ] {d : A.Quote σ} {X} {hx : p₀.stage.book.shelf.Active X} {rel f}
    (v : p₀.Session border) (i : d.Leg (p₀.stage.book.quote X hx) rel f)
    (c : d.q.Yaw) {u : A.Call} (hu : u.Available)
    {z} (h : rel u (p₀.B.call z)) :
    p₀.quotePair X (i.map.yaw c) z =
      d.run u (d.q.costs.cost (Lab.qr c)) := by
  unfold quotePair
  have e := i.good.cost_yaw hx.healthy c
  change (p₀.counter X).costs.cost _ = _ at e
  erw [e]
  exact i.run hu (v.active.available z) h _

variable {N : ℕ → ℕ} {w : ℝ}
    (v : p₀.Visible border N) (v' : p₁.Visible border N)
    (g : p₀.Neighbor p₁ J)
    (k : Theme.Records.Augment U p₀.g a.m p₁.g a'.m w)
    (b₀ : b.Folio border)

include v v' g k b₀

lemma angle
    {d : p₀.B.A.Quote p₀.g}
    {X Y} {hx : p₀.stage.book.shelf.Active X} {hy : p₁.stage.book.shelf.Active Y}
    (i : d.Leg (p₀.stage.book.quote X hx) Eq LinearMap.id)
    (j : d.Leg (p₁.stage.book.quote Y hy) (p₀.compare p₁ J) (p₀.g.extendTo p₁.g)) :
    Teller.Angle (p₀.deposit X) (p₁.deposit Y) i.map j.map := by
  have hi : i.map.Incl :=
    ⟨i.good, le_rfl, i.base.trans (Face.extendTo_self _).symm⟩
  have hj : j.map.Incl := ⟨j.good, g.face, j.base⟩
  refine ⟨d.healthy, hi, hj, ⟨_, k⟩, fun _ c t => ?_⟩
  obtain ⟨_,age⟩ := v.age
  refine b₀.sync v.session v'.session hx.ok hy.ok age.stocks g
    ⟨hi.live hx.healthy t, hj.live hy.healthy t, fun z z' e => ?_⟩
  have au := v.session.active.available z
  exact (at_yaw v.session i c au rfl).trans
    (at_yaw v'.session j c au ⟨z,z',e,rfl,rfl⟩).symm

variable [Serre.Available.{0}] [Teller.AngleLaw] [Period.TillKit]

lemma link : p₀.Link p₁ J where
  offer m n := by
    intro d X Y hx hy i j s e
    have x := (v.report b₀).fits _ hx.ok
    have y := (v'.report b₀).fits _ hy.ok
    exact (angle v v' g k b₀ i j).compares x y m n s e

end Snap.Photo
end Album
end OAI.NumberTheory.Langlands.LatticeModifications.Author
