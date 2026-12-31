module

public import OAI.NumberTheory.Langlands.LatticeModifications.Denouement.LoftLaw.Loft
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.Lease
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Hum.Track
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Link
public import OAI.NumberTheory.Langlands.WallPolicy
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Scaffold
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Scaffold.Board

/-!
# Ribbon wages via dice

Loft calibrates a script wage under a buffered binary
decomposition certificate. Dice lets us array any script
in that fashion by passing to a higher active model,
preserving wage.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

set_option autoImplicit false

namespace Wall.Ordnance.ChartBook.Bounty

open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab

variable {R : Roster} {S : Shape R} {A : Ordnance S} {σ : Type} [Finite σ]
  {V : Lab.Venue (orthant σ)} {b : A.ChartBook σ}

private lemma Pays.sleet (sc : b.Scaffold) (pol : A.bunker.Policy)
    {p : b.Bounty V} {T} (pay : p.Pays T)
    {X s} (h : b.shelf.Domain X s) :
    ∃ Y t, b.shelf.Domain Y t ∧ p.wage Y t = p.wage X s ∧
      ∃ d, (b.q Y).dir.desk.Diced t ((d+1)*128) [] d := by
  obtain ⟨hx, hs⟩ := h
  obtain ⟨Y, hy, k, dice⟩ := sc.roll pol hx hs.sound ((s.length + 1)*128)
  refine ⟨_, _, ⟨hy, k.eligible hs⟩, ?_, s.length, dice⟩
  funext Z
  have eq := pay.self Z (.refl _) k hs
  have e : (Quote.Leg.refl (b.quote X hx)).hom = .id _ :=
    Counter.Map.deskHom_id hx.healthy
  erw [e, Desk.Hom.script_id, one_mul] at eq
  exact eq

end Wall.Ordnance.ChartBook.Bounty

namespace Author.Album.Snap.Photo

open Lander Supply Emission _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Denouement
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}
  {b : Album x U} {a : b.Snap} {p₀ : a.Photo} {j : ℕ → ℕ}
  {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
  {k : TFun N K}
  [Serre.Available.{0}] {c : Seal.Mode}

lemma Page.sleet [LoftLaw N] (page : p₀.Page j)
    (sc : p₀.stage.book.Scaffold) (pol : p₀.B.A.bunker.Policy)
    (h : b.run.years.Hum k) (lease : P.Lease k)
    {X y} (ok : p₀.stage.book.shelf.Domain X y) :
    (p₀.bounty c).wage X y ∈ (h.rail U c p₀.g a.m).ribbon := by
  obtain ⟨Y, _, ⟨act, elig⟩, eq, _, dice⟩ := (page.pays c).sleet sc pol ok
  rw [← eq]
  intro e pat
  -- As in Author/Album/Reel.
  have song : h.cart.Sings b.run.wide :=
    fun i ↦ ⟨(k.seq (b.run.years i).wires).monoidal, lease _ _ (b.lit i)⟩
  exact LoftLaw.wages (page.fits Y act.ok) song (Theme.Show.pat_fair pat) elig dice

end Author.Album.Snap.Photo
end OAI.NumberTheory.Langlands.LatticeModifications
