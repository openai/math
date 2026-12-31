module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift.Delivery
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Farm.Ride

/-!
# Receipt through preceding dispatch
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film

open Supply Emission

variable {E : Type} [Field E] [NumberField E]
  {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y : ℕ → g.QuakeShape}
  {I J : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {S : Script}
  {q : Film l K S}
variable [Serre.Available.{0}] {D : Depot K}
variable {R : Theme I} {x : Years K R} {V : UFrame J} {b : U.Branch (stage V)}

namespace Tariff

open Travel Lab _root_.CategoryTheory Filter Topology

variable {s : ℕ → ℕ} {c F : Face} {T : J → Terrain l y} {W : J → ℝ}
  {d : q.Dials} {γ : TempoBand (stage V)}
  {a : q.Tariff D} {e : x.Buttons} {β : TempoBand U} {A : R.Patch}
  {k : Shift x b (q.finalYears W)} {r : ℝ}
  {i : R.Pad U}

variable [Theme.GrowLaw] [CableKit] [Price.InitialAPI] [BookLaw]
    {R₀ : Face → ℝ}

lemma Counter.previous {L : Type} {Z : UFrame L} {H : Theme L} {z : Years K H}
    {t : z.Buttons} {b' : Z.Branch U} {k' : Shift z b' x}
    {m : Shift z (b'.trans b) (q.finalYears W)}
    {o : H.Pad Z} {u v : ℝ}
    (h : a.Counter ⊤ γ e d s A c F T W k R₀)
    (w : D.Law) (ch : k'.Chains k m)
    (e' : k'.Delivers t e s A c F o i u)
    (h' : q.Shot t d s c F T W m o v) :
    (D.dispatch k' A c F o i).pull (a.collect c F T W k i) =
      a.collect c F T W m o := by
  obtain ⟨β, wall⟩ := e'.wall
  have fit := e'.fits e'.board wall
  have sub : ((A.sector U c F).zone β).Sub ((A.sector U c F).zone ⊤) :=
    Theme.Farm.zone_sub le_top
  rw [e'.eq w e'.board, ((h.receipt (sub.apt wall.fits)).through w).isCharge.pull_comp,
    h.walk w (sub.apt fit) (sub.apt wall.fits) wall.le]
  exact Receipt.previous w ch (e'.air e'.board) (h.receipt (sub.apt fit)) h'

end Tariff
end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
