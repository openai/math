module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Reach
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Signal.Reef.Steer
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Finale.Veil

/-!
# Flag under reach through annual tenders
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film

open Supply Travel Emission _root_.CategoryTheory Filter Lab
open scoped Ac

variable {E : Type} [Field E] [NumberField E]
  {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y y' : ℕ → g.QuakeShape}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {K : Ac.{0}} [Tensor K] {S : Script} {q : Film l K S}
variable {s : ℕ → ℕ} {c F : Face} {T : J → Terrain l y} {T' : J → Terrain l y'} {W : J → ℝ}
  {d : q.Dials} {γ : TempoBand (stage V)}


variable [Serre.Available.{0}] {D : Depot K}
  {R : Theme I} {x : Years K R} {e : x.Buttons} {β : TempoBand U} {A A' : R.Patch}
  {b : U.Branch (stage V)} {k : Shift x b (q.finalYears W)} {r r' : Face → ℝ}
  {i : R.Pad U}


variable {o : Seal.Mode}

namespace Signal

/-- Larger wages hold through smaller visibility. -/
structure Flags (V : UFrame J)
    (v : q.Signal (bareDepot K o) c W) (v' : q.Signal (bareDepot K o) F W)
    (T : J → Terrain l y) : Prop where
  left : v.Reef V F T
  right : v'.Reef V F T
  offers : ∀ᶠ j in V.f, ∀ ⦃u m⦄, q.Top F F (T j) u m →
    let z := (q.years fun _ => W j).fringe frame o c F m
    z.scene.Tender o z.v (c.route F) z.cast (v'.hue j u m) (v.hue j u m)
  holds : ∃ h, ∀ᶠ j in V.f, ∀ ⦃u m⦄, q.Top F F (T j) u m →
    ((bareDepot K o).Venue frame (q.years fun _ => W j) F m).Funds
      (c.route F (orth c).base) h (v'.hue j u m)

variable [Theme.GrowLaw] [CableKit] [Price.InitialAPI] [BookLaw] [DayLaw] [SealLaw]

theorem Flags.raise {v : q.Signal (bareDepot K o) c W} {v' : q.Signal (bareDepot K o) F W}
    (h : Flags V v v' T)
    (law : (bareDepot K o).Law) (tell : Tells K o)
    {j f} (p : q.Reach o γ d s c F T W k i j f) :
    f.pull (v'.dues F T k j) = v.dues c T k i := by
  obtain ⟨β,e,A,A',r,r',a,a',hi,hi',hj,t,g,n,rr,ad,rfl⟩ := p
  have nf := n.mono g.le
  have sv := h.right.float le_rfl nf le_rfl a'.active law
  have seats : ∀ᶠ j in V.f, q.Top F F (T j) {(q.pad F (T j)).card} (q.pad F (T j)).data := by
    filter_upwards [a'.active.rows] with j e
    obtain ⟨_,e⟩ := e
    exact (e.seat le_rfl).top nf e
  have pay : Venue.Purse V (q.collection (bareDepot K o) V F F T W).A
      (c.route F (orth c).base) (v'.huePad F T) := by
    obtain ⟨k,r⟩ := h.holds
    refine ⟨sv.purse.eventually,k,?_⟩
    filter_upwards [r,seats] with j u top using u top
  have eq : ((bareDepot K o).enter U x c F j.data).pull (v'.dues F T k j) =
      v.dues F T k j :=
    a'.veil law tell g n rr hj ad pay (by
      filter_upwards [h.offers,seats] with j u top using u top)
  rw [(Solvent.dues_charge sv).pull_comp,eq]
  exact h.left.steer a a' law n hi hi' (Years.Ground.fits_shrink g.le hj) t

end Signal
end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
