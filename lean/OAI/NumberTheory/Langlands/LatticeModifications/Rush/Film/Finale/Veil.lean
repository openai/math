module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Dues
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Cap
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Finale

/-!
# Direct campaign dues under a visibility recut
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

variable [Theme.GrowLaw] [CableKit] [Price.InitialAPI] [BookLaw]


variable [DayLaw] [SealLaw]

theorem Finale.veil
    (h : q.Finale β γ e d s A F T W k r) {o : Seal.Mode}
    (law : (bareDepot K o).Law) (tell : Tells K o)
    {G : Face} (hG : Glimpse c G)
    (ne : c.Nonempty)
    (rates : r c = r G)
    (hi : A.Fits β G F i)
    (ad : (x.stage U).Admits o c G i.data)
    {v} (pay : Venue.Purse V (q.collection (bareDepot K o) V G F T W).A
      (c.route G (orth c).base) v)
    {z} (row : ∀ᶠ j in V.f,
      let u := (q.years fun _ => W j).fringe frame o c G (q.pad F (T j)).data
      u.scene.Tender o u.v (c.route G) u.cast (v j) (z j)) :
    let D := bareDepot K o
    (D.enter U x c G i.data).pull (q.dues D G F T W k i v) =
      q.dues D c F T W k i z := by
  have a := h.shot ne (Years.Ground.fits_shrink hG.le hi)
  rw [rates] at a
  exact hG.sendOff law tell ne a (h.shot (ne.mono hG.le) hi) ad pay row

end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
