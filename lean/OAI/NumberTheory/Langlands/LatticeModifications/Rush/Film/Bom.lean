module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Finale
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Pyre

/-!
# A filmed pyro trip
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
open Supply Emission Filter XP
open scoped Ac

variable {E : Type} [Field E] [NumberField E]
  {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y : ℕ → g.QuakeShape}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {K : Ac.{0}} [Tensor K] {S : Script} {q : Film l K S}
  {s : ℕ → ℕ} {c F : Face} {T : J → Terrain l y} {W : J → ℝ}
  [Serre.Available.{0}]
  {R : Theme I} {x : Years K R} {e : x.Buttons} {d : q.Dials}
  {b : U.Branch (stage V)} {k : Shift x b (q.finalYears W)} {r : ℝ}
  {i : R.Pad U}
  {t : Narrow x} {a : ℚ}

abbrev screen {w : ℝ} (u : Torch (q.year w) (q.year w).lamp) :
    Narrow (q.years (fun _ : Index => w)) := fun _ => u

theorem Shot.trip [PyreLaw] (shot : q.Shot e d s c F T W k i r)
    (u : ∀ j, Torch (q.year (W j)) (q.year (W j)).lamp)
    (kindle : Kindle k e (d.finalButtons W) s (q.finalPatch T) c F i
      (q.finalPad V F T) a t (fun z => u z.1))
    (rows : ∀ᶠ j in V.f, (screen (u j)).Backed frame c a
      (q.pad F (T j)).data (d.buttons (fun _ => W j)) s)
    (mode z : Seal.Mode) :
    BP.Trip mode (railPath c) (t.gadget U c a i.data z)
      V (fun j => (screen (u j)).gadget frame c a (q.pad F (T j)).data z)
      (q.direct (bareDepot K mode) c F T W k i) r := by
  have h := PyreLaw.trip mode z shot kindle rows
  exact h

end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
