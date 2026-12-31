module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Preview
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shades.Family
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ShadeTools.Tools
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Principal
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Motion


/-!
# Rights at unary stations
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac


variable {I : Type} {M : Machine I} {v : Viewer M} {q : Lamps M}
    {n : ℕ} {w : Qty} {b : ℚ}

open Keel Keel.Course

variable (p : Promoter v)

/-- Earnings from a year of an offer. `Q` vertical. -/
structure Budget (A : ℚ) (Q : ℚ → Bool → Plate q) (w : Qty) (b : ℚ) (a : Baton M) : Prop where
  stock : a.Stock p.s w
  wages {n : ℕ} : p.d < n →
    ∀ {Y : Fin n → I → Tokens} {P : Battery M} {f : ∀ j, StepOp (Y j) P}, a.Paid p.s w f →
      let g := fun j => Op.ofStep (f j)
      (b = 0 → RunsFee p.s p.s.Open (bareOffice p.s.F v).duo (bareHead p.s.F) w 0 g) ∧
      (p.lights → RunsFee p.s p.s.Open (along p.s.F A Q) (XP.head p.s.F A) w b g)

/-- Wide/narrow lamination over an auxiliary sequence. -/
structure Wind (J : UFrame ℕ) (A : ℚ) (wide : ℚ → Bool → Plate q)
    (Q : ℕ → ℚ → Bool → Plate q) (ε : ℕ → ℚ) (S : Shades q v.lamp) : Prop where
  agrees : S.Agrees p.s (along p.s.F A wide) (along p.s.F A p.torches)
  laminate : Laminate J p.s wide Q p.aperture A ε

variable {p} {A : ℚ} {wide : ℚ → Bool → Plate q}
    {Q : ℕ → ℚ → Bool → Plate q} {ε : ℕ → ℚ} {S : Shades q v.lamp}
    {J : UFrame ℕ}

private lemma agree (g : Wind p J A wide Q ε S) :
    Shades.Agrees (fun i => S i.2) (station J p.s) (duplex p.s.F p.aperture wide) p.narrow where
  zone := rfl
  sound := J.eventually_bind.mpr <| Eventually.of_forall fun _ => g.agrees.sound
  cuts y b := J.eventually_bind.mpr <| Eventually.of_forall fun _ => g.agrees.cuts y b

lemma wind_offer [PivotLaw] [ShadeTools]
    (g : p.lights → Wind p J A wide Q ε S)
    (l : p.lights → XP.Live p.s.F p.aperture w b)
    {a : ℕ → Baton M}
    (h : ∀ᶠ i in J.f, Budget p A (Q i) w b (a i)) :
    p.Offers J w b a where
  stock := h.mono fun _ e => e.stock
  bare z := h.mono fun _ e _ n _ _ _ pay => (e.wages n pay).1 z
  flat li _ n t k := by
    obtain ⟨v,y⟩ := PivotLaw.pivot (g li).laminate (l li) t
      (k.mono fun i k => by
        refine ⟨?_,fun j => (k.2.steps j).mono fun _ z => z.plain⟩
        rw [k.1]; obtain ⟨a,b,c,d,e,f⟩ := k.2.setup
        exact ⟨a,b,c,d,e,f⟩)
      ((h.and k).mono fun i ⟨e,r⟩ => (e.wages n r.2).2 li)
    exact ⟨v,((agree (g li)).one_iff ..).mp y⟩
