module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Carry

/-! # Compatibility before the last carriage -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty

open _root_.CategoryTheory DG Lab

variable {R : Roster} {S : Shape R}
  {A : Ordnance S} {σ : Type} [Finite σ]

variable {R' : Roster} {S' : Shape R'}
  {B : Ordnance S'} {τ : Type} [Finite τ]
  {b : A.ChartBook σ} {c : B.ChartBook τ}
  {V : Venue (orthant σ)} {W : Venue (orthant τ)}
  {P : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Scene (orthant σ)} {m : Seal.Mode}

variable {r : A.Call → B.Call → Prop} {f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)}
variable {V' : Venue (orthant σ)} {W' : Venue (orthant τ)}
  {p : b.Bounty V} {q : c.Bounty W}
  {p' : b.Bounty V'} {q' : c.Bounty W'}
  {F : V.C ⟶ V'.C} {G : W.C ⟶ W'.C}
  {u v e d : ℝ} {T : Tariff}

theorem Delivers.before (fp : Carries p p' F u) (gq : Carries q q' G v)
    {H : V.C ⟶ W.C} {H' : V'.C ⟶ W'.C}
    (sq : F ≫ H' = H ≫ G)
    (rate : u * d = e * v)
    (qs : q'.Stable T)
    (h : Delivers r f p' q' H' d) :
    Delivers r f p q H e := by
  intro _ _ _ a b i j _ hs
  have z := qs.isCharge b (j.eligible hs)
  rw [← gq b (j.eligible hs), ← z.collect_comp, ← sq, ← rate,
    z.collect_comp, h i j hs, fp a (i.eligible hs)]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty
