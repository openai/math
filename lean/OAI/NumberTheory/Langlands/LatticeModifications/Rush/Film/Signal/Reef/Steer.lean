module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Reef
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Finale
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Solvent.SlabBill

/-!
# Slide to a wider seat, keeping one flag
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

theorem Signal.Reef.steer {v : q.Signal D c W} (h : v.Reef V F T)
    (f : q.Finale β γ e d s A c T W k r)
    (f' : q.Finale β γ e d s A' F T W k r')
    (law : D.Law)
    (ne : c.Nonempty)
    (hi : A.Fits β c c i) (hi' : A'.Fits β c F i)
    {o} (ho : A'.Fits β c F o) (t : i.tempo ≤ o.tempo) :
    (D.walk x A' c F i o).pull (v.dues F T k o) = v.dues c T k i := by
  have le : c ⊆ F := hi'.pal.1.trans hi'.pal.2
  have l := h.float le ne le_rfl f.active law
  have l' := h.float le_rfl ne le f'.active law
  have exp : q.Expands γ d s c F T T W :=
    ⟨f.active,f'.active,le,fun _ _ a => a⟩
  calc
    _ = v.dues F T k i := l'.bill_comp (f'.before law ne hi' ho t)
    _ = DG.DMap.pull (𝟙 (D.hub x c i).C) (v.dues F T k i) :=
      (Solvent.dues_charge l').pull_id.symm
    _ = _ := l.slab_bill l' (exp.after ne le_rfl law (f.rolls hi.in_time)
      (f.shot ne hi) (f'.shot ne hi')) (by
        filter_upwards [h.mast,f.active.rows,f'.active.rows] with j m a a'
        obtain ⟨_,a⟩ := a
        obtain ⟨_,a'⟩ := a'
        exact m.reseat a' ne law.toBasicLaw le_rfl le a)

end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
