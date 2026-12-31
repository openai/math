module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Finale

/-!
# Ending a finale at an arbitrary final pad
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film

open Supply Travel Emission _root_.CategoryTheory Filter Topology
open scoped Ac

variable {E : Type} [Field E] [NumberField E]
  {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y : ℕ → g.QuakeShape}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {K : Ac.{0}} [Tensor K] {S : Script} {q : Film l K S}
variable {s : ℕ → ℕ} {c F : Face} {T : J → Terrain l y} {W : J → ℝ}
  {d : q.Dials} {γ : TempoBand (stage V)}

variable [Serre.Available.{0}] {D : Depot K}
  {R : Theme I} {x : Years K R} {e : x.Buttons} {β : TempoBand U} {A : R.Patch}
  {b : U.Branch (stage V)} {k : Shift x b (q.finalYears W)} {r : Face → ℝ}
  {i : R.Pad U}

namespace Finale

variable {j : (S.theme (StageIdx J)).Pad (stage V)}
variable (h : q.Finale β γ e d s A F T W k r)
variable (ne : c.Nonempty) (hi : A.Fits β c F i)
include h ne hi

theorem gun (hj : (q.finalPatch T).Fits γ c F j) (tj : j.tempo = finalTempo V) :
    k.Fires (X := V) (Y := fun _ => frame) e (d.finalButtons W) s (q.finalPatch T)
      (.id _) c F i j (r c) :=
  let sub := hi.pal.1.trans hi.pal.2
  let ⟨_,f,v⟩ := h.active.festival ne sub
  ⟨(h.crossing ne sub).delivers (h.ramp hi) hj (tj.symm ▸ h.le hi.in_time),
    f.choir hj (tj.symm ▸ v)⟩

open Lab
variable [Theme.GrowLaw] [CableKit] [Price.InitialAPI] [BookLaw]

theorem detour (l : D.Law) (hj : (q.finalPatch T).Fits γ c F j)
    (tj : j.tempo = finalTempo V) :
    Slab V (D.crowd (W := V) (Z := fun _ => frame) (q.finalYears W) (.id _) c j.data).A
      (q.collection D V c F T W).A (𝟙 _)
      (D.sendOff (W := V) (Z := fun _ => frame) k (q.finalPatch T) (.id _) c F i j) (q.direct D c F T W k i)
      (fun b => D.walk (q.years fun _ => W b) (q.patch fun _ => T b) c F
        (j.piece (Sigma.mk b) tempo) (q.pad F (T b))) := by
  have sub := hi.pal.1.trans hi.pal.2
  obtain ⟨δ,f,v⟩ := h.active.festival ne sub
  exact (h.gun ne hi hj tj).delivers.after l (h.shot ne hi).delivers
    ⟨⟨h.active.sunrise,ne,sub⟩,⟨h.active.sunrise,ne,sub⟩,le_rfl,fun _ _ z => z⟩ f
    (h.rolls hi.in_time) hj (h.active.pad sub) tj.le (tj.symm ▸ v) v (.of_forall fun _ => le_rfl)

end Finale
end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
