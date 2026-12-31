module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Last
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Walk
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Punctual

/-!
# From restricted appointments to expanded
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years

open Supply Travel _root_.CategoryTheory

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {D : Depot K}
variable {I : Type} {S : Theme I} {U : UFrame I}
variable {x : Years K S} {p : x.Buttons} {s : ℕ → ℕ}
variable {A B : S.Patch} {F g : Face} {i : S.Pad U}
variable {ν : Type} {slope : (g → ℝ) →ₗ[ℝ] (ν → ℝ)}

lemma Dawn.from_narrow_nominal [Theme.GrowLaw] (l : D.BasicLaw)
    (h : x.Dawn U p s A F) (ne : g.Nonempty) (sub : g ⊆ F)
    (restrict : A.Up B U g)
    (hn : ∀ j : S.Pad U, B.Apt g g j → (D.hub x g j).P.Nominal slope)
    (hi : A.Apt g F i) :
    (D.hub x g i).P.Nominal slope := by
  have v : i.tempo.Valid := hi.in_time
  let a : Card U := ⟨i.tempo,g,0⟩
  let d : Deck U := {a}
  have e (b) (hb : b ∈ d) : b.shape = g :=
    congrArg Card.shape (Finset.mem_singleton.mp hb)
  have hd : d.Under g :=
    ⟨Deck.valid_singleton a v,Finset.singleton_nonempty _,
      fun b hb => e b hb ▸ ne, fun b hb => (e b hb).subset⟩
  let j : S.Pad U := ⟨g,i.tempo,0,A.button d.tray⟩
  have ok := Theme.Patch.ok_button hd.valid (h.can (hd.mono sub))
  have hj : A.Apt g F j := takes_pad (fun _ => id) sub v ok
  have hj' : B.Apt g g j := takes_pad (fun _ => id) (fun _ => id) v (restrict hd ok)
  have t : x.Ground ⊤ p s A g F := ⟨h.sunrise _,ne,sub⟩
  exact (t.passport l hi hj le_rfl).carry_nominal (l.base.bench (t.grown hi))
    (l.base.bench (t.grown hj)) (hn j hj')

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years
