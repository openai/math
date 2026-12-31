module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.MixerAPI
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Local mixers and ties
-/

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open EN Lab

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq κ] {G : Geo finiteKit}

abbrev RowOf (f : ρ → κ) (i : κ) := {j // f j = i}

namespace Wedge

variable {A : ρ → Lab finiteKit} (f : ρ → κ)

/-- An FPi label re-packeted along fibers. -/
abbrev cell (f : ρ → κ) (A : ρ → Lab finiteKit) (i : κ) :=
  Lab.fpi (fun j : RowOf f i => A j.val)

def parts (A : ρ → Lab finiteKit) : Parts (.fpi A) (cell f A) where
  get _ x j := x j.val
  isMap _ := trivial
  bij := by
    constructor
    · intro x y h
      exact funext fun j => congrFun (congrFun h (f j)) ⟨j,rfl⟩
    · intro y
      refine ⟨fun j => y (f j) ⟨j,rfl⟩,?_⟩
      ext i j; rcases j with ⟨j,rfl⟩; rfl

def tilt (x : ∀ j, State G (A j)) (i : κ) : State G (cell f A i) :=
  tensPi (.fpi _) fun j => x j.val

open Canvas in
lemma nest (x : ∀ j, State G (A j)) :
    tensPi (parts f A) (tilt f x) = tensPi (.fpi A) x := by
  rw [← tile_id_eq]
  simp only [tilt,tile_tensPi]
  exact Fintype.prod_fiberwise f (fun j => tile (Parts.fpi A |>.get j) (x j))

variable {B : Matrix ρ ρ ℚ} {g : Gate (.fpi A) (.fpi A)}


abbrev Ties {κ : Type} (B : Matrix ρ ρ ℚ) (f : ρ → κ) :=
  ∀ i j, B i j ≠ 0 → f i = f j

abbrev Idle (B : Matrix ρ ρ ℚ) (i : ρ) :=
  ∀ j, i ≠ j → B i j = 0 ∧ B j i = 0

private lemma factor (hg : Mixer.Routed B g) (hf : Ties B f) (i) :
    let p := (parts f A).get i
    ∃ e : Gate (cell f A i) (cell f A i),
      (∀ x, p (g x) = e (p x)) ∧
      ((∀ j, f j = i → Idle B j) → e = Gate.refl _) := by
  intro p
  have hz : Function.Surjective p := by
    intro y
    let l : ∀ i, cell f A i := fun _ => Classical.ofNonempty
    exact ⟨(parts f A).equiv.symm (Function.update l i y),
      ((parts f A).get_equiv_symm ..).trans (Function.update_self ..)⟩
  choose z hz' using fun y => hz y
  let h y := p (g (z y))
  have e x : p (g x) = h (p x) := by
    ext j
    exact hg.localize (fun k => f k = i) (fun k k' b => by rw [hf k k' b])
      _ _ (fun k eq => congrFun (hz' (p x)).symm ⟨k,eq⟩) j j.prop
  have hit : Function.Surjective h := by
    intro y
    refine ⟨p (g.symm (z y)),?_⟩
    rw [← e]
    simpa using hz' y
  refine ⟨⟨Equiv.ofBijective h (Finite.surjective_iff_bijective.mp hit),trivial⟩,e,?_⟩
  intro idle
  ext x : 1
  obtain ⟨x,rfl⟩ := hz x
  refine (e x).symm.trans ?_
  exact funext fun j => hg.idle j (idle j j.prop) x

lemma route (hg : Mixer.Routed B g) (hf : Ties B f) :
    ∃ e : ∀ i, Gate (cell f A i) (cell f A i),
      (∀ x : ∀ i, State G (cell f A i),
        push g.symm (tensPi (parts f A) x) =
          tensPi (parts f A) (fun i => push (e i) (x i))) ∧
      (∀ i, (∀ j, f j = i → Idle B j) → e i = Gate.refl _) := by
  choose e eq idle using factor f hg hf
  refine ⟨fun i => (e i).symm,fun x => ?_,fun i h => ?_⟩
  · let p := parts f A
    have hg' : g = p.congrGate p e := by
      ext y : 1
      exact p.eq_of_get_eq fun i => by rw [p.get_congrGate]; exact eq i y
    rw [← push_symm_push g (tensPi _ (fun i => push _ (x i))), hg',push_tensPi]
    simp only [push_push_symm,p]
  · exact congrArg Gate.symm (idle i h)

lemma fixed (hg : Mixer.Routed B g) (z : ρ → ℝ) (hz : Ties B z) :
    let x := tensPi (.fpi A) fun j => anchor G _ (z j)
    push g.symm x = x := by
  classical
  let f (j) : Set.range z := ⟨z j,Set.mem_range_self _⟩
  obtain ⟨e,eq,_⟩ := route (G:=G) f hg (fun i j h => Subtype.ext (hz i j h))
  dsimp only
  rw [← nest f, eq]
  congr 1
  ext i
  have ht : tilt f (A:=A) (fun j => anchor G _ (z j)) i = anchor G _ i.val := by
    unfold tilt
    refine Eq.trans ?_ (tensPi_anchor (.fpi _) _)
    congr 1
    ext j
    dsimp only
    rw [show z j.val = i.val from congrArg Subtype.val j.prop]
  rw [ht,push_anchor]

end Wedge
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
