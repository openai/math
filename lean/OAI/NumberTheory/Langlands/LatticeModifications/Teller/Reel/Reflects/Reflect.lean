module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clone
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Reel.Knit

/-!
# Reflecting reels through a book revision

We use `ArrowEq` here. On words where the books literally agree
this implies compatibility with the books. On others it's arbitrary.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Reel

open PIT Pillar Supply Filter

variable {I D D' : Type} {M : Machine I} [AddCommGroup D] [Module ℚ D]
  [AddCommGroup D'] [Module ℚ D'] {R : M.Revision}

/-- The new reel copies at buttons of the old station only. -/
def Reflects (r : Reel M D) (r' : Reel (M.revise R) D') (s : Station I)
    (x : Qty) (a : D) (a' : D') : Prop :=
  ∀ t : ℚ, 0 < t → ∀ i A v', r'.pass (t • x) (t • a') i A v' ↔
    A ⊆ (s.K i).tokens ∧ ∃ v, r.pass (t • x) (t • a) i A v ∧ ArrowEq v.val v'.val

variable {r : Reel M D} {r' : Reel (M.revise R) D'} {s : Station I}
  {x : Qty} {a : D} {a' : D'} {t : ℚ}


theorem Reflects.leaf_iff (h : r.Reflects r' s x a a') (ht : 0 < t)
    (i A v') : r'.leaf (t • x) (t • a') i A v' ↔
      A ⊆ (s.K i).tokens ∧ ∃ v, r.leaf (t • x) (t • a) i A v ∧ ArrowEq v.val v'.val := by
  constructor
  · rintro ⟨u,w,k,p⟩
    obtain ⟨sub,v,p',e⟩ := (h t ht i _ _).mp p
    exact ⟨sub,v,⟨u,w,e.src.symm ▸ k,p'⟩,e⟩
  · rintro ⟨sub,v,⟨u,w,k,p⟩,e⟩
    exact ⟨u,w,e.src ▸ k,(h t ht i _ _).mpr ⟨sub,v,p,e⟩⟩

theorem Reflects.transfer (r : Reel M D) (s : Station I) (R : M.Revision)
    (hx : x ≠ 0) (a : D) (a' : D') :
    ∃ r', r.Reflects (R := R) r' s x a a' := by
  let f := Function.invFun (fun t : ℚ => t • x)
  refine ⟨⟨fun y _ i A v' => A ⊆ (s.K i).tokens ∧
      ∃ v, r.pass y (f y • a) i A v ∧ ArrowEq v.val v'.val⟩, fun t _ i A v' => ?_⟩
  have : f (t • x) = t := Function.leftInverse_invFun (smul_left_injective ℚ hx) t
  simp only [this]

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Reel
