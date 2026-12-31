module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Punch
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Clone

/-!
# Plain transfer
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

namespace Lagoon
open Supply Vacuum Finset Filter Dust
open scoped Topology


open scoped Ac
open Insert

variable {N : Ac.{0}} [Tensor N]
variable {T : Tray} {F : Face} {c : Cost N} {A B C : Tokens}

/-- New and old coincide on the plain entries. -/
structure Paper (T : Tray) (b a : Book N Token) : Prop where
  obj {A : Tokens} : A ⊆ T.kit.tokens → A.Plain → b.v A = a.v A
  mul {A B C : Tokens} : CatWords A B C → C ⊆ T.kit.tokens → C.Plain →
    ArrowEq (b.mul A B C) (a.mul A B C)

namespace Paper
variable {a b : Book N Token} (p : Paper T b a)
include p

lemma single (j : Disjoint A B) (x : A ⊆ T.kit.tokens) (y : B ⊆ T.kit.tokens)
    (l : A.Plain) (r : B.Plain) {t e} (h : Single c (a.mul A B (A ∪ B)) t e) :
    Single c (b.mul A B (A ∪ B)) t e :=
  have m := p.mul ⟨j,rfl⟩ (union_subset x y) (l.union r)
  Single.congr h (p.obj x l) (p.obj y r) m.tgt m

lemma high (j : Disjoint A B) (x : A ∪ B ⊆ T.kit.tokens)
    (l : (A ∪ B).Plain) {e} (h : High c (a.mul A B (A ∪ B)) e) :
    High c (b.mul A B (A ∪ B)) e := by
  have g {X Y Z X' Y' Z' : N} {f : Mor (X ⊗ₒ Y) Z} {f' : Mor (X' ⊗ₒ Y') Z'}
      (r : ArrowEq f f') (x : X = X') (y : Y = Y') : High c f' e → High c f e := by
    cases x; cases y; cases r; exact id

  exact g (p.mul ⟨j,rfl⟩ x l)
    (p.obj (subset_union_left.trans x) (l.mono subset_union_left))
    (p.obj (subset_union_right.trans x) (l.mono subset_union_right)) h

lemma printed {j m k} (u : Fixture T F j k A C m) (e : A.Plain) {s t ε}
    (h : Printed c a s k A C m t ε) : Printed c b s k A C m t ε := by
  intro _ _
  have l := e.union u.plain
  exact Row.congr
    (f := fun i => a.mul (A ∪ k.word i) (C \ k.word i) (A ∪ C))
    (g := fun i => b.mul (A ∪ k.word i) (C \ k.word i) (A ∪ C))
    h
    (funext fun i => p.obj (u.left i).valid (Fixture.lp i e))
    (funext fun i => p.obj (u.right i).valid (u.rp i))
    (p.obj u.total.valid l)
    (fun i => p.mul (u.cat i) u.total.valid l)

end Paper

variable {w : Weave N Badge} {b : Book N Token} {r : RateCard} {j : Job}

lemma checks [RotorKit.{0,0}]
    (h : Factory T F r w c j) (a : Room T F r b c j.R')
    (p : Paper T b (T.weaveBook w)) (small : a.err ≤ j.e)
    (g : Grip T F r (5*j.e)) {v : (Col → ℝ) → ℝ}
    (k : ∀ x, 0 ≤ x → F.supports x →
      ∏ s ∈ F.slots, a.σ s (restrict x s) = v x) :
    Checks T.kit F r.scale b c v j.R (5*j.e) j.d j.η j.count := by
  apply Reprint.checks
  refine ⟨h.hw, a.sonde.studio.valid, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A m x
    have d : a.volume A = v A.widthR :=
      k _ x.toBox.widthR_nonneg (fun z n => by simp [Tokens.widthR,x.supp z n])
    rw [←d]
    exact (a.rank x).trans small
  · intro _ _ _ _ x y j q
    exact (a.high x y j (.inl q)).mono
      (mul_le_mul_of_nonneg_right small (r.scale.unit_pos _).le)
  · intro _ _ _ x y j e l r _ _
    exact p.single j x.valid y.valid l r (h.single_plain x y j e l r)
  · intro _ _ _ _ x y j e l r u _ _
    exact p.single j x.valid y.valid l r (h.trim_plain x y j e l r u)
  · intro _ _ _ _ x l t g
    exact p.printed x l (h.print_plain x l t g)
  · exact fun x b f => g _ _ x.valid x.slots x.marked.subset b f


end Lagoon
end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
