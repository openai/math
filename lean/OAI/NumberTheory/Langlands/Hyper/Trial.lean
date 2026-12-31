module

public import OAI.NumberTheory.Langlands.Hyper.Columns
public import OAI.NumberTheory.Langlands.Hyper.Unit

/-!
# Basic input: extension by constant labels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

/-- Extension data over constant labels. We postpone local surjectivity
to theorems about connecting classes. -/
structure Trial (k : Type) [Field k] (C : Type 1) [SmallCategory C]
    (L : Type) [AddCommGroup L] [Module k L] where
  /-- Kernel. -/
  A : Sys k C
  /-- Middle term. -/
  M : Sys k C
  i : A.Hom M
  p (X) : M.obj X →ₗ[k] L
  natural {X Y : C} (u : X ⟶ Y) (x) : p X (M.res u x) = p Y x
  zero (X x) : p X (i.app X x) = 0

namespace Trial

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {L : Type} [AddCommGroup L] [Module k L]

variable (T : Trial k C L)

structure Good (J : GrothendieckTopology C) : Prop where
  inj (X) : Function.Injective (T.i.app X)
  exact {X x} : T.p X x = 0 → ∃ y, T.i.app X y = x
  surj (X l) : Loc J (X := X) fun Y _ => ∃ y, T.p Y y = l

/-- Weight-zero candidate subspace `W` admits a linear lift globally. -/
structure Solve (W : Submodule k L) where
  y (X) : W →ₗ[k] T.M.obj X
  natural {X Y} (u : X ⟶ Y) (w) : T.M.res u (y Y w) = y X w
  over (X w) : T.p X (y X w) = w.val

/-- Column disjointness test. -/
def Detected (J : GrothendieckTopology C) (W : Submodule k L) : Prop :=
  ∃ (D : Columns J) (P : Perp D T.M),
    ∀ i x, P.rel i x x → T.p (D.X i) x ∈ W

variable {T} {J : GrothendieckTopology C} {W : Submodule k L}

/-- Global lifts require weight zero. -/
lemma Detected.global (h : T.Detected J W) (l)
    (x : ∀ X, T.M.obj X)
    (hx : ∀ {X Y} (u : X ⟶ Y), T.M.res u (x Y) = x X)
    (e : ∀ X, T.p X (x X) = l) :
    l ∈ W := by
  obtain ⟨D,P,h⟩ := h
  obtain ⟨i,hi⟩ := D.exists_col {0} (Set.singleton_nonempty _)
  obtain ⟨j,hj⟩ := D.exists_col {1} (Set.singleton_nonempty _)
  obtain ⟨m,u,v,_⟩ := D.common Set.univ Set.univ_nonempty i j (Set.subset_univ _) (Set.subset_univ _)
  rw [← e (D.X m)]
  apply h
  simpa [hx] using P.disjoint u v (by simp [hi,hj]) (x (D.X i)) (x (D.X j))

end Trial
end OAI.NumberTheory.Langlands.Hyper
