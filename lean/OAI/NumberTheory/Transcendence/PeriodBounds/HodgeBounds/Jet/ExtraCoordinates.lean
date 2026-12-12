module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Change
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.LoopOperations

/-!
# The WindingLayout on extra cold wires

*Arithmetic estimates* H6b. Exact identity tensor factor — on cold wires the
whole operator is tensored with the identity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Equiv
open scoped Alphabet

variable [Digit] {V : Chapel} {I : Type} {b : TestBlocks V} {a : Hour V I}
    (L : WindingLayout b a) {g : RouteSelection V} {R : Type} [CommRing R]

/-- The WindingLayout with no extra cold labels. -/
abbrev WindingLayout.leaner : WindingLayout b a where
  X := L.Y
  Y := L.Y
  C := Unit
  K := L.K
  rack := ⟨L.rack.unpack, AddEquiv.prodUnique.symm⟩
  grip := L.grip

def WindingLayout.Score.leaner {L : WindingLayout b a} (s : L.Score g R) :
    L.leaner.Score g R :=
  ⟨s.σ, s.point, s.col⟩

variable {ι : Type} (l : ι → ℕ) (t : ι)

/-- Inflate labels using the cold labels. -/
def WindingLayout.pad : rowReg l L.C t × L.leaner.Area l t ≃ L.Area l t where
  toFun z := (fun j => L.rack.main.symm (z.2.1 j, z.1 j), z.2.2)
  invFun z := (fun j => (L.rack.main (z.1 j)).2, fun j => (L.rack.main (z.1 j)).1, z.2)
  left_inv := by
    intro z
    exact Prod.ext (by funext; simp) (Prod.ext (by funext; simp) rfl)
  right_inv := by
    intro z
    exact Prod.ext (by funext; simp) rfl

/-- Entry statement for the extension (for any `Score`). -/
def Jet.Cold : Prop :=
  ∀ [Digit] {V : Chapel} {I : Type} {b : TestBlocks V} {a : Hour V I}
    (L : WindingLayout b a) {g : RouteSelection V} {R : Type} [CommRing R]
    (s : L.Score g R) (k : L.Kits) (n : Bool) (c : ℕ)
    {ι : Type} (l : ι → ℕ) (t : ι) (d : ℕ)
    (u v : rowReg l L.C t)
    (x y : L.leaner.Area l t) (p q : Bool × Fin d),
    (s.play k n c l t d).val (L.pad l t (u,x), p) (L.pad l t (v,y), q) =
      if u = v then (s.leaner.play k n c l t d).val (x,p) (y,q) else 0

namespace WindingLayout

/-! ## The active block of a step -/

abbrev Off (j : b.B) := L.Y × L.C × (∀ k : {k // k ≠ j}, L.Tag k.1)

def pinpoint (j : b.B) :
    L.Area l t ≃ (Fin (l t) → L.Off j) × rowReg l (L.Tag j) t where
  toFun z :=
    (fun i => (z.2 i,(L.rack.full (z.1 i)).2,
      fun k => (L.rack.full (z.1 i)).1 k.1),
      fun i => (L.rack.full (z.1 i)).1 j)
  invFun z :=
    (fun i => L.rack.full.symm
      ((piSplitAt j L.Tag).symm (z.2 i,(z.1 i).2.2),(z.1 i).2.1),
     fun i => (z.1 i).1)
  left_inv z := by
    refine Prod.ext (funext fun i => L.rack.full.injective ?_) rfl
    dsimp only
    rw [AddEquiv.apply_symm_apply]
    exact Prod.ext ((piSplitAt j L.Tag).symm_apply_apply _) rfl
  right_inv z := by
    dsimp only
    simp only [AddEquiv.apply_symm_apply]
    have h i := (piSplitAt j L.Tag).apply_symm_apply (z.2 i,(z.1 i).2.2)
    have fst i := congrArg Prod.fst (h i)
    have snd i := congrArg Prod.snd (h i)
    exact Prod.ext (funext fun i => Prod.ext rfl (Prod.ext rfl (snd i))) (funext fst)

def active (j : b.B) : L.G j →* Perm (rowReg l (L.Tag j) t) where
  toFun γ := piCongrRight (fun _ => (L.finger j (L.red j γ)))
  map_one' := by rw [map_one,map_one]; rfl
  map_mul' γ δ := by rw [map_mul,map_mul]; rfl

end WindingLayout

open Classical in
/-- Step with all passive registers removed. -/
def Jet.ActiveStep : Prop :=
  ∀ [Digit] {V : Chapel} {I : Type} {b : TestBlocks V} {a : Hour V I}
    (L : WindingLayout b a) {g : RouteSelection V} {R : Type} [CommRing R]
    (s : L.Score g R) (k : L.Kits) (n : Bool) (c : ℕ)
    {ι : Type} (l : ι → ℕ) (t : ι) (d : ℕ) j i p q,
    let M := Jet.step _ _ (k j) s.σ (L.active l t j)
      (s.point j i p) (s.point j i q) n d (c*d)
    let pad := (L.pinpoint l t j).symm
    ∀ u v x y e f, s.step k n c l t d j i p q (pad (u,x), e) (pad (v,y), f) =
      if u = v then M (x,e) (y,f) else 0

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
