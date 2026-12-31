module

public import OAI.NumberTheory.Langlands.LatticeModifications.Weaver

public import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators

/-!
# Flattening weave products and computing multiplicative quantities
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Lab

variable {K : LabelKit} {ι : Type*} {A : ι → Lab K}
variable {κ : ι → Type*} {B : ∀ i, κ i → Lab K}
variable {L : Lab K}

/-- Substitute new product coordinates. -/
def Lab.Parts.thread (p : Parts L A) (q : ∀ i, Parts (A i) (B i)) :
    Parts L (fun a : Σ i, κ i => B a.1 a.2) where
  get a l := (q a.1).get a.2 (p.get a.1 l)
  isMap a := ((q a.1).isMap _).comp (p.isMap _)
  bij := by
    constructor
    · intro x y e
      exact p.eq_of_get_eq fun i => (q i).eq_of_get_eq fun j => congrFun e ⟨i,j⟩
    · intro v
      refine ⟨p.equiv.symm (fun i => (q i).equiv.symm (fun j => v ⟨i,j⟩)),funext ?_⟩
      intro a
      dsimp only
      rw [Parts.get_equiv_symm, Parts.get_equiv_symm]

namespace LatticeModifications.Weaver

variable {D : Lab K → Type*} (G : Weaver D)
variable [Fintype ι]

lemma weave_reindex {J : Type*} [Fintype J] (p : Parts L A)
    (x : ∀ i, D (A i)) (e : J ≃ ι) :
    G.weave (p.reindex e) (fun j => x (e j)) = G.weave p x := by
  apply tile_id_eq.mp
  rw [tile_weave, tile_weave]
  exact e.prod_comp (fun i => G.tile (p.get i) (x i))

lemma weave_thread [∀ i, Fintype (κ i)] (p : Parts L A)
    (q : ∀ i, Parts (A i) (B i)) (x : ∀ i j, D (B i j)) :
    G.weave (p.thread q) (fun a => x a.1 a.2) =
      G.weave p (fun i => G.weave (q i) (x i)) := by
  apply tile_id_eq.mp
  rw [tile_weave, tile_weave, Fintype.prod_sigma]
  exact Finset.prod_congr rfl (fun i _ => (tile_weave G (q i) (x i) (p.get i)).symm)

structure Factorizes {M : Type*} [CommMonoid M] (w : ∀ {B}, D B → M) : Prop where
  unit : w G.unit = 1
  mul {X Y} (x : D X) (y : D Y) : w (G.mul x y) = w x * w y
  act {X Y} (e : Gate X Y) (x : D X) : w (G.act e x) = w x

lemma Factorizes.weave {G : Weaver D} {M : Type*} [CommMonoid M] {w : ∀ {B}, D B → M}
    (hw : G.Factorizes w) (p : Parts L A) (x : ∀ i, D (A i)) :
    w (G.weave p x) = ∏ i, w (x i) := by
  refine G.weave_induct p x (fun s _ z => w z = ∏ i ∈ s, w (x i))
    (by rw [hw.unit,Finset.prod_empty]) ?_ ?_
  · intro i s hi B a ih
    rw [hw.mul,ih,Finset.prod_cons]
  · intro _ _ _ e _ ih
    rw [hw.act,ih]

lemma mono_weave [∀ B, Preorder (D B)]
    (mul : ∀ {X Y} {x x' : D X} {y y' : D Y}, x ≤ x' → y ≤ y' → G.mul x y ≤ G.mul x' y')
    (act : ∀ {X Y} (e : Gate X Y), Monotone (G.act e))
    (p : Parts L A) : Monotone (G.weave p) :=
  fun x y h => G.weave_induct₂ G p x y (fun _ _ z z' => z ≤ z')
    le_rfl (fun i _ _ _ _ _ ih => mul (h i) ih) (fun e _ _ ih => act e ih)

end LatticeModifications.Weaver

end OAI.NumberTheory.Langlands
