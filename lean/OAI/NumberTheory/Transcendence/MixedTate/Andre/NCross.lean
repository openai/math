module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NPD
import OAI.NumberTheory.Transcendence.Geo.An.SFT
import OAI.NumberTheory.Transcendence.Geo.Betti.Kunneth
import OAI.NumberTheory.Transcendence.Geo.Betti.CrossFlip

/-! # External products -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre.SP.Back

open Betti Function

variable {X Y Z T : SP} {i j k l m n : ℤ} {R : Type} [Field R]

/-- External product. -/
def box (a : i + j = k) : X.H R i →ₗ[R] Y.H R j →ₗ[R] (X.prod Y).H R k :=
  (cupH a).compl₁₂ (pb (X.fst Y)) (pb (X.snd Y))

lemma box_eq (a : i + j = k) (x : X.H R i) (y : Y.H R j) :
    box a x y = cupH a (pb (X.fst Y) x) (pb (X.snd Y) y) := rfl

section Kunneth

private def reindex (R : Type) [Field R] (X Y : SP) (i : ℤ) :
    cohom R (X.pt × Y.pt) i →ₗ[R] (X.prod Y).H R i :=
  pullH R (((X.fst Y).an qc).prodMk ((X.snd Y).an qc)) i

private lemma reindex_bijective : Bijective (reindex R X Y i) :=
  pull_qiso_equiv (SFT.prodPtHomeo X.alg Y.alg qc).toHomotopyEquiv i

private lemma reindex_extCup (a : i + j = k) (x : X.H R i) (y : Y.H R j) :
    reindex R X Y k (((extCupMul _ _ R).H a) x y) = box a x y :=
  prodMk_extCupH a x y _ _

variable [Kit]

@[elab_as_elim]
lemma box_ind {motive : (X.prod Y).H R k → Prop} (z : (X.prod Y).H R k)
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (box : ∀ i j (h : i + j = k) x y, motive (box h x y)) :
    motive z := by
  obtain ⟨z,rfl⟩ := reindex_bijective.surjective z
  induction z using ((Kit.finite X).kunneth R).induction_on with
  | zero => rwa [map_zero]
  | add _ _ ih ih' => rw [map_add]; exact add _ _ ih ih'
  | cup => rw [reindex_extCup]; apply box

lemma box_injective (a : i + j = k) :
    Injective (TensorProduct.lift (box (R := R) (X := X) (Y := Y) a)) := by
  have h := (Kit.finite X).kunneth (Y := Y.pt) R
  have e : TensorProduct.lift (box (R := R) (X := X) (Y := Y) a) =
      reindex R X Y k ∘ₗ Cx.Pairing.kunnethPiece _ h.bilinear a := by
    refine TensorProduct.ext' (fun x y => ?_)
    rw [TensorProduct.lift.tmul, LinearMap.comp_apply,
      Cx.Pairing.kunnethPiece_tmul, reindex_extCup]
  rw [e]
  exact reindex_bijective.injective.comp (h.kunnethPiece_injective a)

end Kunneth

@[simp]
lemma box_one (x : X.H R i) (Y : SP) :
    box (add_zero _) x (one Y) = pb (X.fst Y) x := by
  rw [box_eq, pb_one, cup_one]

@[simp]
lemma one_box (X : SP) (y : Y.H R j) :
    box (zero_add _) (one X) y = pb (X.snd Y) y := by
  rw [box_eq, pb_one, one_cup]

lemma cup_box {ij kl : ℤ} (a : i + j = ij) (b : k + l = kl) (c : ij + kl = m)
    (d : i + k = n) {p : ℤ} (e : j + l = p)
    (x : X.H R i) (y : Y.H R j) (z : X.H R k) (w : Y.H R l) :
    cupH c (box a x y) (box b z w) =
      Cx.sign (j*k) • box (by omega) (cupH d x z) (cupH e y w) := by
  rw [box_eq, box_eq, box_eq, pb_cup, pb_cup, cupH_interchange a b c d e]

abbrev duo (f : Z.alg ⟶ X.alg) (g : Z.alg ⟶ Y.alg) :
    Z.alg ⟶ (X.prod Y).alg := SFT.pair f g

abbrev bimap (f : Z.alg ⟶ X.alg) (g : T.alg ⟶ Y.alg) :
    (Z.prod T).alg ⟶ (X.prod Y).alg :=
  duo (Z.fst T ≫ f) (Z.snd T ≫ g)

lemma pb_duo (f : Z.alg ⟶ X.alg) (g : Z.alg ⟶ Y.alg)
    (a : i + j = k) (x : X.H R i) (y : Y.H R j) :
    pb (duo f g) (box a x y) = cupH a (pb f x) (pb g y) := by
  have h : duo f g ≫ X.fst Y = f := SFT.pair_fst f g
  have h' : duo f g ≫ X.snd Y = g := SFT.pair_snd f g
  rw [box_eq, pb_cup, ← pb_comp, ← pb_comp, h, h']

lemma pb_bimap (f : Z.alg ⟶ X.alg) (g : T.alg ⟶ Y.alg)
    (a : i + j = k) (x : X.H R i) (y : Y.H R j) :
    pb (bimap f g) (box a x y) = box a (pb f x) (pb g y) := by
  rw [bimap, pb_duo, pb_comp, pb_comp, box_eq]

lemma cup_left_box (a : i + j = k) (b : j + l = m) (c : k + l = n)
    (x : X.H R i) (y : X.H R j) (z : Y.H R l) :
    cupH (k := n) (by omega) (pb (X.fst Y) x) (box b y z) =
      box c (cupH a x y) z := by
  rw [box_eq, box_eq, pb_cup, cupH_assoc a b]

lemma cup_right_box (hi : Even i) (a : i + j = k) (b : l + j = m) (c : l + k = n)
    (x : X.H R l) (y : Y.H R i) (z : Y.H R j) :
    cupH (k := n) (by omega) (pb (X.snd Y) y) (box b x z) =
      box c x (cupH a y z) := by
  rw [box_eq, box_eq, pb_cup,
    ← cupH_assoc (show i + l = i + l by rfl) b (by omega),
    even_assoc hi _ a]

end OAI.NumberTheory.Transcendence.MixedTate.Andre.SP.Back
