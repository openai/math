module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Col.Array
public import OAI.NumberTheory.Langlands.Ac

/-!
# The additive category of internal sparse matrices

On `Wires` we can evaluate the arrows to integer matrices `f.wireMat n`;
calculations are valid for n in `u`. We also use `f.Writes F` to say F represents f.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Filter Matrix Classical
open scoped Ac

namespace Col.Arr

variable {X Y : Col}

def left (X Y : Col) : Arr X (X.sum Y) :=
  cls (fun _ => wire ℤ Sum.inl)
    (.atom (Eventually.of_forall fun _ => Partial.of_injective Sum.inl_injective))

def right (X Y : Col) : Arr Y (X.sum Y) :=
  cls (fun _ => wire ℤ Sum.inr)
    (.atom (Eventually.of_forall fun _ => Partial.of_injective Sum.inr_injective))

theorem Rep.left (X Y : Col) : (Arr.left X Y).Rep (fun _ => wire ℤ Sum.inl) := rfl

theorem Rep.right (X Y : Col) : (Arr.right X Y).Rep (fun _ => wire ℤ Sum.inr) := rfl

private theorem matrix_total (A B : Type) [Fintype A] [Fintype B] [DecidableEq (A ⊕ B)] :
    let i := wire ℤ (Sum.inl : A → A ⊕ B)
    let j := wire ℤ (Sum.inr : B → A ⊕ B)
    i * iᵀ + j * jᵀ = 1 := by
  dsimp
  ext (a|b) (a'|b') <;> simp [one_apply, mul_apply, wire_apply, eq_comm]

open Rep in
lemma total (X Y : Col) :
    (left X Y).T.seq (left X Y) + (right X Y).T.seq (right X Y) = id _ :=
  eq_of (((Rep.left ..).T.seq (Rep.left ..)).add ((Rep.right ..).T.seq (Rep.right ..))) (Rep.id _)
    (fun n => @matrix_total (X.Raw n) (Y.Raw n) _ _ (fun _ _ => Classical.propDecidable _))

end Col.Arr

open Col.Arr.Rep in
/-- Index types with sparse wires between them. -/
@[implicit_reducible]
def Wires : Ac where
  Carrier := Col
  Hom := Col.Arr
  id := Col.Arr.id
  seq := Col.Arr.seq
  id_seq f := eq_of ((Col.Arr.Rep.id _).seq (rep f)) (rep f) (fun _ => Matrix.mul_one _)
  seq_id f := eq_of ((rep f).seq (Col.Arr.Rep.id _)) (rep f) (fun _ => Matrix.one_mul _)
  seq_assoc f g h := eq_of (((rep f).seq (rep g)).seq (rep h))
    ((rep f).seq ((rep g).seq (rep h))) (fun _ => (Matrix.mul_assoc ..).symm)
  add_seq f f' g := eq_of (((rep f).add (rep f')).seq (rep g))
    (((rep f).seq (rep g)).add ((rep f').seq (rep g))) (fun _ => Matrix.mul_add ..)
  seq_add f g g' := eq_of ((rep f).seq ((rep g).add (rep g')))
    (((rep f).seq (rep g)).add ((rep f).seq (rep g'))) (fun _ => Matrix.add_mul ..)
  zero := .atom (fun _ => 0)
  id_zero := eq_of (Col.Arr.Rep.id _) zero (fun _ => Matrix.ext (fun i => Fin.elim0 i))
  plus := Col.sum
  inl := Col.Arr.left _ _
  inr := Col.Arr.right _ _
  fst := (Col.Arr.left _ _).T
  snd := (Col.Arr.right _ _).T
  inl_fst X Y := eq_of ((left X Y).seq (left ..).T) (Col.Arr.Rep.id _) (fun n => by
    ext; rw [wire_T_mul_apply]; rw [wire_apply, one_apply]
    congr! 1; constructor <;> (intro h; cases h; rfl))
  inl_snd X Y := eq_of ((left X Y).seq (right ..).T) zero (fun n => by
    ext; rw [wire_T_mul_apply]; simp [wire_apply])
  inr_fst X Y := eq_of ((right X Y).seq (left ..).T) zero (fun n => by
    ext; rw [wire_T_mul_apply]; simp [wire_apply])
  inr_snd X Y := eq_of ((right X Y).seq (right ..).T) (Col.Arr.Rep.id _) (fun n => by
    ext; rw [wire_T_mul_apply]; rw [wire_apply, one_apply]
    congr! 1; constructor <;> (intro h; cases h; rfl))
  total := Col.Arr.total

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread

namespace OAI.NumberTheory.Langlands

open WeightMonodromy.Thread Filter Matrix Kronecker Classical
open scoped Ac

/-- Indices of raw arrays. -/
abbrev Ac.Obj.Raw (X : Wires) : ℕ → Type := Col.Raw X

theorem Raw_bip (X Y : Wires) (n : ℕ) :
    (bip X Y).Raw n = (X.Raw n ⊕ Y.Raw n) := rfl

variable {X Y Z : Wires}

/-- Wire matrix representative. -/
def Mor.wireMat (f : Mor X Y) (n : ℕ) : Matrix (Y.Raw n) (X.Raw n) ℤ :=
  (Col.Arr.mat f).rep n

/-- The matrix family represents f. -/
def Mor.Writes (f : Mor X Y) (F : ∀ n, Matrix (Y.Raw n) (X.Raw n) ℤ) : Prop :=
  Col.Arr.Rep f F

namespace Mor.Writes

lemma rep (f : Mor X Y) : f.Writes f.wireMat :=
  Col.Arr.Rep.rep f

lemma zero : (0 : Mor X Y).Writes 0 := rfl

lemma aid (X : Wires) [d : ∀ n, DecidableEq (X.Raw n)] :
    (aid X).Writes (fun _ => 1) := by
  have hd : d = fun _ _ _ => Classical.propDecidable _ := Subsingleton.elim ..
  subst d
  rfl

lemma inl (X Y : Wires) :
    (bip.inl : Mor X (bip X Y)).Writes (fun _ => wire ℤ Sum.inl) := rfl
lemma inr (X Y : Wires) :
    (bip.inr : Mor Y (bip X Y)).Writes (fun _ => wire ℤ Sum.inr) := rfl
lemma fst (X Y : Wires) :
    (bip.fst : Mor (bip X Y) X).Writes (fun _ => (wire ℤ Sum.inl)ᵀ) := rfl
lemma snd (X Y : Wires) :
    (bip.snd : Mor (bip X Y) Y).Writes (fun _ => (wire ℤ Sum.inr)ᵀ) := rfl

variable {f : Mor X Y} {F : ∀ n, Matrix (Y.Raw n) (X.Raw n) ℤ}

lemma add (hf : f.Writes F) {g : Mor X Y} {G} (hg : g.Writes G) :
    (f + g).Writes (fun n => F n + G n) := Col.Arr.Rep.add hf hg

lemma neg (hf : f.Writes F) : (-f).Writes (fun n => -(F n)) := Col.Arr.Rep.neg hf

set_option backward.isDefEq.respectTransparency.types false in
lemma seq (hf : f.Writes F) {g : Mor Y Z} {G} (hg : g.Writes G) :
    (f ≫ₐ g).Writes (fun n => G n * F n) := Col.Arr.Rep.seq hf hg

lemma eq (hf : f.Writes F) {g : Mor X Y} {G} (hg : g.Writes G)
    (h : ∀ᶠ n in u.f, F n = G n) : f = g :=
  Col.Arr.Rep.eq hf hg h

lemma eq_of (hf : f.Writes F) {g : Mor X Y} {G} (hg : g.Writes G)
    (h : ∀ n, F n = G n) : f = g :=
  hf.eq hg (Eventually.of_forall h)

lemma eventuallyEq (hf : f.Writes F) {G} (hg : f.Writes G) :
    ∀ᶠ n in u.f, F n = G n :=
  u.cls_eq.mp (Eq.trans hf (Eq.symm hg))

lemma wireMat_eq (hf : f.Writes F) : ∀ᶠ n in u.f, f.wireMat n = F n :=
  (rep f).eventuallyEq hf

lemma congr (hf : f.Writes F) {G} (h : ∀ᶠ n in u.f, F n = G n) :
    f.Writes G :=
  Eq.trans (u.cls_eq.mpr h).symm hf

lemma thin (hf : f.Writes F) : Col.Thin F :=
  (Col.Arr.ok f).congr hf.wireMat_eq

end Mor.Writes

namespace WeightMonodromy.Thread

def ofThin (X Y : Wires) (F : ∀ n, Matrix (Y.Raw n) (X.Raw n) ℤ) (hf : Col.Thin F) :
    Mor X Y := Col.Arr.cls F hf

lemma writes_ofThin (X Y : Wires) (F : ∀ n, Matrix (Y.Raw n) (X.Raw n) ℤ)
    (hf : Col.Thin F) :
    (ofThin X Y F hf).Writes F := rfl

end WeightMonodromy.Thread
end OAI.NumberTheory.Langlands
