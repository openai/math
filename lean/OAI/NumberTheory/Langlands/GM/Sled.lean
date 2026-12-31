module

public import OAI.NumberTheory.Langlands.GM.Wheel
public import OAI.NumberTheory.Langlands.GM.WingMove

/-!
# Steinberg product
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open _root_.Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)

variable {G}
variable {α β : Weight G} {X Y : Matrix ι ι ℂ}

variable {a b : (Matrix ι ι ℂ)ˣ} {θ φ : Whirl G}


abbrev Rig (G : Subgroup Aˣ) := (i : Key G) → Twin i.val
abbrev Snow (G : Subgroup Aˣ) := Key G → ℂ

variable (p : Rig G) (l : List (Key G))

def sled (z : Snow G) : Aˣ :=
  (l.map (fun i => (p i).x (z i) * (p i).n)).prod

lemma sled_nil (z) : sled p [] z = 1 := rfl

lemma sled_cons (i) (z) :
    sled p (i::l) z = (p i).x (z i) * (p i).n * sled p l z := rfl

local notation "H" => idComp ℂ G

lemma Twin.x_comp (q : Twin α) (s) : q.x s ∈ H := q.left.tan.component s

lemma Twin.y_comp (q : Twin α) (s) : q.y s ∈ H := q.right.tan.component s

lemma Twin.n_comp (q : Twin α) : q.n ∈ H :=
  (H).mul_mem ((H).mul_mem (q.x_comp _) (q.y_comp _)) (q.x_comp _)

lemma sled_mem (z) : sled p l z ∈ H := by
  induction l with
  | nil => exact (H).one_mem
  | cons i l ih =>
    exact (H).mul_mem ((H).mul_mem ((p i).x_comp _) (p i).n_comp) ih

lemma sled_comm (t : Tor G) (ht : ∀ i ∈ l, t i.val = 1) (z) :
    Commute (torPoint t) (sled p l z) := by
  induction l with
  | nil => exact Commute.one_right _
  | cons i l ih =>
    have e := ht i List.mem_cons_self
    have c : Commute (torPoint t) ((p i).x (z i)) := by
      rw [Commute,SemiconjBy,(p i).scale_x,e,one_mul]
    exact (c.mul_right ((p i).comm_n e)).mul_right (ih (fun _ h => ht _ (List.mem_cons_of_mem _ h)))

open scoped Matrix.Norms.Operator in
lemma sled_cont : Continuous (sled p l) := by
  induction l with
  | nil => exact continuous_const
  | cons i l ih =>
    refine (Continuous.mul ?_ continuous_const).mul ih
    apply Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
    exact NormedSpace.exp_continuous.comp ((continuous_apply i).smul continuous_const)

lemma key_cross (hd : Diadem G) {i j : Key G} (hne : i ≠ j) (s t) :
    Commute ((p i).x s) ((p j).y t) := by
  have h := ((p i).left.smul s).commute hd ((p j).right.smul t)
    (by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr (fun e => hne (Subtype.ext e)))
    (by rw [← sub_eq_add_neg]; exact i.prop.diff hd j.prop)
  rw [Commute, SemiconjBy, Twin.x, Twin.y, ← uexp_add h, ← uexp_add h.symm, add_comm]

private lemma lu_aux (hd : Diadem G) (nod : l.Nodup) :
    ∃ b ∈ DownWing G, ∃ u ∈ UpWing G, sled p l 1 = b * u ∧
      ∀ j ∉ l, Commute ((p j).x (-1)) b := by
  induction l with
  | nil => exact ⟨1,(DownWing G).one_mem,1,(UpWing G).one_mem,(one_mul _).symm,
      fun _ _ => Commute.one_right _⟩
  | cons i l ih =>
    obtain ⟨ni,nod⟩ := List.nodup_cons.mp nod
    obtain ⟨b,hb,u,hu,e,h⟩ := ih nod
    have hx : (p i).x (-1) ∈ UpWing G :=
      uexp_wing (((p i).left.smul _).aisle_mem i.prop.toPos)
    have hy : (p i).y 1 ∈ DownWing G :=
      uexp_wing (((p i).right.smul _).aisle_mem (by rw [neg_neg]; exact i.prop.toPos))
    refine ⟨_,(DownWing G).mul_mem hy hb, _,(UpWing G).mul_mem hx hu,?_,?_⟩
    · rw [sled_cons,Pi.one_apply,(p i).x_one_n,e,mul_assoc,← mul_assoc ((p i).x (-1)),
        (h i ni).eq]
      simp [mul_assoc]
    · intro j hj
      simp only [List.mem_cons, not_or] at hj
      exact (key_cross p hd hj.1 _ _).mul_right (h j hj.2)

lemma sled_lu (hd : Diadem G) (nod : l.Nodup) :
    ∃ b ∈ DownWing G, ∃ u ∈ UpWing G, sled p l 1 = b * u :=
  let ⟨b,hb,u,hu,e,_⟩ := lu_aux p l hd nod
  ⟨b,hb,u,hu,e⟩
