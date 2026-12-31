module

public import OAI.NumberTheory.Langlands.Arena.Basic
public import OAI.NumberTheory.Langlands.PTensor.Map

/-!
# Signed completed tensor algebra
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Hyper PTensor

namespace CGrade

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] (g : CGrade V) (h : CGrade W)

/-- The projective tensor grading. -/
def tensor : CGrade (V ⊗π[ℂ] W) where
  height := g.height + h.height
  scale t := map (g.scale t) (h.scale t)
  generates _ closed hom add x := by
    induction x with
    | closed => exact closed
    | add => exact add _ _ ‹_› ‹_›
    | tmul x y =>
      induction x using g.induction with
      | add _ _ hx hy =>
        rw [map_add,add_apply]
        exact add _ _ hx hy
      | homog i x _ _ hx =>
        induction y using h.induction with
        | add _ _ hx hy =>
          rw [map_add]
          exact add _ _ hx hy
        | homog j y _ _ hy =>
          refine hom (i+j) _ (by omega) (by omega) fun t => ?_
          rw [map_tmul,hx,hy,map_smul (tmul ℂ),smul_apply,map_smul,
            zpow_add₀ t.ne_zero,mul_smul]

variable {i j : ℤ} {x : V} {y : W}

lemma scale_tmul (t x y) :
    (g.tensor h).scale t (x ⊗πₜ[ℂ] y) = g.scale t x ⊗πₜ[ℂ] h.scale t y :=
  map_tmul ..

lemma homog_tmul (hx : g.Homog i x) (hy : h.Homog j y) :
    (g.tensor h).Homog (i+j) (x ⊗πₜ[ℂ] y) := fun t => by
  rw [scale_tmul,hx,hy,map_smul (tmul ℂ),smul_apply,map_smul,zpow_add₀ t.ne_zero,mul_smul]

@[elab_as_elim] lemma tensor_induction {P : V ⊗π[ℂ] W → Prop} (x : V ⊗π[ℂ] W)
    (closed : IsClosed {x | P x})
    (tmul : ∀ i j x y, g.Homog i x → h.Homog j y → P (x ⊗πₜ[ℂ] y))
    (add : ∀ x y, P x → P y → P (x+y)) : P x := by
  induction x with
  | closed => exact closed
  | add => exact add _ _ ‹_› ‹_›
  | tmul x y =>
    induction x using g.induction with
    | add _ _ hx hy => rw [map_add,add_apply]; exact add _ _ hx hy
    | homog i x _ _ hx =>
      induction y using h.induction with
      | add _ _ hx hy => rw [map_add]; exact add _ _ hx hy
      | homog => exact tmul _ _ _ _ hx ‹_›

lemma induction_of_tensor {P : V ⊗π[ℂ] W → Prop} {x} (hx : (g.tensor h).Homog i x)
    (closed : IsClosed {x | P x})
    (tmul : ∀ j k x y, g.Homog j x → h.Homog k y → i = j+k → P (x ⊗πₜ[ℂ] y))
    (add : ∀ x y, P x → P y → P (x+y)) : P x := by
  rw [← hx.proj_self]
  clear hx
  induction x using g.tensor_induction h with
  | closed => exact closed.preimage (by fun_prop)
  | add _ _ hx hy => rw [map_add]; exact add _ _ hx hy
  | tmul j k x y hx hy =>
    rw [(g.homog_tmul h hx hy).proj]
    split
    · exact tmul _ _ _ _ hx hy ‹_›
    · simpa using tmul i 0 0 0 (by simp) (by simp) (by simp)

end CGrade

namespace Arena

variable (A B : Arena)

/-- Scale by `(-1)^i`. -/
def bend (i : ℤ) : A.Hom A := A.spin ((-1:ℂˣ)^i)

@[simp] lemma bend_zero (x) : A.bend 0 x = x := by simp [bend]
lemma bend_add (i j x) : A.bend (i+j) x = A.bend i (A.bend j x) := A.signed.bend_add ..

lemma bend_homog {j x} (hx : A.gr.Homog j x) (i) : A.bend i x = sgn ℂ (i*j) • x :=
  Grade.Homog.bend (g := A.signed.toGrade) hx i

lemma comm_bend {j x} (hx : A.gr.Homog j x) (y) : x*y = A.bend j y * x :=
  A.signed.comm hx y

lemma scale_bend (t i x) :
    A.gr.scale t (A.bend i x) = A.bend i (A.gr.scale t x) := (A.bend i).scale ..

section

open ContinuousLinearMap (compL)

local notation "T" => A ⊗π[ℂ] B

def leftOp : A →L[ℂ] T →L[ℂ] T :=
  (mapL.flip (.id _ _)).comp A.mul

def rightOp : B →L[ℂ] T →L[ℂ] T :=
  B.gr.assemble fun j => (mapL (A.bend j).L).comp B.mul

def times : T →L[ℂ] T →L[ℂ] T :=
  lift ((compL ℂ T T T).bilinearComp (leftOp A B) (rightOp A B))

variable {A B} {i j : ℤ} {x : A} {y : B}

local infixl:70 " ⋆ " => times _ _

lemma times_tmul (hy : B.gr.Homog j y) (x z : A) (w : B) :
    (x ⊗πₜ[ℂ] y) ⋆ (z ⊗πₜ[ℂ] w) = (x * A.bend j z) ⊗πₜ[ℂ] (y*w) := by
  simp [times,leftOp,rightOp,hy.assemble]

lemma times_sgn (hx : A.gr.Homog i x) (hy : B.gr.Homog j y) (z : A) (w : B) :
    (z ⊗πₜ[ℂ] y) ⋆ (x ⊗πₜ[ℂ] w) = sgn ℂ (j*i) • ((z*x) ⊗πₜ[ℂ] (y*w)) := by
  rw [times_tmul hy, A.bend_homog hx, mul_smul_comm, map_smul, smul_apply]

lemma times_assoc (a b c : T) : a ⋆ b ⋆ c = a ⋆ (b ⋆ c) := by
  induction a using A.gr.tensor_induction B.gr with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | add _ _ ha hd => simp [ha, hd]
  | tmul _ _ _ _ _ hy =>
    induction b using A.gr.tensor_induction B.gr with
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | add _ _ ha hd => simp [ha, hd]
    | tmul _ _ _ _ _ hw =>
      induction c with
      | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
      | add _ _ ha hd => simp [ha, hd]
      | tmul =>
        rw [times_tmul hy,times_tmul (B.homog_mul hy hw),times_tmul hw,times_tmul hy,
          A.bend_add,map_mul (A.bend _),mul_assoc,mul_assoc]

lemma times_scale (t) (a b : T) :
    (A.gr.tensor B.gr).scale t (a ⋆ b) =
      (A.gr.tensor B.gr).scale t a ⋆ (A.gr.tensor B.gr).scale t b := by
  induction a using A.gr.tensor_induction B.gr with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | add _ _ ha hd => simp [ha, hd]
  | tmul _ j _ y _ hy =>
    induction b with
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | add _ _ ha hd => simp [ha, hd]
    | tmul =>
      have hy' : B.gr.Homog j (B.gr.scale t y) := (B.spin t).homog hy
      rw [times_tmul hy,CGrade.scale_tmul,CGrade.scale_tmul,CGrade.scale_tmul,
        times_tmul hy',A.mult,B.mult,A.scale_bend]

lemma times_comm {a b : T} (ha : (A.gr.tensor B.gr).Homog i a)
    (hb : (A.gr.tensor B.gr).Homog j b) :
    a ⋆ b = sgn ℂ (i*j) • (b ⋆ a) := by
  refine A.gr.induction_of_tensor B.gr (P := fun a => a ⋆ b = sgn ℂ (i*j) • (b ⋆ a)) ha
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_ (fun _ _ hx hy => by simp [hx,hy])
  rintro p q x y hx hy rfl
  let a' := x ⊗πₜ[ℂ] y
  refine A.gr.induction_of_tensor B.gr
    (P := fun b => a' ⋆ b = sgn ℂ ((p+q)*j) • (b ⋆ a')) hb
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_ (fun _ _ hx hy => by simp [hx,hy])
  rintro r s z w hz hw rfl
  unfold a'
  rw [times_sgn hz hy,times_sgn hx hw,A.comm hx hz,B.comm hy hw,
    map_smul (tmul ℂ),smul_apply,map_smul]
  have : (p+q)*(r+s) = (q*r + (p*r + q*s)) + s*p := by ring
  rw [this,sgn_add, mul_smul, Grade.sgn_sgn, sgn_add, sgn_add, mul_smul, mul_smul]

end

/-- Projective tensor product with Koszul multiplication. -/
def tensor : Arena where
  V := A ⊗π[ℂ] B
  gr := A.gr.tensor B.gr
  one := (1:A) ⊗πₜ[ℂ] (1:B)
  mul := times A B
  one_mul' a := by
    induction a with
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | tmul => rw [times_tmul B.homog_one]; simp
    | add _ _ hx hy => simp [hx,hy]
  mul_one' a := by
    induction a using A.gr.tensor_induction B.gr with
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | tmul _ _ _ _ _ hy => rw [times_tmul hy]; simp
    | add _ _ hx hy => simp [hx,hy]
  assoc' := times_assoc
  homog_one' := A.gr.homog_tmul B.gr A.homog_one B.homog_one
  mult' := times_scale
  comm' := times_comm

/-- Explicit identification. -/
def tensEquiv : A ⊗π[ℂ] B ≃ₗᵢ[ℂ] A.tensor B :=
  LinearIsometryEquiv.refl ..

variable {A B}

/-- Pure external product. -/
def box : A →L[ℂ] B →L[ℂ] A.tensor B := tmul ℂ

@[simp] lemma tensEquiv_tmul (x : A) (y : B) :
    tensEquiv A B (x ⊗πₜ[ℂ] y) = box x y := rfl
@[simp] lemma symm_box (x : A) (y : B) :
    (tensEquiv A B).symm (box x y) = x ⊗πₜ[ℂ] y := rfl

@[simp] lemma box_one : box (1:A) (1:B) = 1 := rfl

variable {i j : ℤ} {x : A} {y : B}

lemma height_tensor : (A.tensor B).gr.height = A.gr.height + B.gr.height := rfl

lemma scale_box (t) (x : A) (y : B) :
    (A.tensor B).gr.scale t (box x y) = box (A.gr.scale t x) (B.gr.scale t y) :=
  A.gr.scale_tmul B.gr ..

lemma homog_box (hx : A.gr.Homog i x) (hy : B.gr.Homog j y) :
    (A.tensor B).gr.Homog (i+j) (box x y) :=
  A.gr.homog_tmul B.gr hx hy

lemma box_mul (hy : B.gr.Homog j y) (x z : A) (w) :
    box x y * box z w = box (x * A.bend j z) (y*w) :=
  times_tmul hy ..

lemma box_mul_sgn (hy : B.gr.Homog j y) (hx : A.gr.Homog i x) (z : A) (w) :
    box z y * box x w = sgn ℂ (j*i) • box (z*x) (y*w) :=
  times_sgn hx hy ..

variable (A B)

@[elab_as_elim]
lemma tensor_induction {P : A.tensor B → Prop} (a : A.tensor B)
    (closed : IsClosed {x | P x})
    (box : ∀ x y, P (box x y))
    (add : ∀ x y, P x → P y → P (x+y)) : P a :=
  PTensor.induction_on (motive := P) a closed box add

@[elab_as_elim]
lemma box_induction {P : A.tensor B → Prop} (a : A.tensor B)
    (closed : IsClosed {x | P x})
    (box : ∀ i j x y, A.gr.Homog i x → B.gr.Homog j y → P (box x y))
    (add : ∀ x y, P x → P y → P (x+y)) : P a :=
  A.gr.tensor_induction B.gr (P := P) a closed box add

lemma homog_tensor_induction {P : A.tensor B → Prop} {a} (ha : (A.tensor B).gr.Homog i a)
    (closed : IsClosed {x | P x})
    (box : ∀ j k x y, A.gr.Homog j x → B.gr.Homog k y → i = j+k → P (box x y))
    (add : ∀ x y, P x → P y → P (x+y)) : P a :=
  A.gr.induction_of_tensor B.gr (P := P) ha closed box add

end Arena
end OAI.NumberTheory.Langlands
