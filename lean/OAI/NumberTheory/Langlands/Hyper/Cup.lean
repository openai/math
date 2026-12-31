module

public import Mathlib.Algebra.Algebra.Bilinear
public import OAI.NumberTheory.Langlands.Hyper.TensorRes
public import OAI.NumberTheory.Langlands.Hyper.H
public import OAI.NumberTheory.Langlands.Hyper.DGA
import OAI.NumberTheory.Langlands.Hyper.Coherence
import OAI.NumberTheory.Langlands.Hyper.H.Zero

/-!
# Cup product and cohomology algebra
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C} {L : Sys k C}

open scoped TensorProduct

namespace CDGA

variable (V : CDGA k C) {m n : ℤ}

def one : Cycle ((scalars k C).single 0) V.coeff 0 :=
  Cycle.ofGlobal (fun _ => 1) (fun u => map_one (V.res u))
    (fun X => (V.str X).homog_one) (fun X => (V.str X).d_one)

lemma one_app (X) : V.one.app X (.up 1) = 1 := one_smul k _

def mu : Cycle (V.coeff.tensor V.coeff) V.coeff 0 :=
  Cycle.ofTensor (fun _ => TensorProduct.lift (LinearMap.mul k _))
    (fun u _ _ => by
      rw [TensorProduct.lift.tmul,TensorProduct.lift.tmul]
      exact map_mul (V.res u) _ _)
    (fun X _ _ _ => by
      rw [zpow_zero,one_smul,TensorProduct.lift.tmul,TensorProduct.lift.tmul]
      exact (V.str X).mult ..)
    (fun X _ _ => by
      rw [TensorProduct.lift.tmul,TensorProduct.lift.tmul,TensorProduct.lift.tmul]
      exact (V.str X).leibniz ..)

lemma mu_tmul (X x y) : V.mu.app X (x ⊗ₜ y) = x*y := TensorProduct.lift.tmul' ..

section Raw

variable {A B A' B' : Coeff k C}

/-- Cup on representatives, via the tensor product resolution in applications. -/
def pair : Cycle A V.coeff m →ₗ[k] Cycle B V.coeff n →ₗ[k]
    Cycle (A.tensor B) V.coeff (m+n) :=
  let p : Cycle (A.tensor B) (V.coeff.tensor V.coeff) (m+n) →ₗ[k]
      Cycle (A.tensor B) V.coeff (m+n) :=
    { toFun := fun f => (V.mu.comp f).cast (zero_add _)

      map_add' := fun _ _ => by rw [Cycle.comp_add]; rfl
      map_smul' := fun _ _ => by rw [Cycle.comp_smul]; rfl }
  Cycle.tensorLinear.compr₂ p

variable (f : Cycle A V.coeff m) (g : Cycle B V.coeff n)

lemma pair_tmul (X x y) : (V.pair f g).app X (x ⊗ₜ y) =
    f.app X x * g.app X ((B.dg X).bend m y) := by
  change V.mu.app X ((f.tensor g).app X (x ⊗ₜ y)) = _
  rw [Cycle.tensor_tmul,mu_tmul]

lemma pair_pre (a : Cycle A' A 0) (b : Cycle B' B 0) :
    V.pair (f.pre a) (g.pre b) =
      (V.pair f g).pre ((a.tensor b).cast (add_zero _)) := by
  apply Cycle.tensor_ext
  intro X x y
  rw [pair_tmul,Cycle.pre_app,Cycle.pre_app,Cycle.pre_app,LinearMap.comp_apply,
    LinearMap.comp_apply,LinearMap.comp_apply,Cycle.cast_app,Cycle.tensor_zero_tmul,
    pair_tmul,b.bend]

end Raw

open H

section Product

variable (R : Res J L) (S : ScalarRes k J)

lemma roof_pair_refine {R' : Res J L} {S' : ScalarRes k J}
    (a : R'.Map R) (b : S'.Map S)
    (f : Cycle R.toCoeff V.coeff m) (g : Cycle S.toCoeff V.coeff n) :
    roof (R'.tensor S') (V.pair (f.pre a.hom) (g.pre b.hom)) =
      roof (R.tensor S) (V.pair f g) := by
  rw [pair_pre]
  exact roof_refine (a.tensor b) _


def cupStage : H J (scalars k C) V.coeff →ₗ[k]
    Cycle R.toCoeff V.coeff m →ₗ[k] H J L V.coeff :=
  lift (fun S _ => (V.pair.compr₂ (roof (R.tensor S))).flip)
    (fun S _ b _ g => LinearMap.ext fun f =>
      V.roof_pair_refine R S (.id _) b f g)

lemma cupStage_roof (f : Cycle R.toCoeff V.coeff m) (g : Cycle S.toCoeff V.coeff n) :
    V.cupStage R (roof S g) f = roof (R.tensor S) (V.pair f g) := by
  rw [cupStage,lift_roof]; rfl

/-- The cup product. Tensor right legs using the Koszul rule on maps to shifted targets,
i.e. in our signless convention the formula of `pair_tmul`. -/
def cup : H J L V.coeff →ₗ[k] H J (scalars k C) V.coeff →ₗ[k] H J L V.coeff :=
  lift (fun R _ => (V.cupStage R).flip) (by
    intro R R' a m f
    apply LinearMap.ext
    intro y
    induction y using H.induction with
    | roof S n g =>
      rw [LinearMap.flip_apply,LinearMap.flip_apply,cupStage_roof,cupStage_roof]
      exact V.roof_pair_refine R S a (.id _) f g
    | add _ _ hy hz => rw [map_add,map_add,hy,hz])

lemma cup_roof (f : Cycle R.toCoeff V.coeff m) (g : Cycle S.toCoeff V.coeff n) :
    V.cup (roof R f) (roof S g) = roof (R.tensor S) (V.pair f g) := by
  rw [cup,lift_roof,LinearMap.flip_apply,cupStage_roof]

end Product

def unit (J : GrothendieckTopology C) : H J (scalars k C) V.coeff :=
  roof (.trivial J _) V.one

lemma homog_unit : (gr J _ V.coeff).Homog 0 (V.unit J) :=
  homog_roof (.trivial J _) V.one

lemma cup_unit (x : H J L V.coeff) : V.cup x (V.unit J) = x := by
  induction x using H.induction with
  | roof R m f =>
    rw [unit,cup_roof, ← roof_refine R.insert]
    refine roof_congr (add_zero m) ?_
    intro X x
    have h : (((Res.unit k J).dg X).bend m) = .id := Grade.pure_zero_scale _
    rw [Cycle.pre_app,LinearMap.comp_apply,Res.insert_app,pair_tmul,h,LinearMap.id_apply,
      one_app,mul_one]
  | add _ _ hx hy => rw [map_add,LinearMap.add_apply,hx,hy]

lemma cup_assoc (x : H J L V.coeff) (y z : H J (scalars k C) V.coeff) :
    V.cup (V.cup x y) z = V.cup x (V.cup y z) := by
  induction x using H.induction with
  | add _ _ hx hy => simp only [map_add, LinearMap.add_apply,hx,hy]
  | roof R i f =>
    induction y using H.induction with
    | add _ _ hx hy => simp only [map_add, LinearMap.add_apply,hx,hy]
    | roof S j g =>
      induction z using H.induction with
      | add _ _ hx hy => simp only [map_add,hx,hy]
      | roof T l p =>
        rw [cup_roof,cup_roof,cup_roof,cup_roof,← roof_refine (R.assoc S T)]
        refine roof_congr (add_assoc ..) ?_
        intro X x
        induction x using Res.triple_induction with
        | add _ _ hx hy => rw [map_add,map_add,hx,hy]
        | tmul u v w =>
          rw [Cycle.pre_app,LinearMap.comp_apply,Res.assoc_tmul,pair_tmul,pair_tmul,
            pair_tmul,Coeff.bend_tmul,pair_tmul,Grade.bend_add,Grade.bend_comm,mul_assoc]

lemma scale_cup (t) (x : H J L V.coeff) (y : H J (scalars k C) V.coeff) :
    (gr J _ _).scale t (V.cup x y) =
      V.cup ((gr J _ _).scale t x) ((gr J _ _).scale t y) := by
  induction x using H.induction with
  | add _ _ hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]
  | roof R m f =>
    induction y using H.induction with
    | add _ _ hx hy => simp only [map_add,hx,hy]
    | roof S n g =>
      rw [cup_roof, homog_roof _ _, homog_roof _ _, homog_roof _ _,
        map_smul V.cup,LinearMap.smul_apply,map_smul,cup_roof,zpow_add₀ t.ne_zero,mul_smul]

variable [CharZero k]

lemma roof_comm (R S : ScalarRes k J)
    (f : Cycle R.toCoeff V.coeff m) (g : Cycle S.toCoeff V.coeff n) :
    V.cup (roof R f) (roof S g) = sgn k (m*n) • V.cup (roof S g) (roof R f) := by
  rw [cup_roof,cup_roof,← roof_refine (Res.braid R S), ← map_smul]
  refine roof_congr (add_comm ..) ?_
  intro X x
  induction x using (R.gr X).tensor_induction (S.gr X) with
  | add _ _ hx hy => rw [map_add,map_add,hx,hy]
  | tmul i _ x y hx _ =>
    rw [Cycle.smul_app,LinearMap.smul_apply,Cycle.pre_app,LinearMap.comp_apply,
      Res.braid_tmul _ _ hx,pair_tmul,pair_tmul,hx.bend,map_smul,mul_smul_comm,
      ← mul_smul,← sgn_add]
    have hf := (f.degree X).homog hx
    rw [(V.str X).comm hf, (g.degree X).bend,Grade.bend_add,Grade.bend_bend,
      smul_mul_assoc,add_mul,mul_comm i n,add_comm (n*i)]

lemma cup_comm {x : H J (scalars k C) V.coeff}
    (hx : (gr J _ _).Homog m x) (y) :
    V.cup x y = V.cup ((gr J _ _).bend m y) x := by
  obtain ⟨R,f,rfl⟩ := exists_roof hx
  induction y using H.induction with
  | add _ _ hx hy => rw [map_add,map_add,map_add,LinearMap.add_apply,hx,hy]
  | roof S _ g => rw [(homog_roof S g).bend,map_smul,LinearMap.smul_apply,roof_comm]

lemma unit_cup (x : H J (scalars k C) V.coeff) :
    V.cup (V.unit J) x = x := by
  rw [V.cup_comm V.homog_unit,Grade.bend_zero,LinearMap.id_apply,cup_unit]

end CDGA

/-- Hypercohomology as an algebra. -/
def RingH (J : GrothendieckTopology C) (V : CDGA k C) := H J (scalars k C) V.coeff
deriving AddCommGroup, Module k

namespace RingH

variable {V : CDGA k C}

def ofH : H J (scalars k C) V.coeff ≃ₗ[k] RingH J V := LinearEquiv.refl ..

instance [CharZero k] : Ring (RingH J V) where
  mul x y := V.cup x y
  one := V.unit J
  mul_assoc := V.cup_assoc
  one_mul := V.unit_cup
  mul_one := V.cup_unit
  left_distrib _ := map_add _
  right_distrib x y z := LinearMap.congr_fun (map_add V.cup x y) z
  zero_mul x := (LinearMap.congr_fun (map_zero V.cup) x)
  mul_zero _ := map_zero _

def roof (R : ScalarRes k J) {m} : Cycle R.toCoeff V.coeff m →ₗ[k] RingH J V := H.roof R

@[elab_as_elim]
lemma induction {P : RingH J V → Prop} (x : RingH J V)
    (roof : ∀ (R : ScalarRes k J) m (f : Cycle R.toCoeff V.coeff m), P (roof R f))
    (add : ∀ x y, P x → P y → P (x+y)) : P x := H.induction (P := P) x roof add

@[simp] lemma ofH_roof (R : ScalarRes k J) {m} (f : Cycle R.toCoeff V.coeff m) :
    ofH (H.roof R f) = roof R f := rfl

variable [CharZero k]

instance : Algebra k (RingH J V) := Algebra.ofModule
  (fun r x y => LinearMap.congr_fun (map_smul V.cup r x) y)
  (fun r x y => map_smul (V.cup x) r y)

def signed (J : GrothendieckTopology C) (V : CDGA k C) : Signed k (RingH J V) where
  toGrade := H.gr J _ V.coeff
  homog_one := V.homog_unit
  mult := V.scale_cup
  comm := V.cup_comm

@[simp] lemma ofH_cup (x y) : ofH (V.cup x y) = (ofH x : RingH J V) * ofH y := rfl

lemma roof_mul_roof (R S : ScalarRes k J) {m n}
    (f : Cycle R.toCoeff V.coeff m) (g : Cycle S.toCoeff V.coeff n) :
    roof R f * roof S g = roof (R.tensor S) (V.pair f g) := V.cup_roof ..

lemma homog_roof (R : ScalarRes k J) {m} (f : Cycle R.toCoeff V.coeff m) :
    (signed J V).Homog m (roof R f) := H.homog_roof R f

lemma ofH_degree :
    (H.gr J _ V.coeff).Degree (signed J V).toGrade 0 ofH.toLinearMap := Grade.degree_id

lemma one_eq : (1 : RingH J V) = roof (.trivial J _) V.one := rfl

end RingH
end OAI.NumberTheory.Langlands.Hyper
