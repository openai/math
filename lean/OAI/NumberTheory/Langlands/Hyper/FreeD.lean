module

public import OAI.NumberTheory.Langlands.Hyper.HyperFree
public import OAI.NumberTheory.Langlands.Hyper.Construct

/-!
# Differentials on free extensions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

variable {k : Type} [Field k]
  {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {V : Type*} [AddCommGroup V] [Module k V]
  (a : Signed k A) (g : Grade k V)

/-- Adjoin an odd variable of degree -1. -/
def Jet (_a : Signed k A) := A × A
deriving AddCommGroup, Module k

namespace Jet

def fst : Jet a →ₗ[k] A := LinearMap.fst ..
def snd : Jet a →ₗ[k] A := LinearMap.snd ..

variable {a}

lemma ext {x y : Jet a} (h : fst a x = fst a y) (h' : snd a x = snd a y) :
    x = y := Prod.ext h h'

instance : Mul (Jet a) where
  mul x y := (x.1*y.1,x.2*y.1 + a.par x.1*y.2)

instance : One (Jet a) := ⟨(1,0)⟩

@[simp] lemma fst_mul (x y : Jet a) : fst a (x*y) = fst a x * fst a y := rfl
@[simp] lemma snd_mul (x y : Jet a) :
    snd a (x*y) = snd a x * fst a y + a.par (fst a x) * snd a y := rfl
@[simp] lemma fst_one : fst a 1 = 1 := rfl
@[simp] lemma snd_one : snd a 1 = 0 := rfl

instance : Ring (Jet a) where
  mul_assoc _ _ _ := by
    apply ext
    · simp [mul_assoc]
    · simp [a.bend_mul,add_mul,mul_add,mul_assoc,add_assoc]
  one_mul _ := by apply ext <;> simp [a.bend_one]
  mul_one _ := by apply ext <;> simp
  zero_mul _ := by apply ext <;> simp
  mul_zero _ := by apply ext <;> simp
  left_distrib _ _ _ := by apply ext <;> simp [mul_add]; exact add_add_add_comm ..
  right_distrib _ _ _ := by apply ext <;> simp [add_mul]; exact add_add_add_comm ..


instance : Algebra k (Jet a) := Algebra.ofModule
  (fun _ _ _ => by apply ext <;> simp [smul_add])
  (fun _ _ _ => by apply ext <;> simp [smul_add])

variable (a)

def gr : Grade k (Jet a) := a.prod (a.raise (-1))

lemma degree_fst : (gr a).Degree a.toGrade 0 (fst a) :=
  Grade.degree_zero_iff.mpr fun _ _ => rfl

lemma degree_snd : (gr a).Degree a.toGrade 1 (snd a) := by
  intro t x
  change _ = _ • (t:k)^(-1:ℤ) • a.scale t (snd a x)
  rw [← mul_smul,← zpow_add₀ t.ne_zero,add_neg_cancel,zpow_zero,one_smul]

lemma fst_scale (t x) : fst a ((gr a).scale t x) = a.scale t (fst a x) := rfl
lemma snd_scale (t x) : snd a ((gr a).scale t x) =
    (t:k)^(-1:ℤ) • a.scale t (snd a x) := rfl

lemma snd_bend (i x) :
    snd a ((gr a).bend i x) = sgn k i • a.bend i (snd a x) := by
  rw [(degree_snd a).bend,mul_one,Grade.sgn_sgn]

def signed : Signed k (Jet a) where
  toGrade := gr a
  homog_one t := by
    rw [zpow_zero,one_smul]
    exact ext (by rw [fst_scale,fst_one,a.scale_one']) (by rw [snd_scale,snd_one,map_zero,
      smul_zero])
  mult t x y := ext
    (by simp [fst_scale,a.mult])
    (by simp [fst_scale,snd_scale,a.mult,Grade.scale_bend,smul_add])
  comm {i x} hx y := by
    have h := (degree_fst a).pres hx
    have hs := (degree_snd a).homog hx
    apply ext
    · exact a.comm h _
    · rw [snd_mul,snd_mul,snd_bend,h.par,smul_mul_assoc,smul_mul_assoc,a.comm h,a.comm hs,
        add_comm i 1,Grade.bend_add,add_comm]
      rfl

def prod (f g : V →ₗ[k] A) : V →ₗ[k] Jet a := f.prod g

lemma degree_prod {f u : V →ₗ[k] A}
    (hf : g.Degree a.toGrade 0 f) (hu : g.Degree a.toGrade 1 u) :
    g.Degree (signed a).toGrade 0 (prod a f u) := by
  refine Grade.degree_zero_iff.mpr fun t x => ext (hf.eq t x) ?_
  change (t:k)^(-1:ℤ) • a.scale t (u x) = u (g.scale t x)
  rw [hu,← mul_smul,← zpow_add₀ t.ne_zero,neg_add_cancel,zpow_zero,one_smul]

end Jet

variable [CharZero k]

/-- Differentials of extension generators. -/
structure Attach (a : DGA k A) (g : Grade k V) where
  d : V →ₗ[k] A
  degree : g.Degree a.toGrade 1 d
  closed : ∀ x, a.d (d x) = 0

namespace Attach

variable {g} {a : DGA k A} (r : Attach a g)

open Free

/-- Extension of the algebra. -/
abbrev ExtAlg (_r : Attach a g) := Free a.toSigned g

section Derivation

def jetBase (a : DGA k A) (g : Grade k V) :
    a.toSigned.Hom (Jet.signed (signed a.toSigned g)) :=
  let f := incl a.toSigned g
  { toAlgHom := AlgHom.ofLinearMap
      (Jet.prod _ f.toLinearMap (f.toLinearMap ∘ₗ a.d))
      (Jet.ext (map_one f) (show f (a.d 1) = 0 from by rw [a.d_one,map_zero]))
      (fun x y => Jet.ext (map_mul f x y) (by
        change f (a.d (x*y)) =
          f (a.d x) * f y + (signed a.toSigned g).par (f x) * f (a.d y)
        rw [a.leibniz,map_add,map_mul,map_mul,f.bend]))
    degree := Jet.degree_prod _ _ f.degree (f.degree.comp a.degree_d) }

def jet : (signed a.toSigned g).Hom (Jet.signed (signed a.toSigned g)) :=
  lift (jetBase a g)
    (Jet.prod _ (gen _ _) ((incl a.toSigned g).toLinearMap ∘ₗ r.d))
    (Jet.degree_prod _ _ (degree_gen _ _) ((incl _ _).degree.comp r.degree))

def diff : r.ExtAlg →ₗ[k] r.ExtAlg := Jet.snd _ ∘ₗ r.jet.toLinearMap

lemma degree_diff :
    (signed a.toSigned g).Degree (signed a.toSigned g).toGrade 1 r.diff :=
  (Jet.degree_snd _).comp r.jet.degree

lemma fst_jet (x) : Jet.fst _ (r.jet x) = x := by
  induction x using induction a.toSigned g with
  | base => rw [jet,lift_base]; rfl
  | gen => rw [jet,lift_gen]; rfl
  | mul _ _ hx hy => rw [map_mul,Jet.fst_mul,hx,hy]
  | add _ _ hx hy => rw [map_add,map_add,hx,hy]

lemma diff_base (x) : r.diff (base _ _ x) = base a.toSigned g (a.d x) := by
  change Jet.snd _ (r.jet _) = _
  rw [jet,lift_base]
  rfl

lemma diff_gen (x) : r.diff (gen _ _ x) = base a.toSigned g (r.d x) := by
  change Jet.snd _ (r.jet _) = _
  rw [jet,lift_gen]
  rfl

lemma diff_mul (x y) : r.diff (x*y) =
    r.diff x * y + (signed a.toSigned g).par x * r.diff y := by
  change Jet.snd _ (r.jet (x*y)) = _
  rw [map_mul,Jet.snd_mul,fst_jet,fst_jet]; rfl

lemma diff_diff (x) : r.diff (r.diff x) = 0 := by
  induction x using induction a.toSigned g with
  | base => rw [diff_base,diff_base,a.dd,map_zero]
  | gen => rw [diff_gen,diff_base,r.closed,map_zero]
  | add _ _ hx hy => rw [map_add,map_add,hx,hy,add_zero]
  | mul _ _ hx hy =>
    rw [diff_mul,map_add,diff_mul,diff_mul,hx,hy,r.degree_diff.par,
      sgn_one,neg_one_smul,zero_mul,mul_zero,zero_add,add_zero,neg_mul,neg_add_cancel]

end Derivation

abbrev dga : DGA k r.ExtAlg where
  toSigned := signed a.toSigned g
  d := r.diff
  degree_d := r.degree_diff
  leibniz := r.diff_mul
  dd := r.diff_diff

def embedding : a.Hom r.dga where
  toHom := incl a.toSigned g
  commute' := r.diff_base

lemma d_base (x) : r.dga.d (base _ _ x) = base a.toSigned g (a.d x) := r.diff_base x
lemma d_gen (x) : r.dga.d (gen _ _ x) = base a.toSigned g (r.d x) := r.diff_gen x

section Lift

variable {b : DGA k B}
  (f : a.Hom b) (u : V →ₗ[k] B)
  (hu : g.Degree b.toGrade 0 u) (du : ∀ x, b.d (u x) = f (r.d x))

include du in
def lift : r.dga.Hom b where
  toHom := Free.lift f.toHom u hu
  commute' x := by
    induction x using induction a.toSigned g with
    | base => rw [lift_base,d_base,lift_base]; exact f.commute _
    | gen => rw [lift_gen,d_gen,lift_base]; exact du _
    | add _ _ hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
    | mul _ _ hx hy =>
      rw [map_mul,b.leibniz,hx,hy,r.dga.leibniz,map_add,map_mul,map_mul,
        (Free.lift f.toHom u hu).bend]

lemma lift_base (x) : r.lift f u hu du (base _ _ x) = f x := Free.lift_base _ _ hu x
lemma lift_gen (x) : r.lift f u hu du (gen _ _ x) = u x := Free.lift_gen _ _ hu x

lemma ext {f f' : r.dga.Hom b}
    (base : ∀ x, f (base _ _ x) = f' (base _ _ x))
    (gen : ∀ x, f (gen _ _ x) = f' (gen _ _ x)) : f = f' := by
  have : f.toHom = f'.toHom := Free.ext base gen
  exact DFunLike.ext _ _ fun x => DFunLike.congr_fun this x

end Lift

end Attach
end OAI.NumberTheory.Langlands.Hyper
