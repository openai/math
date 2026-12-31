module

public import OAI.NumberTheory.Langlands.Hyper.DGA
public import OAI.NumberTheory.Langlands.Hyper.Sub
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import OAI.NumberTheory.Langlands.Hyper.Tensor

/-!
# Cohomology of a differential graded algebra
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

variable {k : Type} [Field k] {A B D : Type*}
  [Ring A] [Algebra k A] [Ring B] [Algebra k B] [Ring D] [Algebra k D]

namespace Signed

def Hom.inverse {a : Signed k A} {b : Signed k B} (f : a.Hom b)
    (hf : Function.Bijective f) : b.Hom a where
  toAlgHom := (AlgEquiv.ofBijective f.toAlgHom hf).symm.toAlgHom
  degree := by
    let e := AlgEquiv.ofBijective f.toAlgHom hf
    refine Grade.degree_zero_iff.mpr fun t x => hf.1 ?_
    rw [← f.scale]
    change b.scale t (e (e.symm x)) = e (e.symm _)
    simp

lemma Hom.inverse_apply {a : Signed k A} {b : Signed k B} (f : a.Hom b)
    (hf : Function.Bijective f) (x) : f.inverse hf (f x) = x :=
  (AlgEquiv.ofBijective f.toAlgHom hf).symm_apply_apply x

lemma Hom.apply_inverse {a : Signed k A} {b : Signed k B} (f : a.Hom b)
    (hf : Function.Bijective f) (y) : f (f.inverse hf y) = y :=
  (AlgEquiv.ofBijective f.toAlgHom hf).apply_symm_apply y

variable [CharZero k] (a : Signed k A)

section Sub

variable (S : Subalgebra k A) (h : ∀ t, ∀ x ∈ S, a.scale t x ∈ S)

abbrev sub : Signed k S where
  toGrade := a.toGrade.sub S.toSubmodule h
  homog_one t := Subtype.ext (a.homog_one t)
  mult t x y := Subtype.ext (a.mult t x y)

  comm {i x} hx y := Subtype.ext (a.comm
    (show a.Homog i x from fun t => congrArg Subtype.val (hx t)) y)

def incl : (a.sub S h).Hom a where
  toAlgHom := S.val
  degree := Grade.degree_zero_iff.mpr fun _ _ => rfl

end Sub

/-- Push forward the structure along an algebra surjection which intertwines the
scaling operators. -/
def push (f : A →ₐ[k] B) (hf : Function.Surjective f) (s : kˣ → B →ₗ[k] B)
    (eq : ∀ t x, s t (f x) = f (a.scale t x)) : Signed k B :=
  let g : Grade k B :=
    { scale := s
      spanning := by
        intro P hom add y
        obtain ⟨x,rfl⟩ := hf y
        induction x using a.induction with
        | homog i x hx => exact hom i _ fun t => by rw [eq,hx,map_smul]
        | add _ _ hx hy => rw [map_add]; exact add _ _ hx hy }
  have deg : a.Degree g 0 f.toLinearMap := Grade.degree_zero_iff.mpr eq
  { toGrade := g
    homog_one := map_one f ▸ deg.pres a.homog_one
    mult := by
      intro t x y
      obtain ⟨x,rfl⟩ := hf x
      obtain ⟨y,rfl⟩ := hf y
      change s t _ = s t _ * s t _
      rw [← map_mul,eq,eq,eq,a.mult,map_mul]
    comm := by
      intro i x hx y
      obtain ⟨x,rfl⟩ := hf x
      obtain ⟨y,rfl⟩ := hf y
      have : f (a.proj i x) = f x := (deg.proj_zero i x).symm.trans hx.proj_self
      rw [← this,← map_mul,a.comm (a.homog_proj i x),map_mul]
      rw [show g.bend i (f y) = f (a.bend i y) from eq ..] }

variable (I : Ideal A) [I.IsTwoSided] (h : ∀ t, ∀ x ∈ I, a.scale t x ∈ I)

def quotient : Signed k (A ⧸ I) :=
  a.push (Ideal.Quotient.mkₐ k I) (Ideal.Quotient.mkₐ_surjective k I)
    (fun t => (Ideal.Quotient.liftₐ I ((Ideal.Quotient.mkₐ k I).comp (a.spin t))
      (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (h t _ hx))).toLinearMap)
    (fun _ _ => rfl)

def mkQ : a.Hom (a.quotient I h) where
  toAlgHom := Ideal.Quotient.mkₐ k I
  degree := Grade.degree_zero_iff.mpr fun _ _ => rfl

def liftQ {b : Signed k B} (f : a.Hom b) (hf : ∀ x ∈ I, f x = 0) :
    (a.quotient I h).Hom b where
  toAlgHom := Ideal.Quotient.liftₐ I f.toAlgHom hf
  degree := by
    refine Grade.degree_zero_iff.mpr fun t x => ?_
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective k I x
    exact f.scale t x

end Signed

namespace DGA

variable (a : DGA k A)
lemma scale_d (t x) : a.scale t (a.d x) = (t:k) • a.d (a.scale t x) :=
  a.toDG.scale_d t x

def closed : Subalgebra k A where
  carrier := {x | a.d x = 0}
  zero_mem' := map_zero _
  one_mem' := a.d_one
  add_mem' hx hy := (map_add a.d _ _).trans (by rw [hx,hy,add_zero])
  mul_mem' hx hy := (a.leibniz _ _).trans (by rw [hx,hy,zero_mul,mul_zero,add_zero])
  algebraMap_mem' r := by
    change a.d _ = 0
    rw [Algebra.algebraMap_eq_smul_one,map_smul,a.d_one,smul_zero]

lemma d_closed (x : a.closed) : a.d x = 0 := x.property

lemma closed_scale (t) (x) (hx : x ∈ a.closed) : a.scale t x ∈ a.closed := by
  change a.d x = 0 at hx
  change a.d _ = 0
  rw [← inv_smul_smul₀ t.ne_zero (a.d _),← a.scale_d,hx,map_zero,smul_zero]

def bd : A →ₗ[k] a.closed := a.d.codRestrict a.closed.toSubmodule a.dd

@[simp] lemma bd_val (x) : (a.bd x).val = a.d x := rfl

def ideal : Ideal a.closed where
  carrier := Set.range a.bd
  zero_mem' := ⟨0,map_zero _⟩
  add_mem' := by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩; exact ⟨x+y,map_add ..⟩
  smul_mem' := by
    rintro x _ ⟨y,rfl⟩
    refine ⟨a.par x * y,Subtype.ext ?_⟩
    have hx : a.d (a.par x) = 0 := a.closed_scale _ _ x.property
    rw [bd_val,a.leibniz,hx,zero_mul,zero_add,Grade.bend_bend]; rfl

instance : a.ideal.IsTwoSided where
  mul_mem_of_left := by
    rintro _ y ⟨x,rfl⟩
    refine ⟨x*y,Subtype.ext ?_⟩
    rw [bd_val,a.leibniz,d_closed,mul_zero,add_zero]; rfl

abbrev Coh := ↥(a.closed) ⧸ a.ideal

variable [CharZero k]

abbrev Z : Signed k a.closed := a.toSigned.sub _ a.closed_scale

def incl : a.Z.Hom a.toSigned := a.toSigned.incl _ a.closed_scale

lemma homog_Z {i} {x : a.closed} : a.Z.Homog i x ↔ a.Homog i x :=
  ⟨a.incl.homog, fun hx t => Subtype.ext (hx t)⟩

lemma ideal_scale (t) (x) (hx : x ∈ a.ideal) : a.Z.scale t x ∈ a.ideal := by
  obtain ⟨y,rfl⟩ := hx
  refine ⟨(t:k) • a.scale t y,Subtype.ext ?_⟩
  exact (map_smul a.d _ _).trans (a.scale_d t y).symm

def coh : Signed k a.Coh := a.Z.quotient _ a.ideal_scale

def q : a.Z.Hom a.coh := a.Z.mkQ ..

lemma surj_q : Function.Surjective a.q := Ideal.Quotient.mkₐ_surjective k a.ideal

lemma q_eq_zero (x) : a.q x = 0 ↔ ∃ y, a.d y = x :=
  Ideal.Quotient.eq_zero_iff_mem.trans
    (exists_congr fun _ => ⟨congrArg Subtype.val,fun h => Subtype.ext h⟩)

@[simp] lemma q_bd (x) : a.q (a.bd x) = 0 := (a.q_eq_zero _).mpr ⟨x,rfl⟩

lemma degree_bd : a.Degree a.Z.toGrade 1 a.bd :=
  fun _ _ => Subtype.ext (a.degree_d ..)

def lift {b : Signed k B} (f : a.Z.Hom b) (hf : ∀ x, f (a.bd x) = 0) :
    a.coh.Hom b :=
  a.Z.liftQ _ _ f (fun _ ⟨x,hx⟩ => hx ▸ hf x)

@[simp] lemma lift_q {b : Signed k B} (f : a.Z.Hom b) (hf x) :
    a.lift f hf (a.q x) = f x := rfl

namespace Hom

variable {a} {b : DGA k B} (f : a.Hom b)

def onZ : a.Z.Hom b.Z where
  toAlgHom := (f.toAlgHom.comp a.closed.val).codRestrict _ fun x => by
    change b.d (f x) = 0
    rw [f.commute,a.d_closed,map_zero]
  degree := Grade.degree_zero_iff.mpr fun _ _ => Subtype.ext (f.scale ..)

@[simp] lemma onZ_val (x) : (f.onZ x).val = f x := rfl

lemma onZ_bd (x) : f.onZ (a.bd x) = b.bd (f x) := Subtype.ext (f.commute x).symm

def onCoh : a.coh.Hom b.coh :=
  a.lift (b.q.comp f.onZ) fun _ => by rw [Signed.Hom.comp_apply,onZ_bd,q_bd]

lemma onCoh_q (x) : f.onCoh (a.q x) = b.q (f.onZ x) := rfl

end Hom
end DGA
end OAI.NumberTheory.Langlands.Hyper
