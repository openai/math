module

public import OAI.NumberTheory.Transcendence.Geo.Topos.GodColumns
public import OAI.NumberTheory.Transcendence.Geo.Topos.SingleColumns

/-!
# Two-term construction of degree-one cohomology classes

Let B→C be an epi of sheaves, with kernel K; and M a sheaf complex
receiving [K→B] (degrees 0,1). This gives a construction of classes
in H¹(M) from sections of C.

Explicitly, take a discontinuous lift in B; its coboundary lands in K.
These two components give an explicit cocycle in [K→B], which we push
into M. With signs as in our Godement model, no minus signs are needed
on either component.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Transcendence
variable {S : Site} {T : Site}

namespace CxSh

theorem Connecting.deg01 : (0:ℤ) + 1 = 1 := rfl
theorem Connecting.deg12 : (1:ℤ) + 1 = 2 := rfl

open Connecting

variable {B : AbSh S} {C : AbSh S} {M : CxSh S}

/-- Data of a delta map into M: epi B→C and map of complexes
from [ker→B] into M (maps h₀ and h₁). -/
structure Connecting (q : B.Hom C) (M : CxSh S) where
  ge : M.IsGE 0
  surj (p : S.pt) : Function.Surjective (q.app p)
  h₀ : q.kernel.Hom (M.term 0)
  h₁ : B.Hom (M.term 1)
  comm₀ : (M.d deg01).comp h₀ = h₁.comp q.kernelι
  comm₁ : (M.d deg12).comp h₁ = 0

namespace Connecting

variable {q : B.Hom C} (c : Connecting q M)

/-- Explicit cocycle predicate. -/
def Rep (x : C.D0) (z : M.Rsections.E 1) : Prop :=
  ∃ b : B.D0, q.d0 b = x ∧
    ∃ a : q.kernel.D1, q.kernelι.d1 a = B.δ0 b ∧
      c.h₁.d0 b = M.front 1 z ∧ c.h₀.d1 a = M.side deg01 z

lemma exists_rep {x} (hx : C.sheets.Global x) : ∃ z, c.Rep x z := by
  obtain ⟨b,rfl⟩ := q.d0_surjective c.surj x
  obtain ⟨a,ha⟩ := (q.kernelι.d1_exact q q.kernelι_exact _).mp
    ((q.δ0_d0 b).symm.trans ((C.δ0_zero_iff _).mpr hx))
  obtain ⟨z,h,k⟩ := M.exists_front_side deg01 (c.h₁.d0 b) (c.h₀.d1 a)
  exact ⟨z,b,rfl,a,ha,h.symm,k.symm⟩

variable {c} {x y : C.D0} {z w : M.Rsections.E 1}

lemma Rep.add (h : c.Rep x z) (k : c.Rep y w) : c.Rep (x+y) (z+w) := by
  obtain ⟨b,rfl,a,u,v,t⟩ := h
  obtain ⟨d,rfl,a',u',v',t'⟩ := k
  exact ⟨b+d,map_add ..,a+a',by rw [map_add,map_add,u,u'],
    by rw [map_add,map_add,v,v'],by rw [map_add,map_add,t,t']⟩

lemma Rep.neg (h : c.Rep x z) : c.Rep (-x) (-z) := by
  obtain ⟨b,rfl,a,u,v,t⟩ := h
  exact ⟨-b,map_neg ..,-a,by rw [map_neg,map_neg,u],
    by rw [map_neg,map_neg,v],by rw [map_neg,map_neg,t]⟩

lemma Rep.cycle (h : c.Rep x z) : M.Rsections.Cycle z := by
  obtain ⟨b,-,a,u,v,t⟩ := h
  rw [c.ge.cycle_iff_low deg01 deg12, ← v, ← t]
  refine ⟨?_,?_,?_⟩
  · rw [← AbSh.Hom.comp_d0, c.comm₁, AbSh.Hom.zero_d0]; rfl
  · rw [← AbSh.Hom.comp_d1, c.comm₀, AbSh.Hom.comp_d1, u, AbSh.Hom.δ0_d0]
  · have hd : q.kernel.δ1 a = 0 :=
      q.kernelι.d2_injective q.kernelι_injective (by
        rw [← AbSh.Hom.δ1_d1,u,AbSh.δ1_δ0,map_zero])
    rw [AbSh.Hom.δ1_d1,hd,map_zero]

lemma Rep.bdry (h : c.Rep 0 z) : M.Rsections.Bdry z := by
  obtain ⟨b,e,a,u,v,t⟩ := h
  obtain ⟨r,rfl⟩ := (q.kernelι.d0_exact q q.kernelι_exact b).mp e
  rw [c.ge.bdry_iff_low deg01, ← v, ← t]
  refine ⟨c.h₀.d0 r, ?_,?_⟩
  · rw [← AbSh.Hom.comp_d0,c.comm₀]; rfl
  · rw [AbSh.Hom.δ0_d0,q.kernelι.d1_injective q.kernelι_injective
      (u.trans (AbSh.Hom.δ0_d0 ..))]

lemma Rep.cl_eq (h : c.Rep x z) (k : c.Rep x w) :
    M.Rsections.cl z = M.Rsections.cl w := by
  have t := h.add k.neg
  rw [add_neg_cancel, ← sub_eq_add_neg] at t
  rw [← sub_eq_zero, ← Cx.cl_sub h.cycle k.cycle, Cx.cl_eq_zero t.cycle]
  exact t.bdry

variable (c)

/-- Delta class; meaningful on global sections. -/
def δ (x : C.D0) : M.Rsections.H 1 :=
  M.Rsections.cl (Classical.epsilon (c.Rep x))

variable {c} in
lemma Rep.δ_eq (h : c.Rep x z) : c.δ x = M.Rsections.cl z :=
  Rep.cl_eq (Classical.epsilon_spec ⟨_, h⟩) h

lemma δ_add (hx : C.sheets.Global x) (hy : C.sheets.Global y) :
    c.δ (x+y) = c.δ x + c.δ y := by
  obtain ⟨z,h⟩ := c.exists_rep hx
  obtain ⟨w,k⟩ := c.exists_rep hy
  rw [(h.add k).δ_eq, h.δ_eq, k.δ_eq, Cx.cl_add h.cycle k.cycle]

lemma rep_of_global (b : B.D0) (hb : B.sheets.Global b)
    (s : M.globalCx.E 1)
    (h : ∀ p, c.h₁.app p (b p) = (M.sectionEval (Sh.const S Unit) p ()).f 1 s) :
    c.Rep (q.d0 b) (M.intoRsections.f 1 s) := by
  refine ⟨b,rfl,0,?_,?_,?_⟩
  · rw [map_zero,(B.δ0_zero_iff _).mpr hb]
  · rw [front_into]
    exact funext h
  · rw [map_zero,side_into]

section

variable {B' : AbSh T} {C' : AbSh T} {q' : B'.Hom C'} {M' : CxSh T}

/-- Naturality criterion (the last condition asks that the h₀ maps
commute on pairs of kernel elements related by f). -/
lemma map_δ (c' : Connecting q' M')
    (u : M.Arrow M')
    (f : (u.base.pullAb B).Hom B') (g : (u.base.pullAb C).Hom C')
    (w : ∀ p b, q'.app p (f.app p b) = g.app p (q.app _ b))
    (w₁ : ∀ p b, c'.h₁.app p (f.app p b) = (u.app p).f 1 (c.h₁.app _ b))
    (w₀ : ∀ p t t', q'.kernelι.app p t' = f.app p (q.kernelι.app _ t) →
      c'.h₀.app p t' = (u.app p).f 0 (c.h₀.app _ t))
    (hx : C.sheets.Global x) :
    u.rg.H 1 (c.δ x) = c'.δ (fun p => g.app p (x (u.base p))) := by
  obtain ⟨z,hz⟩ := c.exists_rep hx
  rw [hz.δ_eq, u.rg.H_cl hz.cycle]
  symm
  apply Rep.δ_eq
  obtain ⟨b,rfl,a,ha,h₁,h₀⟩ := hz
  let F : B.Arrow B' := .ofHom u.base f
  let aF : q.kernel.Arrow q'.kernel := F.restrict q.kernel_open q'.kernel_open (by
    intro p t ht
    change q.app _ t = 0 at ht
    change q'.app p (f.app p t) = 0
    exact (w p t).trans ((congrArg (g.app p) ht).trans (map_zero _)))
  refine ⟨F.d0 b, funext fun p => w p _, aF.d1 a, ?_, ?_, ?_⟩
  · have v : q'.kernelι.arrow.comp aF = F.comp q.kernelι.arrow :=
      AbSh.Arrow.ext (by
        change (u.base.comp (.id _)) = (Geom.id _).comp u.base
        simp) fun _ => .refl _
    rw [← AbSh.Hom.arrow_d1, ← AbSh.Arrow.comp_d1, v,
      AbSh.Arrow.comp_d1, AbSh.Hom.arrow_d1, ha, AbSh.Arrow.δ0_d0]
  · rw [u.front_rg,← h₁]; exact funext fun p => w₁ p _
  · have v : c'.h₀.arrow.comp aF = (u.term 0).comp c.h₀.arrow :=
      AbSh.Arrow.ext (by
        change (u.base.comp (.id _)) = (Geom.id _).comp u.base
        simp) fun p => heq_of_eq (AddMonoidHom.ext fun t => w₀ p t _ rfl)
    rw [u.side_rg, ← h₀, ← AbSh.Hom.arrow_d1, ← AbSh.Arrow.comp_d1,
      v, AbSh.Arrow.comp_d1, AbSh.Hom.arrow_d1]

end

open AbSh in
/-- Computation by transgression from constant coefficients.

Suppose on T, with constant coefficients P, a 1-cocycle becomes the
boundary of some b with coefficients D. Then we can recognize its
pullback (along a given coefficient map from P to M) as a delta class, if:

* there is a compatible map from D to B killing P in C (with h₀ on P
  given by the coefficient map), and
* h₁ kills b.
-/
lemma δ_of_constant
    {P : Type*} [AddCommGroup P] {D : AbSh T}
    (u : (CxSh.const T (Cx.single 0 P)).Arrow M)
    (v : (AbSh.const T P).Hom D)
    (f : (u.base.pullAb D).Hom B)
    {z : (CxSh.const T (Cx.single 0 P)).Rsections.E 1}
    (hz : (CxSh.const T (Cx.single 0 P)).Rsections.Cycle z)
    (b : D.D0)
    (e : v.d1 (constantE1 T P z) = D.δ0 b)
    (w : ∀ p a, q.app p (f.app p (v.app _ a)) = 0)
    (w₀ : ∀ p a t, q.kernelι.app p t = f.app p (v.app _ a) →
      c.h₀.app p t = (u.app p).f 0 (Cx.single.mk 0 a))
    (w₁ : ∀ p, c.h₁.app p (f.app p (b (u.base p))) = 0)
    (wx : ∀ p, q.app p (f.app p (b (u.base p))) = x p) :
    c.δ x = u.rg.H 1 ((CxSh.const T (Cx.single 0 P)).Rsections.cl z) := by
  let F : D.Arrow B := .ofHom u.base f
  let G : (AbSh.const T P).Arrow q.kernel :=
    (F.comp v.arrow).liftSub q.kernel_open w
  rw [u.rg.H_cl hz]
  apply Rep.δ_eq
  refine ⟨F.d0 b, funext wx, G.d1 (constantE1 T P z), ?_, ?_, ?_⟩
  · have k : q.kernelι.arrow.comp G = F.comp v.arrow :=
      AbSh.Arrow.ext (Geom.comp_id _) fun _ => .refl _
    rw [← AbSh.Hom.arrow_d1, ← AbSh.Arrow.comp_d1, k, AbSh.Arrow.comp_d1,
      AbSh.Hom.arrow_d1,e,AbSh.Arrow.δ0_d0]
  · rw [front_rg_constant]; exact funext w₁
  · have k : c.h₀.arrow.comp G =
        (u.term 0).comp (constantAsSingle T P 0).lift.arrow :=
      AbSh.Arrow.ext (Geom.comp_id _) fun p =>
        heq_of_eq (AddMonoidHom.ext fun a => w₀ p a _ rfl)
    rw [← AbSh.Hom.arrow_d1, ← AbSh.Arrow.comp_d1, k, side_rg_constant]

end Connecting
end CxSh
end OAI.NumberTheory.Transcendence
