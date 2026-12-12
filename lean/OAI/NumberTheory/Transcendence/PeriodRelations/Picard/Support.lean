module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Frame

/-!
# Chern classes with supports: the abstract cohomological construction

Works both in étale and analytic settings. The input is a short exact
sequence

    M → B → C

of abelian sheaves, with M constant. A 1-cocycle in C on X and
a trivialization on U produce an element of H¹(X,U;C).
Taking its connecting class (times minus one; see Chern for
conventions) gives an element of H²(X,U;M).

Restriction to (Y,V): suppose the 1-cocycle also has a trivialization
on Y. The difference of trivializations gives a global section s of C
on V. Then the class restricted to (Y,V) is

    δ(−conn(s)),

with δ the boundary H¹(V;M) → H²(Y,V;M).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Support
open Cx

/-! ## Useful elementary fiber facts -/

section

variable {A : Cx} {B : Cx} {C : Cx} {D : Cx} {E : Cx} {F : Cx}

variable {f : A ⟶ₖ B} {g : B ⟶ₖ C} {p : D ⟶ₖ E} {q : E ⟶ₖ F}
  (s : ShortExact f g) (t : ShortExact p q)
  {a : A ⟶ₖ D} {b : B ⟶ₖ E} {c : C ⟶ₖ F}
  (w₁ : b.comp f = p.comp a) (w₂ : c.comp g = q.comp b)

include s t in
theorem fiberShort :
    ShortExact (fiber.map _ _ w₁) (fiber.map _ _ w₂) where
  inj i x y h := fiber.ext (s.inj _ (by simpa using congrArg fiber.fst h))
    (t.inj _ (by simpa using congrArg fiber.snd h))
  exact i y := by
    constructor
    · intro h
      obtain ⟨x,hx⟩ := (s.exact i (fiber.fst y)).mp (by simpa using congrArg fiber.fst h)
      obtain ⟨z,hz⟩ := (t.exact _ (fiber.snd y)).mp (by simpa using congrArg fiber.snd h)
      exact ⟨fiber.mk x z, fiber.ext hx hz⟩
    · rintro ⟨x,rfl⟩
      exact fiber.ext ((s.exact i _).mpr ⟨_, rfl⟩) ((t.exact _ _).mpr ⟨_, rfl⟩)
  surj i y := by
    obtain ⟨x,hx⟩ := s.surj _ (fiber.fst y)
    obtain ⟨z,hz⟩ := t.surj _ (fiber.snd y)
    exact ⟨fiber.mk x z, fiber.ext hx hz⟩

theorem d01 : (0:ℤ)+1 = 1 := rfl
theorem d12 : (1:ℤ)+1 = 2 := rfl

theorem connFiber (x) :
    (fiberShort s t w₁ w₂).δ d12 (fiber.δ c d01 (-x)) =
      fiber.δ a d12 (t.δ d01 x) := by
  obtain ⟨y,z,h,rfl⟩ := t.lift_class d01 x
  rw [← cl_neg (t.cycle_g_of_lift d01 h),
    fiber.δ_cl _ (t.cycle_g_of_lift d01 h).neg, map_neg, neg_neg, t.δ_cl d01 h,
    fiber.δ_cl _ (t.cycle_of_lift d01 h)]
  have e : ((fiber.map _ _ w₂).f 1) (fiber.mk 0 y) =
      fiber.mk 0 (F.reindex rfl (q.f 0 y)) :=
    fiber.ext (map_zero (g.f 1)) rfl
  erw [← e]
  apply (fiberShort s t w₁ w₂).δ_cl
  apply fiber.ext
  · simp
  · change (p.f 1) (-z) = (b.f 1) 0 - E.d d01 y
    rw [map_zero, zero_sub, map_neg, h]

end

/-! ## Shorthand for the godement complexes -/

section
variable {P : Site} {Q : Site} {R : Site}
abbrev cochains (A : AbSh P) := (A.single 0).Rsections

variable {A : AbSh P} {B : AbSh Q} {C : AbSh R}

def arr (f : A.Arrow B) : cochains A ⟶ₖ cochains B := (f.single 0).rg

theorem arr_comp (g : B.Arrow C) (f : A.Arrow B) :
    arr (g.comp f) = (arr g).comp (arr f) := by
  rw [arr, AbSh.Arrow.single_comp, CxSh.Arrow.rg_comp]; rfl

theorem arr_hom {D : AbSh P} (f : A.Hom D) :
    arr f.arrow = (f.single 0).rg := by
  rw [arr, ← AbSh.Hom.single_arrow, CxSh.Hom.rg_arrow]

abbrev mk0 : A.D0 ≃+ (cochains A).E 0 := (A.asSingle 0).low0.symm
abbrev mk1 : A.D1 ≃+ (cochains A).E 1 := ((A.asSingle 0).low1 d01).symm

theorem d_mk0 (s : A.D0) : (cochains A).d d01 (mk0 s) = mk1 (A.δ0 s) := by
  apply ((A.asSingle 0).low1 d01).injective
  rw [CxSh.AsSingle.low1_d, mk0, mk1, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

theorem mk0_map (f : A.Arrow B) (s : A.D0) :
    (arr f).f 0 (mk0 s) = mk0 (f.d0 s) := by
  apply (B.asSingle 0).low0.injective
  rw [arr, (A.asSingle 0).low0_arrow _ _ _ (AbSh.asSingle_arrow f 0)]
  simp [mk0]

theorem mk1_map (f : A.Arrow B) (z : A.D1) :
    (arr f).f 1 (mk1 z) = mk1 (f.d1 z) := by
  apply ((B.asSingle 0).low1 d01).injective
  rw [arr, (A.asSingle 0).low1_arrow _ _ _ (AbSh.asSingle_arrow f 0)]
  simp [mk1]

def pair (f : A.Arrow B) (z : A.D1) (t : B.D0) : (fiber (arr f)).E 1 :=
  fiber.mk (mk1 z) (mk0 t)

theorem cycle_pair {f : A.Arrow B} {z : A.D1} {t : B.D0}
    (hz : A.δ1 z = 0) (ht : f.d1 z = B.δ0 t) :
    (fiber (arr f)).Cycle (pair f z t) := by
  have hz' : (cochains A).Cycle (mk1 z) :=
    ((A.asSingle 0).cycle_iff_low1 d01 _).mpr (by simpa [mk1])
  refine (fiber.cycle_iff _).mpr ⟨hz',?_⟩
  change (arr f).f 1 (mk1 z) = (cochains B).d d01 (mk0 t)
  rw [mk1_map, d_mk0, ht]

theorem fiber_pair {X : Cx} {Y : Cx} {f : X ⟶ₖ Y} (v : X.E 0) (t : Y.E 0)
    (h : (fiber f).Cycle (fiber.mk (X.d d01 v) t)) :
    (fiber f).cl (fiber.mk (X.d d01 v) t) =
      fiber.δ f d01 (-Y.cl (t - f.f 0 v)) := by
  have hs : Y.Cycle (t - f.f 0 v) := by
    rw [cycle_iff d01, map_sub, sub_eq_zero, Hom.comm]
    exact ((fiber.cycle_iff _).mp h).2.symm
  rw [← cl_neg hs, fiber.δ_cl d01 hs.neg]
  change _ = (fiber f).cl (fiber.mk (i := 1) 0 (- - (t - f.f 0 v)))
  erw [neg_neg, cl_eq_cl h, bdry_iff d01]
  · refine ⟨fiber.mk v 0, fiber.ext ?_ ?_⟩
    · exact (sub_zero (X.d d01 v)).symm
    · rw [fiber.snd_d, fiber.snd_mk, map_zero, sub_zero]
      exact (sub_sub_cancel t _).symm
  · rw [fiber.cycle_iff, fiber.fst_mk, fiber.snd_mk, map_zero]
    exact ⟨cycle_zero, (hs.d_zero d01).symm⟩

abbrev cl0 (s : A.D0) := (cochains A).cl (mk0 s)

theorem pair_eq {f : A.Arrow B} {z : A.D1} {t : B.D0}
    (h : (fiber (arr f)).Cycle (pair f z t))
    (v : A.D0) (hv : z = A.δ0 v) :
    (fiber (arr f)).cl (pair f z t) =
      fiber.δ (arr f) d01 (-cl0 (t - f.d0 v)) := by
  subst z
  rw [pair, ← d_mk0] at h ⊢
  rw [cl0, map_sub, ← mk0_map]
  exact fiber_pair _ _ h

end

/-! ## Constants, two presentations -/

open Constant

variable (M : Type) [AddCommGroup M]

abbrev coeff (P : Site) := (complex P M).Rsections

abbrev res {P : Site} {Q : Site} (p : Geom Q P) : coeff M P ⟶ₖ coeff M Q :=
  (CxSh.Arrow.const p (.id _)).rg

abbrev karr {P : Site} {Q : Site} (p : Geom Q P) := arrow p (AddMonoidHom.id M)

abbrev into (P : Site) : cochains (sheaf P M) ⟶ₖ coeff M P := (AbSh.single.toConst P 0 M).rg

theorem into_sq {P : Site} {Q : Site} (p : Geom Q P) :
    (res M p).comp (into M P) = (into M Q).comp (arr (karr M p)) := by
  rw [arr, res, into, into, ← CxSh.Hom.rg_arrow, ← CxSh.Hom.rg_arrow,
    ← CxSh.Arrow.rg_comp, ← CxSh.Arrow.rg_comp, karr, arrow, AbSh.single.toConst_natural,
    single.map_id]

abbrev intoRel {P : Site} {Q : Site} (p : Geom Q P) :=
  fiber.map _ _ (into_sq M p)

/-! ## Rows: SES of sheaves -/

universe u v

-- independent site and stalk universes
structure Row where
  site : Site.{u}
  B : AbSh.{u,v} site
  C : AbSh.{u,v} site
  i : (sheaf site M).Hom B
  g : B.Hom C
  ses : AbSh.ShortExact i g

variable {M}

namespace Row

variable (X U : Row.{u,v} M)

abbrev K := sheaf X.site M

abbrev left := (X.i.single 0).rg
abbrev right := (X.g.single 0).rg

theorem short : ShortExact X.left X.right := (X.ses.single 0).rg

theorem short_conn {i j : ℤ} (h : i+1=j) : X.short.δ h = X.ses.conn h := rfl

structure Map where
  base : Geom U.site X.site
  b : X.B.Arrow U.B
  c : X.C.Arrow U.C
  sqLeft : b.comp X.i.arrow = U.i.arrow.comp (karr M base)
  sqRight : c.comp X.g.arrow = U.g.arrow.comp b

namespace Map

variable {X U}
variable (p : X.Map U)

abbrev k := karr M p.base

theorem commL :
    (arr p.b).comp X.left = U.left.comp (arr p.k) := by
  rw [left,left, ← arr_hom, ← arr_hom, ← arr_comp, ← arr_comp, p.sqLeft]

theorem commR :
    (arr p.c).comp X.right = U.right.comp (arr p.b) := by
  rw [right,right, ← arr_hom, ← arr_hom, ← arr_comp, ← arr_comp, p.sqRight]

theorem short :
    ShortExact (fiber.map _ _ p.commL) (fiber.map _ _ p.commR) :=
  fiberShort X.short U.short _ _

/-- Supported class on a row map (thought of as induced by an
open inclusion). We input the actual cochains, intended to satisfy
`X.C.δ1 z = 0` and `p.c.d1 z = U.C.δ0 t`. -/
def supported (z : X.C.D1) (t : U.C.D0) : (fiber (res M p.base)).H 2 :=
  -(intoRel M p.base).H 2 (p.short.δ d12 ((fiber (arr p.c)).cl (pair p.c z t)))

attribute [local irreducible]
  CxSh.god CxSh.sectionCx CxSh.Arrow.rg CxSh.Hom.rg arr

variable {z : X.C.D1} {t : U.C.D0}

/-- After forgetting support we get the negative connecting class of z. -/
theorem π_supported (hz : X.C.δ1 z = 0) (ht : p.c.d1 z = U.C.δ0 t) :
    (fiber.π _).H 2 (p.supported z t) =
      -(into M X.site).H 2 (X.ses.conn d12 (X.C.clLow z)) := by
  rw [supported, map_neg, intoRel, Hom.H_square (fiber.π_map _ _ (into_sq M _)),
    ← p.short.naturality X.short
      (fiber.π _) (fiber.π _) (fiber.π _) (fiber.π_map .. |>.symm) (fiber.π_map .. |>.symm),
    Hom.H_cl _ (cycle_pair hz ht), X.short_conn]
  rfl

/-- If z itself admits an absolute trivialization v, the supported
class is a boundary from the difference of trivializations. -/
theorem trivialized
    (h : (fiber (arr p.c)).Cycle (pair p.c z t))
    (v : X.C.D0) (hv : z = X.C.δ0 v) :
    p.supported z t =
      fiber.δ (res M p.base) d12
        (-(into M U.site).H 1 (U.ses.conn d01 (cl0 (t - p.c.d0 v)))) := by
  rw [supported, pair_eq h v hv, connFiber X.short U.short p.commL p.commR, U.short_conn, map_neg]
  exact congrArg Neg.neg (DFunLike.congr_fun
    ((fiber.maps _ _ (into_sq M p.base)).comm_δ d12).symm _)

variable {Y V : Row.{u,v} M}

private theorem map_congr
    {A : Cx} {B : Cx} {A' : Cx} {B' : Cx} {f : A ⟶ₖ B} {g : A' ⟶ₖ B'}
    {a c : A ⟶ₖ A'} {b d : B ⟶ₖ B'} {h : g.comp a = b.comp f} {j : g.comp c = d.comp f}
    (ha : a = c) (hb : b = d) :
    fiber.map _ _ h = fiber.map _ _ j := by subst a b; rfl

/-- Localization formula. Here Y→X and V→U are allowed to be anything. -/
theorem pull_supported
    (q : Y.Map V) (a : X.Map Y) (d : U.Map V)
    (w : a.base.comp q.base = p.base.comp d.base)
    (wb : q.b.comp a.b = d.b.comp p.b)
    (wc : q.c.comp a.c = d.c.comp p.c)
    (wr : (res M q.base).comp (res M a.base) = (res M d.base).comp (res M p.base))
    (hz : X.C.δ1 z = 0) (ht : p.c.d1 z = U.C.δ0 t)
    (v : Y.C.D0) (hv : a.c.d1 z = Y.C.δ0 v) :
    (fiber.map _ _ wr).H 2 (p.supported z t) =
      fiber.δ (res M q.base) d12
        (-(into M V.site).H 1 (V.ses.conn d01 (cl0 (d.c.d0 t - q.c.d0 v)))) := by
  have e₁ : (arr q.k).comp (arr a.k) = (arr d.k).comp (arr p.k) := by
    rw [← arr_comp, ← arr_comp]
    exact congrArg _ (AbSh.Arrow.ext w (fun _ => HEq.rfl))
  have e₂ : (arr q.b).comp (arr a.b) = (arr d.b).comp (arr p.b) := by
    rw [← arr_comp, ← arr_comp, wb]
  have e₃ : (arr q.c).comp (arr a.c) = (arr d.c).comp (arr p.c) := by
    rw [← arr_comp, ← arr_comp, wc]
  have ei : (fiber.map _ _ wr).comp (intoRel M p.base) =
      (intoRel M q.base).comp (fiber.map _ _ e₁) := by
    rw [intoRel, intoRel, fiber.map_comp, fiber.map_comp]
    exact map_congr (into_sq M _) (into_sq M _)
  have hp : ((fiber.map _ _ e₃).f 1) (pair p.c z t) =
      pair q.c (a.c.d1 z) (d.c.d0 t) :=
    fiber.ext (mk1_map _ _) (mk0_map _ _)
  have hc := (cycle_pair hz ht)
  have hc' := hc.map (fiber.map _ _ e₃)
  rw [hp] at hc'
  rw [← q.trivialized hc' v hv, supported, supported, map_neg, Hom.H_square ei,
    ← p.short.naturality q.short _ (fiber.map _ _ e₂) (fiber.map _ _ e₃),
    Hom.H_cl _ hc, hp]
  · rw [fiber.map_comp, fiber.map_comp]
    exact map_congr a.commL.symm d.commL.symm
  · rw [fiber.map_comp, fiber.map_comp]
    exact map_congr a.commR.symm d.commR.symm

end Map
end Row

end OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Support
