module

public import OAI.Yamabe.Cohomology.Presheaf
public import Mathlib.LinearAlgebra.Prod

namespace OAI

/-! The relative cone and its cohomology sequence.

For a degree-0 map f : X → Y, our cone in degree n has components
Xⁿ × Yⁿ⁻¹, differential (dx, fx - dy). Thus for example for the
restriction of cochains on a space to cochains on a subspace it
models relative cohomology, without a shift.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace Yamabe.Cohomology.AlexanderSpanier
namespace RationalComplex.Hom

variable {X : RationalComplex} {Y : RationalComplex} (f : X.Hom Y)

/-- Relative cone. -/
@[implicit_reducible] def cone : RationalComplex where
  carrier := X × Y
  p n := LinearMap.prodMap (X.p n) (Y.p (n-1))
  d := (X.d ∘ₗ LinearMap.fst ..).prod
      ((f.f ∘ₗ LinearMap.fst ..) - (Y.d ∘ₗ LinearMap.snd ..))
  project_comp m n z := by
    ext
    · simp only [LinearMap.prodMap_apply, X.project_comp]; split <;> rfl
    · simp only [LinearMap.prodMap_apply, Y.project_comp, sub_left_inj]; split <;> rfl
  d_comp_d z := by ext <;> simp [f.d]
  d_project n z := by ext <;> simp [X.d_project, Y.d_project, f.p]

theorem cone_d (z : f.cone) :
    f.cone.d z = (X.d z.1, f z.1 - Y.d z.2) := rfl

theorem cone_p (n : ℤ) (z : f.cone) :
    f.cone.p n z = (X.p n z.1, Y.p (n-1) z.2) := rfl

theorem cone_cocycle (z : f.cone) :
    f.cone.d z = 0 ↔ X.d z.1 = 0 ∧ Y.d z.2 = f z.1 := by
  rw [cone_d, Prod.ext_iff]
  exact and_congr Iff.rfl (sub_eq_zero.trans eq_comm)

theorem cone_hasDegree (n : ℤ) (z : f.cone) :
    f.cone.HasDegree n z ↔ X.HasDegree n z.1 ∧ Y.HasDegree (n-1) z.2 := by
  rw [HasDegree,cone_p,Prod.ext_iff]; rfl

def fst : f.cone.Hom X where
  f := LinearMap.fst ..
  d _ := rfl
  p _ _ := rfl

def inr : Y →ₗ[ℚ] f.cone := LinearMap.inr ..

@[simp] theorem fst_apply (z : f.cone) : f.fst z = z.1 := rfl
theorem inr_apply (y : Y) : f.inr y = (0,y) := rfl

theorem d_inr (y : Y) : f.cone.d (f.inr y) = f.inr (-Y.d y) := by
  rw [cone_d, inr_apply, inr_apply]; simp

theorem p_inr (n : ℤ) (y : Y) : f.cone.p n (f.inr y) = f.inr (Y.p (n-1) y) := by
  rw [cone_p, inr_apply, inr_apply]; simp

theorem dx_inr {y : Y} (dy : Y.d y = 0) : f.cone.d (f.inr y) = 0 := by
  rw [d_inr, dy, neg_zero, map_zero]

/-- Map in relative cone sequence, of degree +1. -/
def send : Y.H →ₗ[ℚ] f.cone.H :=
  f.cone.cl ∘ₗ f.inr ∘ₗ Y.representative

theorem send_cl {y : Y} (dy : Y.d y = 0) : f.send (Y.cl y) = f.cone.cl (f.inr y) := by
  refine Y.rcl_map (f.cone.cl ∘ₗ f.inr) ?_ dy
  intro z
  change f.cone.cl (f.inr (Y.d z)) = 0
  rw [← neg_neg (Y.d z), map_neg, ← d_inr, map_neg, RationalComplex.cl_d, neg_zero]

theorem π_send (n : ℤ) (b : Y.H) :
    f.cone.π n (f.send b) = f.send (Y.π (n-1) b) := by
  obtain ⟨y,dy,rfl⟩ := Y.cl_surjective b
  rw [Y.π_cl _ dy, send_cl _ dy, f.cone.π_cl _ (f.dx_inr dy),
    send_cl _ (by rw [Y.d_project, dy, map_zero]), p_inr]

theorem classHasDegree_send {n : ℤ} {b : Y.H} (hb : Y.ClassHasDegree n b) :
    f.cone.ClassHasDegree (n+1) (f.send b) := by
  rw [ClassHasDegree,π_send,add_sub_cancel_right,hb.eq]

theorem classHasDegree_send' {n : ℤ} {b : Y.H} (hb : Y.ClassHasDegree (n-1) b) :
    f.cone.ClassHasDegree n (f.send b) := by
  rw [ClassHasDegree,π_send,hb.eq]

theorem atX (a : X.H) : f.onCohomology a = 0 ↔ ∃ c, f.fst.onCohomology c = a := by
  constructor
  · obtain ⟨x,dx,rfl⟩ := X.cl_surjective a
    rw [f.h_cl dx, Y.cl_zero (f.dx dx)]
    rintro ⟨y,dy⟩
    exact ⟨_, f.fst.h_cl ((f.cone_cocycle (x,y)).mpr ⟨dx,dy⟩)⟩
  · rintro ⟨c,rfl⟩
    obtain ⟨z,dz,rfl⟩ := f.cone.cl_surjective c
    obtain ⟨dx,dy⟩ := (f.cone_cocycle _).mp dz
    rw [f.fst.h_cl dz,fst_apply,f.h_cl dx,← dy,Y.cl_d]

theorem atY (b : Y.H) : f.send b = 0 ↔ ∃ a, f.onCohomology a = b := by
  constructor
  · obtain ⟨y,dy,rfl⟩ := Y.cl_surjective b
    rw [send_cl _ dy,f.cone.cl_zero (f.dx_inr dy)]
    rintro ⟨z,dz⟩
    have dx : X.d z.1 = 0 := congrArg Prod.fst dz
    have h : f z.1 - Y.d z.2 = y := congrArg Prod.snd dz
    exact ⟨X.cl z.1, by rw [f.h_cl dx,← h,map_sub,Y.cl_d,sub_zero]⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨x,dx,rfl⟩ := X.cl_surjective a
    rw [f.h_cl dx, send_cl _ (f.dx dx)]
    have hz : f.cone.d (x,0) = f.inr (f x) := by simp [cone_d,dx,inr_apply]
    rw [← hz,f.cone.cl_d]

theorem atCone (c : f.cone.H) : f.fst.onCohomology c = 0 ↔ ∃ b, f.send b = c := by
  constructor
  · obtain ⟨z,dz,rfl⟩ := f.cone.cl_surjective c
    obtain ⟨dx,dy⟩ := (f.cone_cocycle _).mp dz
    rw [f.fst.h_cl dz,fst_apply,X.cl_zero dx]
    rintro ⟨x,hx⟩
    refine ⟨Y.cl (z.2 - f x), ?_⟩
    have hz : f.inr (z.2 - f x) = z - f.cone.d (x,0) := by
      rw [cone_d,inr_apply]
      apply Prod.ext
      · exact (sub_eq_zero.mpr hx.symm).symm
      · change _ = z.2 - (f x - Y.d 0)
        rw [map_zero, sub_zero]
    rw [send_cl _ (by rw [map_sub,dy,f.d,hx,sub_self]),hz,map_sub,f.cone.cl_d,sub_zero]
  · rintro ⟨b,rfl⟩
    obtain ⟨y,dy,rfl⟩ := Y.cl_surjective b
    rw [send_cl _ dy,f.fst.h_cl (f.dx_inr dy)]
    exact map_zero _

@[simp] theorem send_h (a : X.H) : f.send (f.onCohomology a) = 0 := (f.atY _).mpr ⟨_,rfl⟩
@[simp] theorem fst_send (b : Y.H) : f.fst.onCohomology (f.send b) = 0 := (f.atCone _).mpr ⟨_,rfl⟩
@[simp] theorem h_fst (c : f.cone.H) : f.onCohomology (f.fst.onCohomology c) = 0 := (f.atX _).mpr ⟨_,rfl⟩

variable {n : ℤ}

theorem atX_classHasDegree {a} (ha : X.ClassHasDegree n a) :
    f.onCohomology a = 0 ↔ ∃ c, f.cone.ClassHasDegree n c ∧ f.fst.onCohomology c = a := by
  rw [atX]
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨_,f.cone.classHasDegree_π n c,by rw [← f.fst.π,hc,ha.eq]⟩
  · rintro ⟨c,_,hc⟩
    exact ⟨_,hc⟩

theorem atY_classHasDegree {b} (hb : Y.ClassHasDegree n b) :
    f.send b = 0 ↔ ∃ a, X.ClassHasDegree n a ∧ f.onCohomology a = b := by
  rw [atY]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨_,X.classHasDegree_π n a,by rw [← f.π,ha,hb.eq]⟩
  · rintro ⟨a,_,ha⟩
    exact ⟨_,ha⟩

theorem atCone_classHasDegree {c} (hc : f.cone.ClassHasDegree n c) :
    f.fst.onCohomology c = 0 ↔ ∃ b, Y.ClassHasDegree (n-1) b ∧ f.send b = c := by
  rw [atCone]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨_,Y.classHasDegree_π (n-1) b,by rw [← π_send,hb,hc.eq]⟩
  · rintro ⟨b,_,hb⟩
    exact ⟨_,hb⟩

theorem fst_injective (hs : f.SurjectiveAt (n-1)) : f.fst.InjectiveAt n := by
  intro c hc e
  obtain ⟨b,hb,rfl⟩ := (f.atCone_classHasDegree hc).mp e
  exact (f.atY_classHasDegree hb).mpr (hs _ hb)

theorem cone_vanishes_iff : f.cone.Vanishes n ↔ f.InjectiveAt n ∧ f.SurjectiveAt (n-1) := by
  constructor
  · intro h
    constructor
    · intro a ha e
      obtain ⟨c,hc,rfl⟩ := (f.atX_classHasDegree ha).mp e
      rw [h _ hc,map_zero]
    · intro b hb
      exact (f.atY_classHasDegree hb).mp (h _ (f.classHasDegree_send' hb))
  · rintro ⟨hi,hs⟩ c hc
    exact f.fst_injective hs _ hc (hi _ (f.fst.maps_classHasDegree hc) (f.h_fst c))

theorem cone_vanishes (hx : X.Vanishes n) (hy : Y.Vanishes (n-1)) : f.cone.Vanishes n :=
  f.cone_vanishes_iff.mpr ⟨fun _ ha _ => hx _ ha, fun _ hb =>
    ⟨0, X.classHasDegree_zero _, (map_zero _).trans (hy _ hb).symm⟩⟩

theorem iso_iff_cone : f.QuasiIso ↔ ∀ i, f.cone.Vanishes i := by
  simp only [cone_vanishes_iff]
  exact ⟨fun h i => ⟨(h i).1,(h _).2⟩,
      fun h i => ⟨(h i).1,by simpa using (h (i+1)).2⟩⟩

section
variable {X' : RationalComplex} {Y' : RationalComplex} (g : X'.Hom Y')
    (u : X.Hom X') (v : Y.Hom Y') (h : ∀ x, v (f x) = g (u x))

/-- Induced map on cones. -/
def coneMap (h : ∀ x, v (f x) = g (u x)) : f.cone.Hom g.cone where
  f := LinearMap.prodMap u.f v.f
  d z := by
    rw [cone_d,cone_d]
    change (X'.d (u z.1),g (u z.1) - Y'.d (v z.2)) =
      (u (X.d z.1), v (f z.1 - Y.d z.2))
    rw [map_sub,u.d,v.d,h]
  p n z := by
    rw [cone_p,cone_p]
    exact Prod.ext (u.p ..) (v.p ..)

theorem coneMap_apply (z) : f.coneMap g u v h z = (u z.1,v z.2) := rfl

theorem coneMap_fst (c) : u.onCohomology (f.fst.onCohomology c) = g.fst.onCohomology
    ((f.coneMap g u v h).onCohomology c) := by
  rw [← comp_h, ← comp_h]
  rfl

theorem coneMap_send (b) : (f.coneMap g u v h).onCohomology (f.send b) = g.send
    (v.onCohomology b) := by
  obtain ⟨y,dy,rfl⟩ := Y.cl_surjective b
  rw [v.h_cl dy, send_cl _ dy, send_cl _ (v.dx dy), h_cl _ (f.dx_inr dy),
    coneMap_apply,inr_apply,inr_apply]
  simp

end

end RationalComplex.Hom

namespace Presheaf.Map
open TopologicalSpace

variable {T : Type*} [TopologicalSpace T] {F : Presheaf T} {G : Presheaf T} (f : F.Map G)

/-- Relative cone on opens. -/
@[implicit_reducible] def cone : Presheaf T where
  sections U := (f U).cone
  res e := RationalComplex.Hom.coneMap _ _ _ _ (f.comm e)
  self _ _ := Prod.ext (F.self ..) (G.self ..)
  trans _ _ _ := Prod.ext (F.trans ..) (G.trans ..)

variable {U V : Opens T}

theorem res_fst (e : V ≤ U) (c : (f.cone U).H) :
    (F.res e).onCohomology ((f U).fst.onCohomology c) = (f V).fst.onCohomology ((f.cone.res e).onCohomology c) :=
  RationalComplex.Hom.coneMap_fst _ _ _ _ (f.comm e) _

theorem res_send (e : V ≤ U) (b : (G U).H) :
    (f.cone.res e).onCohomology ((f U).send b) = (f V).send ((G.res e).onCohomology b) :=
  RationalComplex.Hom.coneMap_send _ _ _ _ (f.comm e) _

theorem cone_flabby (hf : F.Flabby) (hg : G.Flabby) : f.cone.Flabby where
  surj e z := by
    obtain ⟨x,hx⟩ := hf.surj e z.1
    obtain ⟨y,hy⟩ := hg.surj e z.2
    exact ⟨(x,y),Prod.ext hx hy⟩
  ext _ _ h := by
    apply Prod.ext
    · refine hf.ext _ _ (fun x hx => ?_)
      obtain ⟨V,hV,e,he⟩ := h x hx
      exact ⟨_,hV,e,congrArg Prod.fst he⟩
    · refine hg.ext _ _ (fun x hx => ?_)
      obtain ⟨V,hV,e,he⟩ := h x hx
      exact ⟨_,hV,e,congrArg Prod.snd he⟩
  glue V hx e z h := by
    obtain ⟨x,hx'⟩ := hf.glue V hx e (fun i => (z i).1)
      (fun i j => congrArg Prod.fst (h i j))
    obtain ⟨y,hy'⟩ := hg.glue V hx e (fun i => (z i).2)
      (fun i j => congrArg Prod.snd (h i j))
    exact ⟨(x,y),fun i => Prod.ext (hx' i) (hy' i)⟩

theorem cone_safe (hf : F.BoundedBelow) (hg : G.BoundedBelow) : f.cone.BoundedBelow := by
  obtain ⟨m,hm⟩ := hf
  obtain ⟨n,hn⟩ := hg
  exact ⟨min m n, fun U i hi => (f U).cone_vanishes (hm U i (by omega)) (hn U (i-1) (by omega))⟩

end Presheaf.Map
end Yamabe.Cohomology.AlexanderSpanier

end

end

end OAI
