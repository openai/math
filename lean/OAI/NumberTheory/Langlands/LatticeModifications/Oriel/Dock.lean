module

import OAI.NumberTheory.Langlands.DG.DMap.DMapExact

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Inlet
public import OAI.NumberTheory.Langlands.LatticeModifications.Narrow

/-!
# Subobject calculus from high evaluations

For a shining beam covering all prices (or the prices of interest),
high evaluations are jointly detecting in the sense needed for comparing
subobjects: if arrows with common target *look* monic in hearts there,
then

* factorization is detected;
* being isomorphic over target is detected;
* `Dock` is detected.

Here `Dock` is a way to express by triangles a transverse intersection,
exactly what's needed for additivity later:
`Dock K A B` if K→U factors through A and
K → A → (U/B) is a triangle, quotient in triangles.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe Filter

section
variable {C : Type*} [Category* C] {X Y Z U : C}

def Leads (a : X ⟶ U) (b : Y ⟶ U) : Prop := ∃ t, a = t ≫ b

theorem Leads.cancel {a : X ⟶ U} {b : Y ⟶ U} (f : U ⟶ Z) [Mono f]
    (h : Leads (a ≫ f) (b ≫ f)) : Leads a b := by
  obtain ⟨t,e⟩ := h
  exact ⟨_,(cancel_mono f).mp (e.trans (Category.assoc ..).symm)⟩

theorem Leads.trans {a : X ⟶ U} {b : Y ⟶ U} {c : Z ⟶ U}
    (h : Leads a b) (k : Leads b c) : Leads a c := by
  obtain ⟨_,rfl⟩ := h
  obtain ⟨_,rfl⟩ := k
  exact ⟨_,(Category.assoc ..).symm⟩


theorem Same.leads {a : X ⟶ U} {b : Y ⟶ U} (h : Same a b) : Leads a b := by
  obtain ⟨_,e⟩ := h
  exact ⟨_,e⟩
end

section
variable {C : TriCat.{0}} {X Y Z U V : C} {k : X ⟶ U} {a : Y ⟶ U} {b : Z ⟶ U}

/-- Triangle K → A → (U/B). -/
def Dock (k : X ⟶ U) (a : Y ⟶ U) (b : Z ⟶ U) : Prop :=
  ∃ t : X ⟶ Y, k = t ≫ a ∧ ∃ (Q : C) (q : U ⟶ Q), C.tri b q ∧ C.tri t (a ≫ q)

namespace Dock

theorem leads (h : Dock k a b) : Leads k a := by
  obtain ⟨_,e,_⟩ := h
  exact ⟨_,e⟩

theorem withCone (h : Dock k a b) {q : U ⟶ V} (tq : C.tri b q) :
    ∃ t : X ⟶ Y, k = t ≫ a ∧ C.tri t (a ≫ q) := by
  obtain ⟨_,e,_,_,t,d⟩ := h
  obtain ⟨i,rfl⟩ := t.cone_iso tq
  exact ⟨_, e, d.of_iso (.refl _) (.refl _) i⟩

variable {X' Y' Z' : C} {k' : X' ⟶ V} {a' : Y' ⟶ V} {b' : Z' ⟶ V}



theorem transfer (i : U ≅ V)
    (hk : Same (k ≫ i.hom) k') (ha : Same (a ≫ i.hom) a') (hb : Same (b ≫ i.hom) b')
    (h : Dock k' a' b') : Dock k a b := by
  obtain ⟨I,hi⟩ := hk
  obtain ⟨J,hj⟩ := ha
  obtain ⟨K,hl⟩ := hb
  obtain ⟨t,rfl,Q,q,tq,d⟩ := h
  refine ⟨I.hom ≫ t ≫ J.inv, (cancel_mono i.hom).mp ?_, Q, i.hom ≫ q,
    tq.of_iso K.symm i.symm (.refl _) ?_, d.of_iso I.symm J.symm (.refl _) (by simp) ?_⟩
  · rw [hi, Category.assoc _ a, hj]
    simp
  · rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp,←Category.assoc,←hl]
    simp
  · rw [Iso.symm_hom,Iso.eq_inv_comp]
    rw [Iso.refl_hom,Category.comp_id, ←Category.assoc, ←hj, Category.assoc]
end Dock
end

section

variable {M : Metal} {X Y U V : M.C.Obj}

/-- Source, target and cone lie in the heart. -/
def Green (M : Metal) {X U : M.C.Obj} (a : X ⟶ U) : Prop :=
  M.ok X ∧ M.ok U ∧ ∃ (Q : M.C.Obj) (q : U ⟶ Q), M.C.triCat.tri a q ∧ M.ok Q

private theorem ok_iso (i : X ≅ Y) (h : M.ok X) : M.ok Y :=
  ⟨M.price.high_iso h.1 i, M.price.low_iso h.2 i⟩


namespace Green
variable {a : X ⟶ U} {b : Y ⟶ V}

theorem cone (h : Green M a) {q : U ⟶ V} (t : M.C.triCat.tri a q) : M.ok V := by
  obtain ⟨_,_,_,_,s,x⟩ := h
  obtain ⟨i,_⟩ := s.cone_iso t
  exact ok_iso i x

theorem inlet (h : Green M a) : Inlet M.price (-1/2) a := by
  obtain ⟨x,_,_,_,s,y⟩ := h
  exact ⟨x.1, _,_,s,y.2⟩

theorem transfer (i : U ≅ V) (e : Same (a ≫ i.hom) b) (h : Green M b) : Green M a := by
  obtain ⟨I,g⟩ := e
  obtain ⟨x,u,_,q,t,y⟩ := h
  exact ⟨ok_iso I.symm x, ok_iso i.symm u, _, i.hom ≫ q, t.of_iso I.symm i.symm (.refl _)
    (by rw [Iso.symm_hom,Iso.symm_hom,Iso.eq_inv_comp,←Category.assoc,←g]; simp), y⟩

theorem map {N : Metal} {F : M.C.triCat ⥤ N.C.triCat} (d : M.price.Display N.price F)
    (h : Green M a) : Green N (F.map a) := by
  obtain ⟨x,u,_,_,t,y⟩ := h
  exact ⟨⟨d.high x.1,d.low x.2⟩, ⟨d.high u.1,d.low u.2⟩, _,_,d.exact t, d.high y.1,d.low y.2⟩

end Green
end


variable {σ : Type} {d : σ → ℕ} {C : DGCat.{0}} [Stable C] {M : Metal}

def Bright (j : Light C M d) {X U : C.Obj} (a : X ⟶ U) :=
  ∀ᶠ t in atTop, Green M ((j.eval t).map a)

/-- Conservative on the lit part of the section category. -/
structure Vivid (j : Light C M d) : Prop where
  detect {X Y : C.Obj} : j.Lit X → j.Lit Y → ∀ {f g : X ⟶ Y},
    (∀ᶠ t in atTop, (j.eval t).map f = (j.eval t).map g) → f = g
  iso {X Y : C.Obj} : j.Lit X → j.Lit Y → ∀ f : X ⟶ Y,
    (∀ᶠ t in atTop, IsIso ((j.eval t).map f)) → IsIso f

theorem vivid [Fintype σ] [PricingAPI] [PrismLaw]
    {ι : Type} {L : Lab ι} {s : Stencil σ ι} {p r} {j : Light C M d}
    (h : Light.Shines j L s p r) (m : M.Good) (c : s.Covers L) : Vivid j where
  detect x y := h.detect m c x y
  iso x y := h.iso m c x y

theorem exact_eval (j : Light C M d) (t : σ → ℚ) :
    TriCat.Exact (C := C.triCat) (D := M.C.triCat) (j.eval t) :=
  (DMap.exact j).comp (Probe.eval_exact ..)


variable {j : Light C M d} {X Y Z U : C.Obj}
  {k : X ⟶ U} {a : Y ⟶ U} {b : Z ⟶ U}

omit [Stable C] in
theorem Bright.source (h : Bright j k) : j.Lit X :=
  h.mono fun _ g => g.1

omit [Stable C] in
theorem Bright.target (h : Bright j k) : j.Lit U :=
  h.mono fun _ g => g.2.1

theorem Bright.cone (h : Bright j k) {q : U ⟶ Y} (t : C.triCat.tri k q) : j.Lit Y :=
  h.mono fun _ g => g.cone (exact_eval j _ t)


namespace Vivid
variable (v : Vivid j)
include v

theorem leads (x : j.Lit X) (ha : Bright j a)
    (h : ∀ᶠ t in atTop, Leads ((j.eval t).map k) ((j.eval t).map a)) :
    Leads k a := by
  obtain ⟨_,q,t⟩ := C.triCat.cone a
  have z : k ≫ q = 0 := v.detect x (ha.cone t) (h.mono fun i ⟨_,e⟩ => by
    rw [Functor.map_comp, e, Category.assoc, (exact_eval j i t).comp,
      Limits.comp_zero, (exact_eval j i).map_zero])
  obtain ⟨_,e⟩ := t.lift z
  exact ⟨_,e.symm⟩


theorem same (ha : Bright j a)
    (h : ∀ᶠ t in atTop, Same ((j.eval t).map k) ((j.eval t).map a)) :
    Same k a := by
  have x : j.Lit X := (h.and ha).mono fun _ ⟨⟨i,_⟩,g⟩ => ok_iso i.symm g.1
  obtain ⟨f,rfl⟩ := v.leads x ha (h.mono fun _ e => e.leads)
  have : IsIso f := v.iso x ha.source f ((h.and ha).mono fun _ ⟨⟨i,e⟩,g⟩ => by
    rw [Functor.map_comp] at e
    rw [g.inlet.ext (ok_iso i.symm g.1).1 e]
    infer_instance)
  exact ⟨asIso f,rfl⟩

theorem reflect {g : U ⟶ Z} (x : j.Lit X) (z : j.Lit Z)
    (h : ∀ᶠ t in atTop, M.C.triCat.tri ((j.eval t).map k) ((j.eval t).map g)) :
    C.triCat.tri k g := by
  obtain ⟨Q,q,t⟩ := C.triCat.cone k
  obtain ⟨f,rfl⟩ := t.desc (v.detect x z (h.mono fun i e => by
    rw [Functor.map_comp, e.comp, (exact_eval j i).map_zero]))
  have y : j.Lit Q := (h.and z).mono fun i ⟨e,m⟩ => by
    obtain ⟨l,_⟩ := e.cone_iso (exact_eval j i t)
    exact ok_iso l m

  have : IsIso f := v.iso y z f ((h.and (x.and z)).mono fun i ⟨e,n,m⟩ => by
    obtain ⟨l,p⟩ := (exact_eval j i t).cone_iso e
    rw [M.price.desc_ext (exact_eval j i t) n.1 m.2
      ((Functor.map_comp ..).symm.trans p.symm)]
    infer_instance)
  exact t.of_iso (.refl _) (.refl _) (asIso f)


theorem dock (x : j.Lit X) (ha : Bright j a) (hb : Bright j b)
    (h : ∀ᶠ t in atTop, Dock (C := M.C.triCat)
      ((j.eval t).map k) ((j.eval t).map a) ((j.eval t).map b)) :
    Dock (C := C.triCat) k a b := by
  obtain ⟨f,rfl⟩ := v.leads x ha (h.mono fun _ e => e.leads)
  obtain ⟨Q,q,t⟩ := C.triCat.cone b
  refine ⟨_,rfl,_,_,t,v.reflect x (hb.cone t) ?_⟩
  exact (h.and (x.and ha)).mono fun i ⟨e,m,u⟩ => by
    obtain ⟨_,ee,g⟩ := e.withCone (exact_eval j i t)
    rw [Functor.map_comp] at ee
    rw [u.inlet.ext m.1 ee,Functor.map_comp]
    exact g

end Vivid
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
