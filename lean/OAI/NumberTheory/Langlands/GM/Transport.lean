module

public import OAI.NumberTheory.Langlands.GM.Rational
import OAI.NumberTheory.Langlands.FRep.SemisimpleGalois
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.GM.Class

/-!
# Field transport of rationality
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM


open LAG Module

variable {n k l : Type} [Fintype n] [DecidableEq n] [Field k] [Field l]
  {G : Subgroup (Gl n k)} {H : Subgroup (Gl n l)} {e : k ≃+* l}

@[simp]
theorem glCongr_symm (x : Gl n k) :
    glCongr e.symm (glCongr e x) = x :=
  (glCongr e).symm_apply_apply _

@[simp]
theorem glCongr_symm' (x : Gl n l) :
    glCongr e (glCongr e.symm x) = x :=
  (glCongr e).apply_symm_apply _

def Across (e : k ≃+* l) (G : Subgroup (Gl n k)) (H : Subgroup (Gl n l)) : Prop :=
  ∀ x, glCongr e x ∈ H ↔ x ∈ G

namespace Across

variable (h : Across e G H)
include h

theorem symm : Across e.symm H G := fun _ => by rw [← h, glCongr_symm']

def equiv : G ≃* H where
  toFun x := ⟨_, (h x).mpr x.property⟩
  invFun x := ⟨_, (h.symm x).mpr x.property⟩
  left_inv _ := Subtype.ext (glCongr_symm _)
  right_inv _ := Subtype.ext (glCongr_symm' _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

theorem map :
    G.map (glCongr e).toMonoidHom = H := by
  ext y
  obtain ⟨x,rfl⟩ := (glCongr e).surjective y
  simp [Subgroup.mem_map,h x]

omit h in
theorem image (e : k ≃+* l) (G : Subgroup (Gl n k)) :
    Across e G (G.map (glCongr e).toMonoidHom) := by
  intro
  simp [Subgroup.mem_map]

theorem closed (hc : ZClosed k (G : Set (Gl n k))) :
    ZClosed l (H : Set (Gl n l)) := by
  rw [← h.map]
  exact hc.glCongr e

private theorem component_le (x : Gl n k) (hx : x ∈ idComp k G) :
    glCongr e x ∈ idComp l H :=
  subset_idComp (Set.image_subset_iff.mpr (fun _ ha => (h _).mpr (idComp_le ha)))
    (zIrred_idComp.glCongr e) ⟨_, one_mem _, map_one _⟩ ⟨x,hx,rfl⟩

theorem component : Across e (idComp k G) (idComp l H) :=
  fun x => ⟨fun hx => by simpa using h.symm.component_le _ hx,h.component_le x⟩

theorem change (x : Gl n k) :
    Across e (changeGrp G x) (changeGrp H (glCongr e x)) :=
  fun _ => by rw [mem_changeGrp, mem_changeGrp, ← map_inv, ← map_mul, ← map_mul, h]

@[instance_reducible]
def rep (X : FRep k G) : FRep l H :=
  (X.map e.toRingHom).comp h.equiv.symm.toMonoidHom

theorem basis (X : FRep k G) {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι k X) :
    ∃ c : Basis ι l (h.rep X), ∀ y : H,
      (h.rep X).toMatrix c y = (X.toMatrix b (h.equiv.symm y)).map e := by
  let := e.toRingHom.toAlgebra
  exact ⟨Algebra.TensorProduct.basis l b, fun y =>
    DFunLike.congr_fun (X.toMatrix_baseChange b l) (h.equiv.symm y)⟩

theorem char (X : FRep k G) (y : H) :
    (h.rep X).char y = e (X.char (h.equiv.symm y)) := by
  obtain ⟨c,hc⟩ := h.basis X (finBasis k X)
  rw [FRep.char_eq_trace_toMatrix _ c,hc,FRep.char_eq_trace_toMatrix _ (finBasis k X)]
  simp [Matrix.trace]

theorem twice (X : FRep k G) : X.Iso (h.symm.rep (h.rep X)) := by
  let b := finBasis k X
  obtain ⟨c,hc⟩ := h.basis X b
  obtain ⟨d,hd⟩ := h.symm.basis _ c
  apply FRep.iso_of_toMatrix b d
  refine MonoidHom.ext fun x => ?_
  rw [hd,hc,show h.symm.equiv.symm x = h.equiv x from rfl, MulEquiv.symm_apply_apply]
  ext
  simp

theorem algebraic {X : FRep k G} (hx : X.Algebraic) :
    (h.rep X).Algebraic := by
  let b := finBasis k X
  obtain ⟨c,hc⟩ := h.basis X b
  rw [X.algebraic_iff_toMatrix b] at hx
  rw [FRep.algebraic_iff_toMatrix _ c, regular_matrix_iff]
  intro i j
  obtain ⟨f,hf,eq⟩ := (hx.matrix_elem i j).extend_subtype
  refine ((hf.glCongr e).comp regular_subtype_val).congr fun y => ?_
  rw [hc,Matrix.map_apply]
  exact congrArg e (eq (h.equiv.symm y))

theorem semisimple (hx : (taut G).Semisimple) : (taut H).Semisimple := by
  have s : (h.rep (taut G)).Semisimple :=
    (hx.map_equiv e).comp_of_surjective h.equiv.symm.surjective
  refine (FRep.Iso.semisimple ?_).mp s
  obtain ⟨c,hc⟩ := h.basis (taut G) (Pi.basisFun ..)
  refine FRep.iso_of_toMatrix c (Pi.basisFun ..) (MonoidHom.ext fun y => ?_)
  rw [hc, taut_toMatrix, taut_toMatrix]
  exact congrArg (fun x : H => x.val.val) (h.equiv.apply_symm_apply y)

end Across

theorem Model.iso {B : Subfield k} {X Y : FRep k G}
    (h : Model B X) (hi : X.Iso Y) : Model B Y := by
  obtain ⟨ι,_,_,b,hb⟩ := h
  obtain ⟨f⟩ := hi
  have he : Y.toMatrix (b.map f.toLinearEquiv) = X.toMatrix b := by
    ext g i j
    simp [FRep.toMatrix_apply, LinearMap.toMatrix_apply]
    have eq : f (X.ρ g (b j)) = Y.ρ g (f (b j)) :=
      DFunLike.congr_fun (f.toIntertwiningMap.isIntertwining' g) (b j)
    rw [← eq]
    exact congrArg (fun x => b.repr x i) (f.symm_apply_apply _)
  exact ⟨_,_,_,_,fun σ h x y e => by rw [he]; exact hb σ h x y e⟩

namespace Across

variable (h : Across e G H) {B : Subfield l} {σ : k ≃+* k}

private theorem fix_conj (hs : Fixes (B.comap e.toRingHom) σ) :
    Fixes B ((e.symm.trans σ).trans e) := by
  rintro y hy
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [RingEquiv.trans_apply,RingEquiv.trans_apply,RingEquiv.symm_apply_apply, hs x hy]

private theorem gl_conj (e : k ≃+* l) (σ : k ≃+* k) (x : Gl n k) :
    glCongr ((e.symm.trans σ).trans e) (glCongr e x) = glCongr e (glCongr σ x) := by
  ext
  simp

include h

theorem stable (p : Stable B H) : Stable (B.comap e.toRingHom) G := by
  intro σ hs x hx
  rw [← h,← gl_conj]
  exact p _ (fix_conj hs) _ ((h x).mpr hx)

private theorem model {Y : FRep l H}
    (p : Model B Y) : Model (B.comap e.toRingHom) (h.symm.rep Y) := by
  obtain ⟨ι,_,_,b,hb⟩ := p
  obtain ⟨c,hc⟩ := h.symm.basis Y b
  refine ⟨ι,inferInstance,inferInstance,c,?_⟩
  intro σ hs x y he
  rw [hc,hc, ←hb _ (fix_conj hs) (h.symm.equiv.symm x) (h.symm.equiv.symm y)]

  · ext; simp
  · exact (gl_conj _ _ x.val).trans (by rw [he]; rfl)

theorem splits [CharZero k] (p : Splits B H) : Splits (B.comap e.toRingHom) G where
  stable := h.stable p.stable
  model hx := (h.model (p.model (h.algebraic hx))).iso (h.twice _).symm
  steinberg {E} he x xg xs xc := by
    have f : B ≤ E.comap e.symm.toRingHom := by
      intro y hy
      change e.symm y ∈ E
      apply he
      change e (e.symm y) ∈ B
      rwa [e.apply_symm_apply]
    have gen : idComp l H ⊔ Subgroup.zpowers (glCongr e x.val) = H := by
      have m := congrArg (Subgroup.map (glCongr e).toMonoidHom) xg
      rw [Subgroup.map_sup, h.component.map, MonoidHom.map_zpowers,h.map] at m
      exact m
    have c : ∀ Y : FRep l H, Y.Algebraic → e.symm (Y.char (h.equiv x)) ∈ E := by
      intro Y hy
      have hy' := xc _ (h.symm.algebraic hy)
      rw [h.symm.char] at hy'
      exact hy'
    obtain ⟨a,ha,ha'⟩ := p.steinberg f (h.equiv x) gen
      (semisimple_matrix_map e.toRingHom xs) c
    refine ⟨_, (h.symm.component _).mpr ha, ?_⟩
    nth_rw 1 [← glCongr_symm (e := e) x.val]
    rw [← map_inv, ← map_mul, ← map_mul]
    exact ha'

variable [CharZero k] [CharZero l]

theorem transverse (p : Transverse H) : Transverse G := by
  intro ι _ y hy
  obtain ⟨B,hb,hp⟩ := p (fun i => glCongr e (y i))
    (fun i a b => map_mem_alg e.toRingHom (hy i a b))
  refine ⟨_,hb.comap e.toRingHom,fun z hz => ?_⟩
  obtain ⟨a,ha,ha'⟩ := hp (glCongr e z) (fun i => by
    rw [← map_inv,← map_mul,← map_mul, h]; exact hz i)
  refine ⟨_, (h.symm.component _).mpr ha, fun i => ?_⟩
  change Over B (glCongr e _)
  simp only [map_mul,map_inv,glCongr_symm']
  exact ha' i

theorem rational (p : Rational B H) : Rational (B.comap e.toRingHom) G where
  splits {J} hj le := (image e J).splits (p.splits
    (h.map ▸ Subgroup.map_mono hj) (h.component.map ▸ Subgroup.map_mono le))
  transverse := h.transverse p.transverse

end Across

theorem RationalAPI.transport [CharZero k] [CharZero l]
    (p : RationalAPI l) (e : k ≃+* l) : RationalAPI k := by
  intro m _ _ G hc hs
  have h := Across.image e G
  obtain ⟨z,B,hb,hp⟩ := p (h.closed hc) (h.semisimple hs)
  obtain ⟨z,rfl⟩ := (glCongr e).surjective z
  exact ⟨z, _, hb.comap _, (h.change z).rational hp⟩

end OAI.NumberTheory.Langlands.GM
