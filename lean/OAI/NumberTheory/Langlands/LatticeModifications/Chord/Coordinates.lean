module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Shape
public import OAI.NumberTheory.Langlands.DG.QuiverDiag

/-! # Chord diagram coordinates -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chord

open CategoryTheory DG

/-- Subinterval. -/
structure Seg where
  l : I
  r : I
  h : l < r

abbrev Seg.L (s : Seg) : Seg := ⟨_,_,left s.h⟩
abbrev Seg.R (s : Seg) : Seg := ⟨_,_,right s.h⟩

abbrev v (i) : shape.edge i i := point i
abbrev u (s : Seg) : shape.edge s.l s.r := a s.h
abbrev w (s : Seg) : shape.edge s.l s.r := r s.h

theorem edge_arrow (s) : shape.Arrow (u s) := arrow _
theorem deg_w (s) : Deg (-2) (w s) := deg_r _
theorem d_w (s) : (shape.edge ..).d (w s) = u s := d_r _

open DG.Shape

variable {D : DGCat} {X Y Z : I → D.Obj} {n : ℤ}

/-- Family of edge coordinates. -/
abbrev Coords (X Y : I → D.Obj) := ∀ s : Seg, D.hom (X s.l) (Y s.r)

def coords (t : ∀ i, D.hom (X i) (Y i)) (e f : Coords X Y) :
    {i j : I} → Cell i j → D.hom (X i) (Y j)
  | _, _, .pt i => t i
  | _, _, .arrow h => e ⟨_,_,h⟩
  | _, _, .rel h => f ⟨_,_,h⟩

theorem mk_co (t : ∀ i, D.hom (X i) (Y i)) (e f : Coords X Y)
    (ht : ∀ i, Deg n (t i)) (he : ∀ s, Deg (n-1) (e s)) (hf : ∀ s, Deg (n-2) (f s)) :
    ∃ x : shape.Co D X Y, Deg n x ∧

      (∀ i, val x (v i) = t i) ∧ (∀ s, val x (u s) = e s) ∧ (∀ s, val x (w s) = f s) := by
  let z {i j} : shape.edge i j →ₗ[ℚ] D.hom (X i) (Y j) := lift (coords t e f)
  have dz i j : OfDeg n (@z i j) := ofDeg _ (fun c => by
    unfold z
    rw [lift_cell]
    cases c
    · rw [Cell.degree,add_zero]; exact ht _
    · exact he _
    · exact hf _)
  refine ⟨mkCo z n dz, deg_co.mpr (by intro _ _; rw [val_mkCo]; apply dz), ?_, ?_, ?_⟩
  · intro i; rw [val_mkCo]; exact lift_cell (coords t e f) (.pt _)
  · intro s; rw [val_mkCo]; exact lift_cell (coords t e f) (.arrow s.h)
  · intro s; rw [val_mkCo]; exact lift_cell (coords t e f) (.rel s.h)

theorem edge_ext (x y : ∀ {i j}, shape.edge i j →ₗ[ℚ] D.hom (X i) (Y j))
    (hv : ∀ i, x (v i) = y (v i))
    (hu : ∀ s, x (u s) = y (u s))
    (hw : ∀ s, x (w s) = y (w s)) :
    ∀ {i j} z, @x i j z = y z :=
  fun {i j} => agree _ _ (fun c => by
    cases c with
    | pt => exact hv _
    | arrow h => exact hu ⟨_,_,h⟩
    | rel h => exact hw ⟨_,_,h⟩)


theorem co_ext {x y : shape.Co D X Y}
    (hv : ∀ i, val x (v i) = val y (v i))
    (hu : ∀ s, val x (u s) = val y (u s))
    (hw : ∀ s, val x (w s) = val y (w s)) : x = y :=
  ext_co (fun _ _ => edge_ext (val x) (val y) hv hu hw)

theorem cross_w (n : ℤ) (y : shape.Co D Y Z) (x : shape.Co D X Y) (s) :
    cross n y x _ _ (shape.delta (w s)) =
      D.comp (val y (v _)) (val x (w s)) + D.comp (val y (w s)) (val x (v _)) +
        sign n • D.comp (val y (u s.R)) (val x (u s.L)) := by
  have δ : shape.delta (w s) =
      shape.join (v _) (w s) + shape.join (w s) (v _) + shape.join (u s.R) (u s.L) :=
    δ_r _
  rw [δ,map_add,map_add,cross_join,cross_join,cross_join,
    Gr.signs_apply _ (deg_point _),Gr.signs_apply _ (deg_w s),
    Gr.signs_apply _ (edge_arrow s.R).deg]
  rw [mul_zero,mul_neg n 2,sign_neg,mul_two,sign_add,mul_neg_one,sign_neg]
  simp

variable (x : Diag shape D)

abbrev stepZ (s : Seg) : D.Z (x.ob s.l) (x.ob s.r) := x.armZ (edge_arrow s)

theorem val_v (i) : val x.tau (v i) = 0 := x.point i
theorem val_u (s) : val x.tau (u s) = (stepZ x s).1 := rfl

structure Atlas (X : I → D.Obj) where
  step (s : Seg) : D.Z (X s.l) (X s.r)
  rel : Coords X X
  degree (s) : Deg (-1) (rel s)
  key (s) : (D.hom _ _).d (rel s) = (D.zcomp (step s.R) (step s.L)).1 - (step s).1

def atlas : Atlas x.ob where
  step := stepZ x
  rel s := val x.tau (w s)
  degree s := x.deg_on (deg_w s)
  key s := by
    have h := x.on_d (w s)
    rw [d_w,cross_w,val_v,val_v,map_zero,LinearMap.zero_apply,map_zero,zero_add,zero_add,
      sign_one,neg_smul,one_smul,← sub_eq_add_neg] at h
    exact eq_sub_of_add_eq (sub_eq_zero.mp h)



namespace Atlas

variable (P : Atlas X)

theorem exists_co :
    ∃ t : shape.Co D X X, Deg 1 t ∧
      (∀ i, val t (v i) = 0) ∧ (∀ s, val t (u s) = (P.step s).1) ∧
      (∀ s, val t (w s) = P.rel s) :=
  mk_co _ _ _ (fun _ => Deg.zero ..) (fun s => (P.step s).2.1) P.degree

def tau : shape.Co D X X := P.exists_co.choose

theorem degree_tau : Deg 1 P.tau := P.exists_co.choose_spec.1

theorem v_eq : ∀ i, val P.tau (v i) = 0 := P.exists_co.choose_spec.2.1
theorem u_eq : ∀ s, val P.tau (u s) = (P.step s).1 := P.exists_co.choose_spec.2.2.1
theorem w_eq : ∀ s, val P.tau (w s) = P.rel s := P.exists_co.choose_spec.2.2.2

theorem eqn : (shape.Co D _ _).d P.tau + conv P.tau P.tau = 0 := by
  have d := P.degree_tau
  apply co_ext
  · intro i
    rw [map_add,map_zero,LinearMap.add_apply,val_d d]
    change _ + val (conv _ _) (shape.point i) = _
    rw [conv_point]
    rw [v_eq,d_point]
    simp
  · intro s
    rw [map_add,map_zero,LinearMap.add_apply,val_d d,val_conv _ d,
      cross_arrow _ _ _ (edge_arrow s),u_eq,(edge_arrow s).d,(P.step s).2.2]
    have h i : val P.tau (shape.point i) = 0 := P.v_eq i
    rw [h,h]
    simp

  · intro s
    rw [map_add,map_zero,LinearMap.add_apply,val_d d,val_conv _ d,cross_w,d_w,
      v_eq,v_eq,w_eq,u_eq,u_eq,u_eq,P.key,sign_one,map_zero,LinearMap.zero_apply,
      map_zero,zero_add,zero_add]
    simp [DGCat.zcomp]

@[instance_reducible] def diagram : Diag shape D where
  obj := X
  tau := P.tau
  deg := P.degree_tau
  eqn := P.eqn
  point := P.v_eq
  mark _ h := False.elim h

theorem step_diagram (s) : stepZ P.diagram s = P.step s := Subtype.ext (P.u_eq s)

end Atlas

abbrev step (s : Seg) : x.ob s.l ⟶ x.ob s.r := x.arm (edge_arrow s)

theorem middle (s : Seg) : step x s.L ≫ step x s.R = step x s :=
  (D.π_zcomp (stepZ x s.R) (stepZ x s.L)).symm.trans
    (D.π_eq_iff.mpr ⟨_,(atlas x).degree s,(atlas x).key s⟩)


/-- Shadow data in the homotopy category. -/
structure Ray (C : Type*) [Category* C] where
  obj : I → C
  seg (s : Seg) : obj s.l ⟶ obj s.r
  half (s : Seg) : seg s.L ≫ seg s.R = seg s

def read : Ray D.Obj := ⟨x.ob, step x, middle x⟩

namespace Ray

variable (p : Ray D.Obj)

def z (s : Seg) : D.Z (p.obj s.l) (p.obj s.r) := D.zrep (p.seg s)

theorem choice (s : Seg) :
    ∃ t, Deg (-1) t ∧ (D.hom _ _).d t = (D.zcomp (p.z s.R) (p.z s.L)).1 - (p.z s).1 :=
  D.π_eq_iff.mp (by rw [D.π_zcomp,z,z,z,D.π_zrep,D.π_zrep,D.π_zrep]; exact p.half _)

def data : Atlas p.obj where
  step := p.z
  rel s := (p.choice s).choose
  degree s := (p.choice s).choose_spec.1
  key s := (p.choice s).choose_spec.2

@[instance_reducible] def diagram : Diag shape D := p.data.diagram

theorem step_diagram (s : Seg) : step p.diagram s = p.seg s :=
  (congrArg D.π (p.data.step_diagram s)).trans (D.π_zrep _)

end Ray
end OAI.NumberTheory.Langlands.LatticeModifications.Chord
