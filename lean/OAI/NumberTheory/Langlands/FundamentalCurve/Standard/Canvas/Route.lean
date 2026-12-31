module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.LeafPull

/-!
# Geometric formula across field covers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

namespace Canvas

open CategoryTheory Sites Forms Via Songbook Shape

variable {k : Type} [Field k] {ι : Type} [Fintype ι] [DecidableEq ι]
  {C : Canvas k} {i j : Timed}
  {A A' : OpenSubgroup C.K} [Fintype (Leaves A')] [DecidableEq (Leaves A')]
  {a' : C.Here A' j} (f : i ⟶ j) (e : A ≤ A') (V : Verse a' ι) (L : C.Card)
  (X : (C.span.obj i).Test)

def router : LeafMat X.base.unop (Leaves A × ι) (Leaves A' × ι) :=
  ⟨fun p => copies ι (restrictLeaf e) * (V.flat (((L.label.gauge f).val X p)⁻¹)).val,
   continuous_const.matrix_mul (Units.continuous_val.comp (V.flat.continuous.comp
     ((L.label.gauge f).val X).continuous.inv))⟩

/-- Cover reindex and inverse bundle comparison. -/
theorem router_eq (p) :
    let g := (L.label.gauge f).val X p
    router f e V L X p =
      route (fun s => a'.sheets g (restrictLeaf e s))
        (fun s => (V.mat g (restrictLeaf e s))⁻¹.val) := by
  intro g
  change route (restrictLeaf e) (fun _ => (1 : Matrix ι ι ℂ)) * route (fun t => (a'.sheets g⁻¹)⁻¹ t)
    (fun t => (V.mat g⁻¹ ((a'.sheets g⁻¹)⁻¹ t)).val) = _
  rw [route_mul,map_inv,inv_inv]
  congr 1
  funext s
  rw [one_mul]
  congr 1
  apply eq_inv_of_mul_eq_one_left
  rw [← V.mat_mul]
  simp

variable [Points k] [Fintype (Leaves A)] [DecidableEq (Leaves A)]

theorem look_fieldPlay (a : C.Here A i) (U : C.Scorebook) x :
    look X (fieldPlay f e a V U L x) =
      warp (mapping U f X) (router f e V L X) (look ((C.span.map f).obj X) x) := by
  let M := mapping U f X
  let d := (node U i).dec X
  let m : LeafMat X.base.unop (Leaves A' × ι) (Leaves A' × ι) :=
    labMat L.label V.flat (C.span.shift f X)
  refine warp.comp M d.hom_id M (a := m) (b := ContinuousMap.const _ (copies ι (restrictLeaf e)))
    (c := router f e V L X) rfl (fun p => ?_) (look ((C.span.map f).obj X) x)
  rw [op_id,spaceMap_id,ContinuousMap.id_apply]
  unfold m
  rw [lab_apply, L.label.lab_shift]
  rfl

end Canvas
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
