/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Lens.Radial
public import OAI.NumberTheory.RankCircuits.HX.Finite

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096

namespace Product

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X Y Z W : C.Obj}

theorem mono {U U' : X.Sub} {V V' : Y.Sub} (u : U ≤ U') (v : V ≤ V') :
    U.prod V ≤ U'.prod V' := by
  intro s x hx; simp at *
  exact ⟨u hx.1,v hx.2⟩

theorem ker_prod (f : X ⟶ₕ Y) (g : Z ⟶ₕ W) : (f.prod g).ker = f.ker.prod g.ker := by
  ext; simp [hx_mem,Obj.El.ext_iff]

theorem range_prod (f : X ⟶ₕ Y) (g : Z ⟶ₕ W) :
    (f.prod g).range = f.range.prod g.range := by
  ext; simp [hx_mem,Obj.El.ext_iff,Obj.El.exists_pair]

theorem image_prod (f : X ⟶ₕ Y) (g : Z ⟶ₕ W) (U : X.Sub) (V : Z.Sub) :
    (f.prod g).image (U.prod V) = (f.image U).prod (g.image V) := by
  ext; simp [hx_mem,Obj.El.ext_iff,Obj.El.exists_pair]
  constructor
  · rintro ⟨x,y,⟨u,v⟩,a,b⟩
    exact ⟨⟨x,u,a⟩,⟨y,v,b⟩⟩
  · rintro ⟨⟨x,u,a⟩,⟨y,v,b⟩⟩
    exact ⟨x,y,⟨u,v⟩,a,b⟩

theorem id_sub_prod (f : X ⟶ₕ X) (g : Y ⟶ₕ Y) :
    Hom.id _ - f.prod g = (Hom.id _ - f).prod (Hom.id _ - g) := by
  ext <;> simp

theorem comp_prod {A B : C.Obj}
    (f : X ⟶ₕ A) (g : Y ⟶ₕ B) (f' : Z ⟶ₕ X) (g' : W ⟶ₕ Y) :
    (f.prod g).comp (f'.prod g') = (f.comp f').prod (g.comp g') := by
  ext <;> simp

theorem slice_prod (P : RadialView X) (Q : RadialView Y) (x y : ℝˢ) :
    (P.prod Q).slice x y = (P.slice x y).prod (Q.slice x y) := by
  ext <;> simp [RadialView.slice,RadialView.prod]

end Product
end OAI.NumberTheory.RankCircuits.Square
