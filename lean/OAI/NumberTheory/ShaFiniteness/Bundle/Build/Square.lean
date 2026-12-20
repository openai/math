module
public import OAI.NumberTheory.ShaFiniteness.Bundle.Build.Chart

/-!
# Arrows on interval charts
-/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj Tower
namespace WC

variable {V : Type} {wt : V → ℝ}

namespace Kit
variable {K : Kit wt} {F G : K.Face}

namespace Chart


section
variable (A : K.Chart F) (B : K.Chart G)
variable (f : F.obj ⟶ₒ G.obj) (g : ∀ v, F.loc v ⟶ₜ G.loc v)

structure Square (i : A.big.obj ⟶ₒ B.big.obj) (j : ∀ v, A.big.loc v ⟶ₜ B.big.loc v) :
    Prop where
  arrow : K.Arrow A.label B.label i j
  cold (x : A.num.sub) : ∃ y : B.num.sub, i x.1 = y.1 ∧ f (A.p x) = B.p y
  hot v (x : (A.big.red v A.num).sub) : ∃ y : (B.big.red v B.num).sub,
    j v x.1 = y.1 ∧ g v (A.q v x) = B.q v y

/-- Chart arrows are induced by arrows of the big generators. -/
def Arrow : Prop := ∃ i j, A.Square B f g i j
end

variable {A : K.Chart F} {B : K.Chart G}
variable {f : F.obj ⟶ₒ G.obj} {g : ∀ v, F.loc v ⟶ₜ G.loc v}
variable {i : A.big.obj ⟶ₒ B.big.obj} {j : ∀ v, A.big.loc v ⟶ₜ B.big.loc v}

namespace Square
variable (h : A.Square B f g i j)
include h

theorem pre_map {X Y} (le : f.map X ≤ Y) : i.map (A.pre X) ≤ B.pre Y := by
  refine Obj.Hom.map_le.mpr fun x hx => ?_
  obtain ⟨x,hx',rfl⟩ := Obj.Hom.mem_map.mp hx
  obtain ⟨y,e,r⟩ := h.cold x
  change i x.1 ∈ _
  rw [e,B.mem_pre,← r]
  exact Obj.Hom.map_le.mp le hx'

theorem pre_stop (X Y) :
    A.pre (X ⊓ f.comap Y) = A.pre X ⊓ i.comap (B.pre Y) := by
  apply le_antisymm
  · exact le_inf (A.pre_mono inf_le_left)
      (i.gc _ _ |>.mp (h.pre_map ((f.gc _ _).mpr inf_le_right)))
  intro x hx
  obtain ⟨x,hx',rfl⟩ := Obj.Hom.mem_map.mp hx.1
  obtain ⟨y,e,r⟩ := h.cold x
  apply (A.mem_pre ..).mpr
  refine ⟨hx', ?_⟩
  change f (A.p x) ∈ Y
  rw [r,← B.mem_pre,← e]
  exact hx.2

theorem pre_pass (X Y) :
    B.pre (f.map X ⊔ Y) = i.map (A.pre X) ⊔ B.pre Y := by
  refine le_antisymm ?_ (sup_le (h.pre_map le_sup_left) (B.pre_mono le_sup_right))
  intro y hy
  obtain ⟨y,hy',rfl⟩ := Obj.Hom.mem_map.mp hy
  obtain ⟨_,hx0,z,hz,eq⟩ := Cut.mem_sup.mp (Obj.Hom.mem_comap.mp hy')
  obtain ⟨x,hx,rfl⟩ := Obj.Hom.mem_map.mp hx0
  obtain ⟨x,rfl⟩ := A.surj x
  obtain ⟨w,e,r⟩ := h.cold x
  refine Cut.mem_sup.mpr ⟨w.1,Obj.Hom.mem_map.mpr ⟨x.1,(A.mem_pre ..).mpr hx,e⟩,
    (y-w).1, (B.mem_pre ..).mpr ?_, add_sub_cancel _ _⟩
  rw [map_sub,← eq,r,add_sub_cancel_left]
  exact hz

end Square

variable [K.Law]

namespace Arrow

theorem sends (h : A.Arrow B f g) (v) : (g v).Sends (F.base v) (G.base v) := by
  obtain ⟨i,j,h⟩ := h
  intro x hx
  obtain ⟨x,hx',rfl⟩ := (A.onto v).lift _ hx
  obtain ⟨y,e,r⟩ := h.hot v x
  rw [r]
  apply (B.onto v).sends
  change y.1 ∈ B.big.base v
  rw [← e]
  exact h.arrow.sends v hx'

theorem carries (h : A.Arrow B f g) (v) {X Y} (le : f.map X ≤ Y) :
    (g v).Carries (F.red v X) (G.red v Y) := by
  obtain ⟨i,j,h⟩ := h
  intro x hx
  obtain ⟨x,rfl⟩ := (A.onto v).surjective x
  obtain ⟨y,e,r⟩ := h.hot v x
  rw [r,B.match_red,← e]
  rw [A.match_red] at hx
  exact h.arrow.carries v (h.pre_map le) hx

theorem id (A : K.Chart F) : A.Arrow A F.obj.id (fun v => (F.loc v).id) :=
  ⟨_,_,Law.id A.label, fun x => ⟨x,rfl,rfl⟩, fun _ x => ⟨x,rfl,rfl⟩⟩

theorem zero (A : K.Chart F) (B : K.Chart G) : A.Arrow B 0 0 :=
  ⟨_,_,Law.zero _ _,fun _ => ⟨0,rfl,(map_zero B.p).symm⟩,
    fun v _ => ⟨0,rfl,(map_zero (B.q v)).symm⟩⟩

theorem comp {H : K.Face} {C : K.Chart H} {f' g'} (k : B.Arrow C f' g') (h : A.Arrow B f g) :
    A.Arrow C (f'.comp f) (fun v => (g' v).comp (g v)) := by
  obtain ⟨_,_,h⟩ := h
  obtain ⟨_,_,k⟩ := k
  refine ⟨_,_,k.arrow.comp h.arrow,fun x => ?_, fun v x => ?_⟩
  · obtain ⟨y,e,r⟩ := h.cold x
    simpa [e,r] using k.cold y
  · obtain ⟨y,e,r⟩ := h.hot v x
    simpa [e,r] using k.hot v y

theorem add {f' g'} (h : A.Arrow B f g) (k : A.Arrow B f' g') :
    A.Arrow B (f + f') (g + g') := by
  obtain ⟨_,_,h⟩ := h
  obtain ⟨_,_,k⟩ := k
  refine ⟨_,_,h.arrow.add k.arrow,fun x => ?_, fun v x => ?_⟩
  · obtain ⟨y,e,r⟩ := h.cold x
    obtain ⟨z,e',r'⟩ := k.cold x
    exact ⟨y+z,congrArg₂ _ e e',by simp [r,r']⟩
  · obtain ⟨y,e,r⟩ := h.hot v x
    obtain ⟨z,e',r'⟩ := k.hot v x
    exact ⟨y+z,congrArg₂ _ e e',by simp [r,r']⟩

theorem neg (h : A.Arrow B f g) : A.Arrow B (-f) (-g) := by
  obtain ⟨_,_,h⟩ := h
  refine ⟨_,_,h.arrow.neg,fun x => ?_, fun v x => ?_⟩
  · obtain ⟨y,e,r⟩ := h.cold x
    exact ⟨-y,congrArg _ e,by simp [r]⟩
  · obtain ⟨y,e,r⟩ := h.hot v x
    exact ⟨-y,congrArg _ e,by simp [r]⟩

end Arrow
end Chart
end Kit
end WC
end OAI.NumberTheory.ShaFiniteness
