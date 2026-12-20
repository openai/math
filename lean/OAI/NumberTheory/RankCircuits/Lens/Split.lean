/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Lens.Radial
public import OAI.NumberTheory.RankCircuits.Lens.Eye

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096

variable {g h G : Scale} {kx : Sig G} {C : HX G kx}

namespace RadialView

variable {X Y : C.Obj}

/-- Stability under all radial projections through precision g. -/
def Split (P : RadialView X) (g : Scale) (U : X.Sub) : Prop :=
  ∀ x, (P x).image U ⊆ₐ[g] U

namespace Split
variable {P : RadialView X} {Q : RadialView Y}
variable {U V : X.Sub} {a b : ℝˢ} {z : X.El (g.eye G)}

theorem dot (s : P.Split g U) (x : ℝˢ) (hz : z ∈ₕ U) : P x z ∈ₕ U :=
  s x ((P x).mem_image_of_mem hz)

theorem mk (s : ∀ x (z : X.El (g.eye G)), z ∈ₕ U → P x z ∈ₕ U) : P.Split g U := by
  intro x z hz; obtain ⟨u, hu, rfl⟩ := Hom.mem_image.mp hz
  exact s x u hu

theorem weaken (s : P.Split g U) (e : h ≤ g) : P.Split h U :=
  fun x => (s x).weaken_eye e

theorem congr (s : P.Split g U) (e : U ≡ₐ[g] V) : P.Split g V := by
  exact mk fun x _ hz => e.1 (s.dot x (e.2 hz))

theorem bot : P.Split g ⊥ := by
  intro x
  rw [Hom.image_bot]

theorem top : P.Split g ⊤ := by
  intro x
  exact .of_le le_top

theorem inf (s : P.Split g U) (t : P.Split g V) : P.Split g (U ⊓ V) := by
  refine mk ?_; intro x z
  rw [Obj.Sub.mem_inf, Obj.Sub.mem_inf]
  exact fun h => ⟨s.dot x h.1,t.dot x h.2⟩

theorem sup (s : P.Split g U) (t : P.Split g V) : P.Split g (U ⊔ V) := by
  refine mk ?_; intro x z
  rw [Obj.Sub.mem_sup, Obj.Sub.mem_sup]
  rintro ⟨u,hu,v,hv,rfl⟩
  exact ⟨_,s.dot x hu,_,t.dot x hv,(Hom.apply_add ..).symm⟩

theorem image (s : P.Split g U) {f : X ⟶ₕ Y}
    (comm : ∀ x, (Q x).comp f = f.comp (P x)) :
    Q.Split g (f.image U) := by
  refine mk ?_; intro x z
  rw [Hom.mem_image,Hom.mem_image]
  rintro ⟨u,hu,rfl⟩
  exact ⟨_,s.dot x hu,by simpa using Hom.congr (comm x).symm u⟩

theorem preimage (s : P.Split g U) {f : Y ⟶ₕ X}
    (comm : ∀ x, (P x).comp f = f.comp (Q x)) :
    Q.Split g (f.preimage U) := by
  refine mk ?_; intro x z
  rw [Hom.mem_preimage,Hom.mem_preimage,← Hom.comp_apply,← comm,Hom.comp_apply]
  exact s.dot x

theorem prod (s : P.Split g U) {T : Y.Sub} (t : Q.Split g T) :
    (P.prod Q).Split g (U.prod T) := by
  refine mk ?_; intro x z
  simp [RadialView.prod]
  exact fun hu hv => ⟨s.dot x hu,t.dot x hv⟩

theorem cut (s : P.Split g U) (on : P.On a b) (x : ℝˢ) : P.Split g ((P x).image U) :=
  s.image fun _ => on.comm _ _

theorem slice_le (s : P.Split g U) (l r : ℝˢ) : (P.slice l r).image U ⊆ₐ[g] U := by
  intro z hz; obtain ⟨u,hu,rfl⟩ := Hom.mem_image.mp hz
  rw [RadialView.slice,Hom.sub_apply]
  exact U.sub_mem (s.dot r hu) (s.dot l hu)

theorem slice (s : P.Split g U) (on : P.On a b) (l r : ℝˢ) :
    P.Split g ((P.slice l r).image U) :=
  s.image fun _ => on.comm_slice _ _ _

theorem dim_slice_add (s : P.Split g U) (on : P.On a b)
    {l m r : ℝˢ} (lm : l ≤ m) (mr : m ≤ r) :
    ((P.slice l m).image U).dim.val + ((P.slice m r).image U).dim.val
      =ₐ[g.v] ((P.slice l r).image U).dim.val := by
  rw [← on.split_left lm mr,← on.split_right lm mr,Hom.image_comp,Hom.image_comp]
  have e := ((s.slice on l r) m).tiny
  rw [(on.proj m).leak] at e
  rtrop only [e]

end Split
end RadialView
end OAI.NumberTheory.RankCircuits.Square
