module

public import OAI.NumberTheory.Langlands.Hyper.H.Transport
public import OAI.NumberTheory.Langlands.Hyper.CupMap
import OAI.NumberTheory.Langlands.Hyper.Acyclic
import OAI.NumberTheory.Langlands.Hyper.Grade.Projection
import OAI.NumberTheory.Langlands.Hyper.Coherence

/-!
# External cup product and representatives by global cycles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper


open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C} {L : Sys k C}

variable {U V W : Coeff k C} {m n : ℤ}

open scoped TensorProduct

namespace H

variable (R : Res J L) (S : ScalarRes k J)

lemma tensor_refine {R' : Res J L} {S' : ScalarRes k J}
    (a : R'.Map R) (b : S'.Map S)
    (f : Cycle R.toCoeff V m) (g : Cycle S.toCoeff W n) :
    roof (R'.tensor S') ((f.pre a.hom).tensor (g.pre b.hom)) =
      roof (R.tensor S) (f.tensor g) := by
  rw [← roof_refine (a.tensor b) (f.tensor g)]
  congr 1
  apply Cycle.tensor_ext
  intro X x y
  rw [Cycle.tensor_tmul,Cycle.pre_app,Cycle.pre_app,Cycle.pre_app,LinearMap.comp_apply,
    LinearMap.comp_apply,LinearMap.comp_apply]
  change _ = (f.tensor g).app X ((a.hom.tensor b.hom).app X (x ⊗ₜ y))
  rw [Cycle.tensor_zero_tmul,Cycle.tensor_tmul,b.hom.bend]

def tensorStage : AbsH J W →ₗ[k]
    Cycle R.toCoeff V m →ₗ[k] H J L (V.tensor W) :=
  lift (fun S _ => (Cycle.tensorLinear.compr₂ (roof (R.tensor S))).flip)
    (fun S _ b _ g => LinearMap.ext fun f =>
      tensor_refine R S (.id _) b f g)

lemma tensorStage_roof (f : Cycle R.toCoeff V m) (g : Cycle S.toCoeff W n) :
    tensorStage R (roof S g) f = roof (R.tensor S) (f.tensor g) := by
  rw [tensorStage,lift_roof]; rfl

/-- Cup product before pairing coefficients. -/
def tensor : H J L V →ₗ[k] AbsH J W →ₗ[k] H J L (V.tensor W) :=
  lift (fun R _ => (tensorStage R).flip) (by
    intro R R' a m f
    apply LinearMap.ext
    intro y
    induction y using H.induction with
    | roof S n g =>
      rw [LinearMap.flip_apply,LinearMap.flip_apply,tensorStage_roof,tensorStage_roof]
      exact tensor_refine R S a (.id _) f g
    | add _ _ hy hz => rw [map_add,map_add,hy,hz])

lemma tensor_roof (f : Cycle R.toCoeff V m) (g : Cycle S.toCoeff W n) :
    tensor (roof R f) (roof S g) = roof (R.tensor S) (f.tensor g) := by
  rw [tensor,lift_roof,LinearMap.flip_apply,tensorStage_roof]

def cup (p : Cycle (V.tensor W) U 0) :
    H J L V →ₗ[k] AbsH J W →ₗ[k] H J L U :=
  tensor.compr₂ (post p)

lemma cup_mu (S : CDGA k C) (x : H J L S.coeff) (y) :
    cup S.mu x y = S.cup x y := by
  induction x using H.induction with
  | add _ _ hx hy => simp [hx,hy]
  | roof R m f =>
    induction y using H.induction with
    | add _ _ hx hy => rw [map_add,map_add,hx,hy]
    | roof T n g =>
      change post S.mu (tensor (roof R f) (roof T g)) = _
      rw [tensor_roof,post_roof,S.cup_roof]
      exact roof_congr (zero_add _) (fun _ _ => rfl)

end H

/-- Represented by the given global cycle. -/
def Voice (x : AbsH J V) (m : ℤ) (v : ∀ X, V.obj X) : Prop :=
  ∃ f : Cycle ((scalars k C).single 0) V m, H.cls J f = x ∧ ∀ X, f.app X (.up 1) = v X

namespace Voice
variable {x x' : AbsH J V} {v v' : ∀ X, V.obj X}

lemma eq (h : Voice x m v) (h' : Voice x' m v') (e : ∀ X, v X = v' X) : x = x' :=
  let ⟨_,hf,ef⟩ := h
  let ⟨_,hg,eg⟩ := h'
  by rw [← hf, ← hg, Cycle.scalars_ext
    (fun X => (ef X).trans ((e X).trans (eg X).symm))]

lemma homog (h : Voice x m v) (X) : (V.dg X).Homog m (v X) := by
  obtain ⟨f,_,hf⟩ := h
  rw [← zero_add m,← hf]
  exact (f.degree X).homog (Sys.homog_single _ _ _)

lemma post (p : Cycle V W 0) (h : Voice x m v) :
    Voice (H.post p x) m (fun X => p.app X (v X)) := by
  obtain ⟨f,rfl,hf⟩ := h
  rw [H.post_cls]
  exact ⟨(p.comp f).cast (zero_add _), H.roof_congr (zero_add _).symm (fun _ _ => rfl),
    fun X => congrArg _ (hf X)⟩

lemma tensor {y w} (h : Voice x m v) (h' : Voice (V := W) y n w) :
    Voice (H.tensor x y) (m+n) (fun X => v X ⊗ₜ w X) := by
  obtain ⟨f,rfl,hf⟩ := h
  obtain ⟨g,rfl,hg⟩ := h'
  let R := Res.unit k J
  rw [H.cls,H.cls,H.tensor_roof,← H.roof_refine R.insert]
  refine ⟨_,rfl,fun X => ?_⟩
  have e : (R.dg X).bend m = .id := Grade.pure_zero_scale _
  erw [Cycle.pre_app,LinearMap.comp_apply,Res.insert_app,Cycle.tensor_tmul,e]
  exact congrArg₂ _ (hf X) (hg X)

lemma cup (p : Cycle (V.tensor W) U 0) {y w} (h : Voice x m v) (h' : Voice y n w) :
    Voice (H.cup p x y) (m+n) (fun X => p.app X (v X ⊗ₜ w X)) :=
  (h.tensor h').post p

lemma transport
    {D : Type 1} [SmallCategory D] {K : GrothendieckTopology D}
    {F : D ⥤ C} {W : Coeff k D}
    (p : Lifts F K J) (f : Cycle (V.pull F) W 0) (h : Voice x m v) :
    Voice (H.transport p f x) m (fun X => f.app X (v (F.obj X))) := by
  refine post _ (x := H.pull p x) (v := fun X => v (F.obj X)) ?_
  obtain ⟨c,rfl,hc⟩ := h
  exact ⟨c.pull F,(H.pull_cls p c).symm,fun X => hc _⟩

lemma null [CharZero k] (h : Voice x m v) (z : ∀ X, V.obj X)
    (nat : ∀ {X Y} (u : X ⟶ Y), V.res u (z Y) = z X)
    (d : ∀ X, (V.dg X).d (z X) = v X) : x = 0 := by
  have hv := h.homog
  obtain ⟨f,rfl,hf⟩ := h
  rw [H.cls]
  refine Cycle.Null.roof_zero ⟨fun X => ULift.moduleEquiv.toLinearMap.smulRight
    ((V.dg X).proj (m-1) (z X)), ⟨?_, ?_⟩, ?_⟩
  · intro X Y u a
    change V.res u (a.down • _) = _
    rw [map_smul, ← (V.degree_res u).proj_zero,nat]; rfl
  · intro X t a
    change (V.dg X).scale t (a.down • _) =
      (t:k)^(m-1) • (((t:k) ^ (0:ℤ) • a.down) • _)
    rw [zpow_zero,one_smul,map_smul,(V.dg X).homog_proj,smul_comm]
  · intro X a
    change f.app X a = (V.dg X).d (a.down • _) + (0:k) • _
    rw [f.app_scalars X a,hf,map_smul, ← (V.dg X).degree_d.proj,d,sub_add_cancel,
      (hv X).proj_self,zero_smul,add_zero]

end Voice
end OAI.NumberTheory.Langlands.Hyper
