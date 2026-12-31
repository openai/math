module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.System
public import OAI.AlgebraicGeometry.Langlands.Betti.Bt
public import OAI.AlgebraicGeometry.Langlands.Betti.Form.Decomposition
import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# The Betti realization in the Hasse–Weil theorem

Sectors of the Hodge decomposition are the manuscript's summands.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse

open AlgebraicGeometry.Langlands.Betti AlgebraicGeometry.Langlands.EtaleTheory _root_.CategoryTheory AG Space

class BettiDecomp : Prop where
  decomp (X : Var ℂ) : Form.Decomposition (An X.obj)
  finite (X : Var ℂ) (m : ℕ) : FiniteDimensional ℂ (Bt X.obj m)

variable {F E : Type} [Field F] [Field E]

namespace B

variable (X : Var F) (η θ : F →+* ℂ)

def fiber : Var ℂ where
  obj := Over.mk (pb.snd X.obj.hom (sp η))
  smooth := X.smooth.pb_snd _
  proper := X.proper.pb_snd _

abbrev H (m : ℕ) := Bt (fiber X η).obj m

def endo (f : End X.obj) : End (fiber X η).obj :=
  letI := η.toAlgebra
  Over.homMk (Var.fiberMap ℂ f) (by exact pb.lift_snd ..)


def Opp : Prop := (starRingEnd ℂ).comp η = θ

variable {η θ}

lemma Opp.symm (h : Opp η θ) : Opp θ η := by
  unfold Opp at *
  subst θ
  apply RingHom.ext; simp

def conjugate (h : Opp η θ) : (fiber X θ).obj.left ⟶ (fiber X η).obj.left :=
  pb.lift (pb.fst ..) (pb.snd .. ≫ sp (starRingEnd ℂ))
    (by erw [Category.assoc, ← sp_comp, h]; exact pb.condition ..)

lemma anti (h : Opp η θ) :
    AntiOver (fiber X θ).obj (fiber X η).obj (conjugate X h) :=
  pb.lift_snd ..

lemma conjugate_sq (h : Opp η θ) :
    (anti X h.symm).comp (anti X h) = 𝟙 _ := by
  apply Over.OverMorphism.ext
  apply pb.hom_ext
  · rfl
  · exact (Over.w _).trans (Over.w _).symm

variable (m : ℕ)

abbrev pull (η) (f : End X.obj) : Module.End ℂ (H X η m) :=
  Bt.pull (endo X η f) m

abbrev bar (h : Opp η θ) : H X η m →ₗ[ℂ] H X θ m :=
  Bt.antiPull _ (anti X h) m

lemma bar_sq (h : Opp η θ) (x) : bar X m h.symm (bar X m h x) = x := by
  unfold bar
  rw [← Bt.pull_comp_anti, conjugate_sq, Bt.pull_id]

lemma bar_pull (h : Opp η θ) (f : End X.obj) (x) :
    bar X m h (pull X m η f x) = pull X m θ f (bar X m h x) := by
  unfold bar pull
  rw [← Bt.antiPull_post, ← Bt.antiPull_pre]
  rfl

variable (η)

lemma pull_id (x : H X η m) : pull X m η (𝟙 _) x = x := Bt.pull_id x

lemma pull_comp (f g : End X.obj) :
    pull X m η (f ≫ g) = pull X m η f ∘ₗ pull X m η g :=
  LinearMap.ext fun x => Bt.pull_comp (endo X η f) (endo X η g) x

variable [BettiDecomp]

instance : FiniteDimensional ℂ (H X η m) := BettiDecomp.finite ..

def colors : Colors m (H X η m) :=
  (BettiDecomp.decomp _).colors m

lemma sector (a : ℤ) :
    (colors X η m).sector a = Form.hodge (An (fiber X η).obj) m a :=
  Form.Decomposition.sector ..

lemma pull_color (f : End X.obj) (a : ℤ) :
    (colors X η m).p a ∘ₗ pull X m η f =
    pull X m η f ∘ₗ (colors X η m).p a :=
  LinearMap.ext fun x => (colors X η m).proj_map (colors X η m) Function.injective_id (pull X m η f) (by
    intro b y; simp only [sector]; exact Form.pullH_hodge _) a x

lemma bar_color (h : Opp η θ) (a : ℤ) :
    (colors X θ m).p (m-a) ∘ₗ bar X m h =
    bar X m h ∘ₗ (colors X η m).p a :=
  LinearMap.ext fun x => (colors X η m).proj_map (colors X θ m) sub_right_injective (bar X m h) (by
    intro b y; rw [sector,sector]; exact Form.antiPullH_hodge _) a x

end B

open scoped TensorProduct

variable (P : Piece F E) (L : System F E) (σ : E →+* ℂ) (m : ℕ) (η : F →+* ℂ)

namespace Piece

abbrev ambient := B.H P.Y η m ⊗[ℂ] (P.U.map σ)

def action : P.G →* Module.End ℂ (P.ambient σ m η) where
  toFun g := TensorProduct.map (B.pull P.Y m η (P.right g)) ((P.U.map σ).ρ g)
  map_one' := by
    rw [P.right_one,map_one]
    rw [show B.pull P.Y m η (𝟙 _) = LinearMap.id from LinearMap.ext (B.pull_id _ _ _)]
    exact TensorProduct.map_id
  map_mul' g h := by
    rw [P.right_mul,B.pull_comp, map_mul]
    exact TensorProduct.map_comp ..

/-- Invariants. -/
def Betti : Submodule ℂ (P.ambient σ m η) where
  carrier := {x | ∀ g, P.action σ m η g x = x}
  zero_mem' g := map_zero _
  add_mem' hx hy g := by rw [map_add, hx g, hy g]
  smul_mem' c _ hx g := by rw [map_smul, hx g]

variable {η} {θ : F →+* ℂ}

lemma ambient_inv (f : B.H P.Y η m →ₗ[ℂ] B.H P.Y θ m)
    (h : ∀ g, f ∘ₗ B.pull P.Y m η g = B.pull P.Y m θ g ∘ₗ f)
    {x} (hx : x ∈ P.Betti σ m η) :
    f.rTensor _ x ∈ P.Betti σ m θ := by
  intro g
  have e : f.rTensor _ ∘ₗ P.action σ m η g = P.action σ m θ g ∘ₗ f.rTensor _ := by
    dsimp only [LinearMap.rTensor, action, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, h]
    rfl
  rw [← LinearMap.comp_apply, ← e,LinearMap.comp_apply, hx g]

def bar (h : B.Opp η θ) : P.Betti σ m η →ₗ[ℂ] P.Betti σ m θ :=
  ((B.bar P.Y m h).rTensor _).restrict (fun {_} => P.ambient_inv σ m _
    fun g => LinearMap.ext (B.bar_pull _ _ h g))

lemma bar_sq (h : B.Opp η θ) (x) : P.bar σ m h.symm (P.bar σ m h x) = x := by
  apply Subtype.ext
  change (B.bar P.Y m h.symm).rTensor _ ((B.bar P.Y m h).rTensor _ x.val) = _
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
    show B.bar P.Y m h.symm ∘ₗ B.bar P.Y m h = LinearMap.id from LinearMap.ext
      (B.bar_sq _ _ h)]
  simp

variable [BettiDecomp]

def colors (η) : Colors m (P.Betti σ m η) :=
  ((B.colors P.Y η m).tensorRight _).sub _ fun a _ =>
    P.ambient_inv σ m _ (fun g => B.pull_color _ _ _ g a)

lemma sector (a) {x : P.Betti σ m η} :
    x ∈ (P.colors σ m η).sector a ↔
    x.val ∈ LinearMap.range ((Form.hodge (An (B.fiber P.Y η).obj) m a).subtype.rTensor _) := by
  erw [colors, Colors.sub_sector, Colors.tensor_sector, B.sector]

lemma swap (h : B.Opp η θ) (a) (x) (hx : x ∈ (P.colors σ m η).sector a) :
    P.bar σ m h x ∈ (P.colors σ m θ).sector (m-a) := by
  rw [← Colors.fix_iff]
  conv => rhs; rw [← (P.colors σ m η).fix hx]
  apply Subtype.ext
  change ((B.colors P.Y θ m).p _).rTensor _ ((B.bar P.Y m h).rTensor _ x.val) =
    (B.bar P.Y m h).rTensor _ (((B.colors P.Y η m).p a).rTensor _ x.val)
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
    ← LinearMap.rTensor_comp, B.bar_color]

end Piece

namespace System

abbrev Betti := ∀ i, (L.obj i).Betti σ m η

def bar {η θ} (h : B.Opp η θ) : L.Betti σ m η →ₗ[ℂ] L.Betti σ m θ :=
  LinearMap.pi fun i => (L.obj i).bar σ m h ∘ₗ LinearMap.proj i

variable {η} {θ : F →+* ℂ}

lemma bar_sq (h : B.Opp η θ) (x) : L.bar σ m h.symm (L.bar σ m h x) = x :=
  funext fun i => (L.obj i).bar_sq σ m h (x i)

variable [BettiDecomp]

def colors (η) : Colors m (L.Betti σ m η) :=
  Colors.pi fun i => (L.obj i).colors σ m η

lemma swap (h : B.Opp η θ) (a) (x) (hx : x ∈ (L.colors σ m η).sector a) :
    L.bar σ m h x ∈ (L.colors σ m θ).sector (m-a) := by
  rw [colors,Colors.pi_sector] at hx ⊢
  exact fun i => (L.obj i).swap σ m h a _ (hx i)

end System
end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
