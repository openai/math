module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Large.BigTorsor
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SpaceGlue
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Continuous

/-!
# Universality for big torsors (formulation)

Extension of structure group and conjugator arrows in the explicit frame model.
The universal group itself remains small, just as in the main part.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Large

open Sites CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D : Display k} {X Y Z : D.Test}
variable {K : Type} [Group K] [TopologicalSpace K]
variable {G : Type 1} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable (T : TransLaw D K) (φ ψ : K →ₜ* G)

namespace Extension

/-- Transition functions with structure group extended by φ. -/
def tr (f : X ⟶ Y) : C(X.base.space, G) :=
  φ.toContinuousMap.comp (T.trans f)

omit [IsTopologicalGroup G] in
@[simp] theorem tr_id (X : D.Test) : tr T φ (𝟙 X) = 1 :=
  ContinuousMap.ext fun x => by
    change φ (T.trans _ x) = 1
    simp

theorem tr_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    tr T φ (f ≫ g) = tr T φ f * (tr T φ g).comp (locMap f) :=
  ContinuousMap.ext fun x => by
    change φ (T.trans _ x) = φ _ * φ _
    simp

def psh : D.Psh where
  obj X := C(X.unop.base.space, G)
  map f := ↾fun p => tr T φ f.unop * p.comp (locMap f.unop)
  map_id _ := by
    ext
    simp
  map_comp f g := by
    ext
    simp [tr_comp, mul_assoc]

-- Untwist by the frame of the target test, then glue continuous functions.
theorem isSheaf [IsSite D] : Presheaf.IsSheaf D.J (psh T φ) := by
  rw [isSheaf_iff_basic]
  intro X c s hs
  change ∀ i, C((c.Y i).base.space, G) at s
  let r i := (tr T φ (c.f i))⁻¹ * s i
  have twist i {Y} (p : Y ⟶ c.Y i) :
      tr T φ (p ≫ c.f i) * (r i).comp (locMap p) =
      tr T φ p * (s i).comp (locMap p) := by
    ext
    simp [tr_comp, r, mul_assoc]
  obtain ⟨t, ht, hu⟩ := c.glue_space r (by
    intro i j Y p q e
    have : (r i).comp (locMap p) = (r j).comp (locMap q) := by
      apply mul_left_cancel (a := tr T φ (p ≫ c.f i))
      rw [twist, e, twist]
      exact hs _ _ _ _ _ e
    exact DFunLike.congr_fun this)
  change ∀ i x, t (locMap (c.f i) x) = (tr T φ (c.f i) x)⁻¹ * s i x at ht
  refine ⟨t, fun i => ContinuousMap.ext fun x => (eq_inv_mul_iff_mul_eq.mp (ht i x)), ?_⟩
  intro u h
  refine hu u fun i x => eq_inv_mul_iff_mul_eq.mpr ?_
  exact congrArg (fun a : C((c.Y i).base.space, G) => a x) (h i)

end Extension

variable [IsSite D]

open Extension

/-- Extension of structure group by φ: same formula as the framed K-torsor
with G-valued functions instead of K-valued functions; the map over φ is
pointwise application of φ. -/
def extension : BigTorsor D G where
  presheaf := psh T φ
  isSheaf := isSheaf T φ
  act {X} := (fun p q : C(X.base.space, G) => p * q)
  act_one _ := ContinuousMap.ext fun _ => mul_one _
  act_mul _ _ _ := ContinuousMap.ext fun _ => (mul_assoc ..).symm
  natural _ _ _ := ContinuousMap.ext fun _ => (mul_assoc ..).symm
  regular {X} p := by
    change C(X.base.space, G) at p
    change Function.Bijective (p * ·)
    exact ⟨fun _ _ => mul_left_cancel, fun q => ⟨p⁻¹ * q, mul_inv_cancel_left ..⟩⟩
  inhabit _ := Locally.all fun Y _ => ⟨(1 : C(Y.base.space, G))⟩

/-- Arrow produced by a conjugator. -/
def arrow (c : {c : G // ∀ g, c * φ g = ψ g * c}) :
    (extension T φ).Hom (extension T ψ) where
  app {X} := fun p : C(X.base.space, G) => ContinuousMap.const _ c.val * p
  eqvt _ _ := ContinuousMap.ext fun _ => (mul_assoc ..).symm
  natural {X Y} f p := ContinuousMap.ext fun x => by
    change C(Y.base.space, G) at p
    change c.val * (φ _ * p _) = ψ (T.trans f x) * (c.val * p _)
    rw [← mul_assoc, c.property, mul_assoc]
    rfl

/-- Extension along continuous homomorphisms to G gives an equivalence from
the conjugation action groupoid Hom(K,G)//G to [G]-torsors. Stated as
essential surjectivity and full faithfulness on the explicit model. -/
structure Classifies (T : TransLaw D K) (G : Type 1) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : Prop where
  essSurj (P : BigTorsor D G) :
    ∃ (ρ : K →ₜ* G) (iso : (extension T ρ).Hom P),
      ∀ X : D.Test, Function.Bijective (iso.app (X := X))
  ff (φ ψ : K →ₜ* G) : Function.Bijective (arrow T φ ψ)

-- Explicit action law on arrows.
theorem arrow_one (p : (extension T φ).obj X) :
    (arrow T φ φ ⟨1, fun _ => by simp⟩).app p = p :=
  ContinuousMap.ext fun _ => one_mul _

theorem arrow_mul (χ : K →ₜ* G)
    (c : {c : G // ∀ g, c * φ g = ψ g * c}) (d : {d : G // ∀ g, d * ψ g = χ g * d})
    (p : (extension T φ).obj X) :
    (arrow T φ χ ⟨d.val * c.val, fun g => by
      rw [mul_assoc, c.property, ← mul_assoc, d.property, mul_assoc]⟩).app p =
      (arrow T ψ χ d).app ((arrow T φ ψ c).app p) :=
  ContinuousMap.ext fun _ => mul_assoc ..

end OAI.NumberTheory.Langlands.FundamentalCurve.Large
