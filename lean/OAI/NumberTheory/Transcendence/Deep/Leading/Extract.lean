module

public import OAI.NumberTheory.Transcendence.Deep.Leading.Criterion
public import Mathlib.Basic.Complex.Basic

/-!
# Extracting global forms in bottom degree

Interface for the fact that bottom Hodge-filtered cohomology of a
nonnegatively graded cell of smooth quasi-projective schemes
(over a subfield of ℂ) identifies with cycles of common logarithmic forms.

`Cell.extractD`, `SFT.extractD`: linear maps from F^i H^i.

`Geo.Extraction` is an assembly node.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Function OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Geo

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  DiffSpace.derivedF DiffSpace.sectionsF DiffSpace.incF DiffSpace.leF
  DiffSpace.intoF DiffSpace.incΓF DiffSpace.leΓF
  LogFam.space LogFam.Map.space LogFam.spaceScalar
attribute [local implicit_reducible] SFT.baseChangeFunctor SnPair.baseChangeFunctor SnPair.openF SnPair.barF
attribute [local instance] Cx.ScalarF.comp'

attribute [local irreducible]
  Deligne.extend commonToF commonLift
  SFT.dlog SFT.formsD Cell.fromForms dRforms

variable {K L : Type} [Field K] [Field L]

namespace OAI.NumberTheory.Transcendence.Cell

/-- Smooth quasi-projective terms, nonnegative degrees. -/
structure EffectiveSQP (A : Cell (SchFT K)) : Prop where
  smooth (a : A.ι) : Smooth (A.X a).π
  qp (a : A.ι) : IsQuasiProjective (A.X a).π
  nn (a : A.ι) : 0 ≤ A.deg a

lemma effectiveSQP_single (X : SchFT K) [Smooth X.π] [IsQuasiProjective X.π] :
    (single X).EffectiveSQP :=
  ⟨fun _ => ‹Smooth X.π›, fun _ => ‹IsQuasiProjective X.π›, fun _ => le_rfl⟩

def LogRep (A : Cell (SchFT K)) {i} (x : A.HD i) (y : (A.coh (NΓ K)).E i) : Prop :=
  A.AsLog i y ∧ (A.coh (NΓ K)).Cycle y ∧
    A.fromForms i ((A.coh (NΓ K)).cl y) = x

end OAI.NumberTheory.Transcendence.Cell

namespace OAI.NumberTheory.Transcendence.Geo

class Extraction : Prop extends LogGammaInj where
  unique {K : Type} [Field K] (s : K →+* ℂ) {A : Cell (SchFT K)}
      (h : A.EffectiveSQP) {i : ℤ} (x : A.FD i i) : ∃! y, A.LogRep x.val y
  snc {K : Type} [Field K] (s : K →+* ℂ) (S : SNC K) {i} (y) :
    S.U.ExtendsLog (S.restrictΓ.f i y)
  proj {K : Type} [Field K] (s : K →+* ℂ) (X : SchFT K) [IsProjective X.π]
      {i} (x : X.AlgForms.E i) :
    X.ExtendsLog x
  compact {K : Type} [Field K] (s : K →+* ℂ) (X : SchFT K)
      [Smooth X.π] [IsQuasiProjective X.π] :
    ∃ S : SNC K, S.U = X

end OAI.NumberTheory.Transcendence.Geo

namespace OAI.NumberTheory.Transcendence.Cell

open Classical in
/-- Bottom extraction: the common-form representative, if available as
a linear map; otherwise the zero map. -/
def extractD (A : Cell (SchFT K)) (i : ℤ) :
    A.FD i i →ₗ[K] (A.coh (NΓ K)).E i :=
  if h : ∃ f : A.FD i i →ₗ[K] (A.coh (NΓ K)).E i, ∀ x, A.LogRep x.val (f x)
  then h.choose else 0

variable [Extraction] (s : K →+* ℂ) {A B : Cell (SchFT K)} (h : A.EffectiveSQP) {i : ℤ}
include s h

lemma spec_extractD (x : A.FD i i) : A.LogRep x.val (A.extractD i x) := by
  classical
  unfold extractD
  split
  · rename_i hex; exact hex.choose_spec x
  rename_i hn
  exfalso
  choose f hf using fun y : A.FD i i => (Extraction.unique s h y).exists
  have add (a b : A.FD i i) : f (a + b) = f a + f b :=
    (Extraction.unique s h _).unique (hf (a + b))
      ⟨(hf a).1.add (hf b).1, (hf a).2.1.add (hf b).2.1, by
        rw [Cx.cl_add (hf a).2.1 (hf b).2.1, map_add, (hf a).2.2, (hf b).2.2]; rfl⟩
  have smul (c : K) (a : A.FD i i) : f (c • a) = c • f a :=
    (Extraction.unique s h _).unique (hf (c • a))
      ⟨(hf a).1.smul _, (hf a).2.1.smul _, by
        rw [Cx.cl_smul c (hf a).2.1, map_smul, (hf a).2.2]; rfl⟩
  exact hn ⟨⟨⟨f, add⟩, smul⟩, hf⟩

attribute [local irreducible] extractD

lemma asLog_extractD (x : A.FD i i) : A.AsLog i (A.extractD i x) :=
  (spec_extractD s h x).1

lemma cycle_extractD (x : A.FD i i) : (A.coh (NΓ K)).Cycle (A.extractD i x) :=
  (spec_extractD s h x).2.1

lemma fromForms_extractD (x : A.FD i i) :
    A.fromForms i ((A.coh (NΓ K)).cl (A.extractD i x)) = x.val :=
  (spec_extractD s h x).2.2

lemma injective_extractD : Injective (A.extractD i) := fun x y e =>
  Subtype.ext (by rw [← fromForms_extractD s h, ← fromForms_extractD s h, e])

lemma extractD_eq (x : A.FD i i) {y : (A.coh (NΓ K)).E i}
    (hy : A.AsLog i y) (hcy : (A.coh (NΓ K)).Cycle y)
    (he : A.fromForms i ((A.coh (NΓ K)).cl y) = x.val) :
    A.extractD i x = y :=
  (Extraction.unique s h x).unique (spec_extractD s h x) ⟨hy, hcy, he⟩

lemma pull_extractD (hB : B.EffectiveSQP) (f : A ⟶ B) (x : B.FD i i) :
    (pull (NΓ K) f).f i (B.extractD i x) =
      A.extractD i ⟨pullD i f x, pullD_mem_FD f x.prop⟩ := by
  symm
  refine extractD_eq s h _ ((asLog_extractD s hB x).pull f)
    ((cycle_extractD s hB x).map _) ?_
  rw [← Cx.Hom.H_cl _ (cycle_extractD s hB x), ← pullD_fromForms, fromForms_extractD s hB]

end OAI.NumberTheory.Transcendence.Cell

namespace AlgebraicGeometry.SFT
open OAI.NumberTheory.Transcendence.Cell
attribute [local irreducible] Cell.extractD

/-- Bottom extraction for one scheme. -/
def extractD (X : SchFT K) (i : ℤ) : (single X).FD i i →ₗ[K] X.AlgForms.E i :=
  (cohSingleIso (NΓ K) X).hom.fLinear (cohSingleIso_linear _ K _) i ∘ₗ (single X).extractD i

variable {X Y : SchFT K} {i : ℤ}

lemma extractD_apply (x : (single X).FD i i) :
    X.extractD i x = (cohSingleIso (NΓ K) X).hom.f i ((single X).extractD i x) := rfl

attribute [local irreducible] extractD

variable [Extraction] (s : K →+* ℂ)
  [Smooth X.π] [IsQuasiProjective X.π] [Smooth Y.π] [IsQuasiProjective Y.π]
include s

lemma cycle_extractD (x : (single X).FD i i) : X.AlgForms.Cycle (X.extractD i x) := by
  rw [extractD_apply]
  exact (Cell.cycle_extractD s (effectiveSQP_single X) x).map _

lemma extendsLog_extractD (x : (single X).FD i i) : X.ExtendsLog (X.extractD i x) := by
  rw [extractD_apply]
  exact ((asLog_single _).mp (asLog_extractD s (effectiveSQP_single X) x)).1

lemma formsD_extractD (x : (single X).FD i i) :
    X.formsD i (X.AlgForms.cl (X.extractD i x)) = x.val := by
  rw [extractD_apply, ← Cx.Hom.H_cl _ (Cell.cycle_extractD s (effectiveSQP_single X) x),
    ← fromForms_eq_formsD, fromForms_extractD s (effectiveSQP_single X)]

lemma injective_extractD : Injective (X.extractD i) := fun x y e =>
  Subtype.ext (by rw [← formsD_extractD s, ← formsD_extractD s, e])

private lemma extractD_eq_aux (x : (single X).FD i i) {y : X.AlgForms.E i}
    (hy : X.ExtendsLog y) (hcy : X.AlgForms.Cycle y)
    (he : X.formsD i (X.AlgForms.cl y) = x.val) :
    X.extractD i x = y := by
  rw [extractD_apply, Cell.extractD_eq s (effectiveSQP_single X) x
    ((asLog_single_inv y).mpr ⟨hy, fun l => (lt_irrefl _ l).elim⟩)
    (hcy.map _), Cx.iso_inv_hom_apply]
  rw [← Cx.Hom.H_cl _ hcy, ← formsD_eq, he]

lemma ExtendsLog.cycle {y : X.AlgForms.E i} (hy : X.ExtendsLog y) :
    X.AlgForms.Cycle y := by
  change X.AlgForms.d rfl y = 0
  rw [← extractD_eq_aux s 0 (hy.d rfl) (Cx.cycle_d ..), map_zero]
  simp

lemma extractD_eq (x : (single X).FD i i) {y : X.AlgForms.E i}
    (hy : X.ExtendsLog y)
    (he : X.formsD i (X.AlgForms.cl y) = x.val) :
    X.extractD i x = y :=
  extractD_eq_aux s x hy (hy.cycle s) he

lemma range_extractD (y : X.AlgForms.E i) :
    y ∈ LinearMap.range (X.extractD i) ↔ X.ExtendsLog y :=
  ⟨by rintro ⟨x, rfl⟩; exact extendsLog_extractD s x,
    fun h => ⟨⟨_, h.mem_FD (h.cycle s)⟩, extractD_eq s _ h rfl⟩⟩

lemma map_extractD (f : X ⟶ Y) (x : (single Y).FD i i) :
    ((NΓ K).map f.op).f i (Y.extractD i x) =
      X.extractD i ⟨pullD i (singleMap f) x, pullD_mem_FD _ x.prop⟩ := by
  symm
  refine extractD_eq s _ ((extendsLog_extractD s x).map f) ?_
  rw [← Cx.Hom.H_cl _ (cycle_extractD s x), ← pullD_formsD, formsD_extractD s]

lemma extractD_dlogD (u : Γ(X.X, ⊤)ˣ) :
    X.extractD 1 ⟨X.dlogD u, X.dlogD_mem_FD u⟩ = X.dlog u :=
  extractD_eq s _ (X.extendsLog_dlog u) (by rw [← dlogD])

lemma extendsLog_of_projective (Z : SchFT K) [IsProjective Z.π] (y : Z.AlgForms.E i) :
    Z.ExtendsLog y :=
  Extraction.proj s Z y

lemma surjective_extractD (Z : SchFT K) [Smooth Z.π] [IsProjective Z.π] :
    Function.Surjective (Z.extractD i) := fun y => by
  have := IsProjective.isQuasiProjective Z.π
  exact (range_extractD s y).mpr (extendsLog_of_projective s Z y)

end AlgebraicGeometry.SFT

/-! ## Base change -/

attribute [local irreducible] SFT.extractD Cell.extractD

variable [Extraction] {i : ℤ} {σ : K →+* L} (t : L →+* ℂ)
include t

namespace AlgebraicGeometry.SFT
open OAI.NumberTheory.Transcendence.Cell

variable {X : SchFT K} [Smooth X.π] [IsQuasiProjective X.π] {Y : SchFT L}

variable (σ) in
lemma ExtendsLog.base {x : X.AlgForms.E i} (hx : X.ExtendsLog x) :
    (X.baseChange (Sp.map σ)).ExtendsLog (((NΓbase σ).app (op X)).f i x) := by
  obtain ⟨S, rfl⟩ := Extraction.compact (t.comp σ) X
  obtain ⟨y, rfl⟩ := hx.extend
  have e : ((NΓbase σ).app (op S.U)).f i (S.restrictΓ.f i y) =
      (S.baseChange (Sp.map σ)).restrictΓ.f i
        (((logsBase DiffSpace.sections σ).app (op S)).f i y) :=
    congrArg (fun g => g.f i y) (logsOpen_base DiffSpace.sections σ S)
  rw [e]
  exact Extraction.snc t (S.baseChange (Sp.map σ)) _

lemma ExtendsLog.along {x : X.AlgForms.E i} (hx : X.ExtendsLog x)
    (f : Y.X ⟶ X.X) (hf : f ≫ X.π = Y.π ≫ Sp.map σ) :
    Y.ExtendsLog ((Along.pullObj (NΓbase σ) f hf).f i x) :=
  (hx.base σ t).map (liftBC _ f hf)

lemma along_extractD [Smooth Y.π] [IsQuasiProjective Y.π]
    (f : Y.X ⟶ X.X) (hf : f ≫ X.π = Y.π ≫ Sp.map σ) (x : (single X).FD i i) :
    (Along.pullObj (NΓbase σ) f hf).f i (X.extractD i x) =
      Y.extractD i ⟨(Along.single _ f hf).pullD i x,
        (Along.single _ f hf).pullD_mem_FD x.prop⟩ := by
  symm
  refine extractD_eq t _ ((extendsLog_extractD (t.comp σ) x).along t f hf) ?_
  rw [← Cx.Hom.H_cl _ (cycle_extractD (t.comp σ) x), ← along_formsD,
    formsD_extractD (t.comp σ)]

end AlgebraicGeometry.SFT

namespace OAI.NumberTheory.Transcendence.Cell

variable {A : Cell (SchFT K)} {B : Cell (SchFT L)}

lemma AsLog.along {p} {x : (A.coh (NΓ K)).E i} (hx : A.AsLog p x)
    (hs : ∀ a, Smooth (A.X a).π) (hp : ∀ a, IsQuasiProjective (A.X a).π)
    (f : Along B A (Sp.map σ)) :
    B.AsLog p ((f.pull (NΓbase σ)).f i x) := by
  rw [← f.pull_bc_hom, Cx.Hom.comp_f, AddMonoidHom.comp_apply]
  apply AsLog.pull
  intro a j
  rw [Along.val_pull_bc]
  exact ⟨(hx a j).1.base σ t, fun l => by rw [(hx a j).2 l, map_zero]⟩

lemma Along.pull_extractD (hA : A.EffectiveSQP) (hB : B.EffectiveSQP)
    (f : Along B A (Sp.map σ)) (x : A.FD i i) :
    (f.pull (NΓbase σ)).f i (A.extractD i x) =
      B.extractD i ⟨f.pullD i x, f.pullD_mem_FD x.prop⟩ := by
  symm
  refine extractD_eq t hB _ ((asLog_extractD (t.comp σ) hA x).along t hA.smooth hA.qp f)
    ((cycle_extractD (t.comp σ) hA x).map _) ?_
  rw [← Cx.Hom.H_cl _ (cycle_extractD (t.comp σ) hA x), ← Along.pullD_fromForms,
    fromForms_extractD (t.comp σ) hA]

end OAI.NumberTheory.Transcendence.Cell
