module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormOfHol
public import OAI.NumberTheory.Transcendence.Geo.Log.Comparison

/-!
# Evaluation of form germs

In particular, evaluation after transferring from algebraic to smooth germs.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open Analytic TopologicalSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [Plots V] [IsSmoothModel V]

namespace Analytic.Form

variable {X : Type} [TopologicalSpace X] [Plots X] {p : V → X} {t : V} {x : X}

lemma exists_germEval (e : p t = x) (h : SmoothAt p t) :
    ∃ L : stalk x →ₐ[ℂ] Ext V, ∀ {U : Opens X} (hx : x ∈ U) (α : Form X U),
      L (germ hx α) = α.eval p t := by
  subst x
  let L := germLift (x := p t) (fun U _ α => α.eval p t)
    (fun _ _ _ hx _ => eval_restr ⟨h,hx⟩)
  have hL {U : Opens X} (hx : p t ∈ U) (α : Form X U) :
      L (germ hx α) = α.eval p t := germLift_germ ..
  have hx : p t ∈ (⊤ : Opens X) := trivial
  have test : Tests ⊤ p t := ⟨h,hx⟩
  let l : stalk (p t) →ₐ[ℂ] Ext V :=
    { toFun := L
      map_zero' := by simpa using hL hx 0
      map_one' := by simpa [test] using hL hx 1
      map_add' a b := by
        obtain ⟨U,hx,α,β,rfl,rfl⟩ := germ_surj₂ a b
        rw [← map_add, hL, hL, hL, eval_add]
      map_mul' a b := by
        obtain ⟨U,hx,α,β,rfl,rfl⟩ := germ_surj₂ a b
        rw [← map_mul, hL, hL, hL, eval_mul]
      commutes' c := by simpa [test] using hL hx (algebraMap ℂ _ c) }
  exact ⟨l, hL⟩

def germEval (e : p t = x) (h : SmoothAt p t) : stalk x →ₐ[ℂ] Ext V :=
  (exists_germEval e h).choose

lemma germEval_germ (e : p t = x) (h : SmoothAt p t)
    {U : Opens X} (hx : x ∈ U) (α : Form X U) :
    germEval e h (germ hx α) = α.eval p t :=
  (exists_germEval e h).choose_spec hx α

lemma germEval_raw (e : p t = x) (h : SmoothAt p t) (α : Form X) :
    germEval e h (α.raw x) = α.eval p t := by
  erw [raw_of_mem α trivial, germEval_germ]

end Analytic.Form

namespace Geo

open Form

variable {S : Scheme.{0}} {s : S.pt ℂ} {X : SFT S}
  {p : V → X.pt s} {t : V} {x : X.pt s}

abbrev naiveStalk (X : SFT S) (y : X.X) := ((LogFam.ofSFT S).obj X).diff.stalk y

local notation "D" => naiveStalk X x.val.support

/-- From algebraic form germs to smooth form germs. -/
def algStalkForm (X : SFT S) (x : X.pt s) :
    (naiveStalk X x.val.support).cdga.Hom (stalk x) :=
  (ofHol x).comp ((compareMap s X).allows x).map

lemma algStalkForm_of {f : X.X.Raw} (hf : X.X.RegAt x.val.support f) :
    (algStalkForm X x).f ((D).of (f x.val.support)) =
      ofHolOs x (holGerm x (fun y : X.pt s => y.val.eval f)) := by
  rw [← X.π.anHolMap_apply hf, ← ofHol_of]
  exact congrArg _ (((compareMap s X).allows x).map_of _)

/-- A regular coordinate gives a holomorphic function locally. -/
lemma alg_hol {f : X.X.Raw} (hf : X.X.RegAt x.val.support f) :
    ∃ U : Opens (X.pt s), x ∈ U ∧ HolOn (fun y : X.pt s => y.val.eval f) U := by
  have h : HolAt (fun y : X.pt s => y.val.eval f) x := X.π.regAt_eval hf
  obtain ⟨u,sub,ou,hu⟩ := mem_nhds_iff.mp h.eventually
  exact ⟨⟨u,ou⟩,hu,fun _ hy => sub hy⟩

/-- Evaluation of algebraic germs. -/
def algEval (e : p t = x) (h : SmoothAt p t) : (D).Forms →+* Ext V :=
  (germEval e h).toRingHom.comp (algStalkForm X x).f

lemma algEval_of_raw (e : p t = x) (h : SmoothAt p t)
    {f : X.X.Raw} (hf : X.X.RegAt x.val.support f) :
    algEval e h ((D).of (f x.val.support)) = algebraMap ℂ _ (x.val.eval f) := by
  obtain ⟨U,hx,hf'⟩ := alg_hol hf
  change germEval e h ((algStalkForm X x).f _) = _
  rw [algStalkForm_of hf, ofHolOs_holGerm hx hf', germEval_germ,
    eval_ofFun ⟨h,by rwa [e]⟩, e]

lemma algEval_of (e : p t = x) (h : SmoothAt p t)
    (a : X.X.Os x.val.support) :
    algEval e h ((D).of a) = algebraMap ℂ _ (x.val.evalOs a) := by
  obtain ⟨f,hf,rfl⟩ := X.X.exists_regAt a
  exact algEval_of_raw e h hf

lemma algEval_Dx (e : p t = x) (h : SmoothAt p t)
    {f : X.X.Raw} (hf : X.X.RegAt x.val.support f) :
    algEval e h ((D).Dx (f x.val.support)) =
    Ext.ι (fderiv ℝ (fun z => (p z).val.eval f) t) := by
  obtain ⟨U,hx,hf'⟩ := alg_hol hf
  change germEval e h ((algStalkForm X x).f _) = _
  rw [← Diff.d_of, CDGA.Hom.map_d, algStalkForm_of hf,
    ofHolOs_holGerm hx hf', ← germ_d, germEval_germ,
    eval_d_ofFun ⟨h,by rwa [e]⟩]
  rfl

lemma algEval_eq (e : p t = x) (h : SmoothAt p t)
    (α : Form (X.pt s)) (a : (D).Forms)
    (ha : α.raw x = (algStalkForm X x).f a) :
    algEval e h a = α.eval p t :=
  (congrArg (germEval e h) ha.symm).trans (germEval_raw e h α)

end Geo
end OAI.NumberTheory.Transcendence
