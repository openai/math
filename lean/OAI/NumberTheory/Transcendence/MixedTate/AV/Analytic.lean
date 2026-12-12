module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Dual
public import OAI.NumberTheory.Transcendence.Geo.An.Eval
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Analytic preliminaries: group points, group operations and Lie algebra

Complex points (in a fiber) are Hausdorff topological groups, with
the plot structure used throughout this project, for which all group operations
are holomorphic. The latter is true also in families.

The Lie algebra over ℂ is equipped with some norm and its standard plots.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Topology Filter

namespace OAI.NumberTheory.Transcendence.AGp

open Analytic

variable {S T : Scheme.{0}} {G H : AGp S} {s : S.pt ℂ}
variable {k : Reg} {M : Type*} [TopologicalSpace M] [Plots M] {x : M}

/-! ### Point operations -/

instance : Plots (G.pt s) := Plots.induced pt.val

lemma regAt_pt_iff {p : M → G.pt s} :
    RegAt k p x ↔ RegAt k (fun y => (p y).val) x :=
  regAt_induced_iff pt.val isEmbedding_val.isInducing

@[fun_prop] lemma regAt_val (p : G.pt s) : RegAt k pt.val p :=
  regAt_pt_iff.mp regAt_id

@[fun_prop] lemma regAt_rawEquiv (p : G.pt s) : RegAt k (G.rawEquiv s) p :=
  regAt_subtype.mpr (regAt_val _)

@[fun_prop] lemma regAt_rawEquiv_symm (p : G.alg.pt s) :
    RegAt k (G.rawEquiv s).symm p :=
  regAt_pt_iff.mpr (regAt_subtype.mp regAt_id)

section Family
variable {b : M → S.pt ℂ} {p p' : ∀ y, G.pt (b y)} {q : ∀ y, H.pt (b y)}
variable {G' : AGp T} {c : M → T.pt ℂ} {u : S ⟶ T}

/-- Regularity of a family of complex points (with implicitly varying base point). -/
def PtAt (k : Reg) (p : ∀ y, G.pt (b y)) (x : M) : Prop :=
  RegAt k (fun y => (p y).val) x

namespace PtAt

lemma iff_regAt {p : M → G.pt s} :
    PtAt k p x ↔ RegAt k p x :=
  regAt_pt_iff.symm

lemma val (h : PtAt k p x) : RegAt k (fun y => (p y).val) x := h

lemma base (h : PtAt k p x) : RegAt k b x := by
  simpa only [pt.property] using (G.alg.π.regAt_pt _).fun_comp h.val

lemma comp {N : Type*} [TopologicalSpace N] [Plots N] {z : N} {f : N → M}
    (h : PtAt k p (f z)) (hf : RegAt k f z) :
    PtAt k (fun w => p (f w)) z :=
  h.val.comp hf

lemma eventually (h : PtAt k p x) : ∀ᶠ y in 𝓝 x, PtAt k p y := h.val.eventually

lemma congr (h : PtAt k p x) (he : ∀ᶠ y in 𝓝 x, p y = p' y) :
    PtAt k p' x :=
  h.val.congr (he.mono fun _ hy => congrArg _ hy)

lemma run {X : SFT S} {r : ∀ y, X.pt (b y)}
    (h : RegAt k (fun y => (r y).val) x) (f : X ⟶ G.alg) :
    PtAt k (fun y => G.run f (r y)) x :=
  (f.hom.regAt_pt _).comp h

lemma act (h : PtAt k p x) (f : G.alg ⟶ H.alg) :
    PtAt k (fun y => act G H f _ (p y)) x :=
  (f.hom.regAt_pt _).comp h.val

lemma pt (h : PtAt k p x) (f : G ⟶ H) :
    PtAt k (fun y => f.pt _ (p y)) x := by
  simpa only [act_alg] using h.act f.alg

lemma cart (h : PtAt k p x) (a : Cart u G G') (e : ∀ y, u.pt (b y) = c y) :
    PtAt k (fun y => a.pt (e y) (p y)) x := by
  simp only [PtAt, Cart.pt_val]
  exact (a.alg.hom.regAt_pt _).comp h.val

lemma cart_symm {p : ∀ y, G'.pt (c y)} (h : PtAt k p x)
    (a : Cart u G G') (e : ∀ y, u.pt (b y) = c y) (hb : RegAt k b x) :
    PtAt k (fun y => (a.pt (e y)).symm (p y)) x := by
  rw [PtAt, a.alg.pb.regAt_pt_iff]
  simpa only [← Cart.pt_val (e := e _), AddEquiv.apply_symm_apply, AGp.pt.property] using
    And.intro h.val hb

lemma zero (G : AGp S) (hb : RegAt k b x) :
    PtAt k (fun y => (0 : G.pt (b y))) x := by
  simpa using run (r := fun y => SFT.basePt (b y)) hb G.zeroHom

lemma pairPt (h : PtAt k p x) (h' : PtAt k q x) :
    PtAt k (fun y => pairPt (p y) (q y)) x := by
  have pb : IsPullback (fst G H).alg.hom (snd G H).alg.hom G.alg.π H.alg.π := by
    rw [fst_alg, snd_alg]
    exact SFT.prod_pb ..
  rw [PtAt, pb.regAt_pt_iff]
  simpa only [alg_val, fst_pairPt, snd_pairPt] using And.intro h.val h'.val

lemma add (h : PtAt k p x) (h' : PtAt k p' x) :
    PtAt k (fun y => p y + p' y) x := by
  simpa using (h.pairPt h').pt (copair (𝟙 G) (𝟙 G))

lemma neg (h : PtAt k p x) :
    PtAt k (fun y => -(p y)) x := by
  simpa using h.pt (-𝟙 G)

lemma sub (h : PtAt k p x) (h' : PtAt k p' x) :
    PtAt k (fun y => p y - p' y) x := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

lemma nsmul (h : PtAt k p x) (n : ℕ) :
    PtAt k (fun y => n • p y) x := by
  simpa using h.pt (n • 𝟙 G)

lemma zsmul (h : PtAt k p x) (n : ℤ) :
    PtAt k (fun y => n • p y) x := by
  simpa using h.pt (n • 𝟙 G)

end PtAt
end Family

instance : RegAdd k (G.pt s) where
  regAt_add := PtAt.iff_regAt.mp (PtAt.add (PtAt.iff_regAt.mpr regAt_id.fst)
    (PtAt.iff_regAt.mpr regAt_id.snd))

instance : RegNeg k (G.pt s) where
  regAt_neg := PtAt.iff_regAt.mp (PtAt.neg (PtAt.iff_regAt.mpr regAt_id))

private lemma continuous_of_hol {N : Type*} [TopologicalSpace N] [Plots N] {f : M → N}
    (h : ∀ x, HolAt f x) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => (h x).continuousAt

instance : IsTopologicalAddGroup (G.pt s) where
  continuous_add := continuous_of_hol fun _ => RegAdd.regAt_add
  continuous_neg := continuous_of_hol fun _ => RegNeg.regAt_neg

@[fun_prop] lemma regAt_run {X : SFT S} (f : X ⟶ G.alg) (p : X.pt s) :
    RegAt k (G.run f) p :=
  PtAt.iff_regAt.mp (PtAt.run (regAt_subtype.mp regAt_id) f)

@[fun_prop] lemma continuous_run {X : SFT S} (f : X ⟶ G.alg) (s : S.pt ℂ) :
    Continuous (G.run f : X.pt s → _) :=
  continuous_of_hol (regAt_run _)

@[fun_prop] lemma regAt_act (f : G.alg ⟶ H.alg) (p : G.pt s) :
    RegAt k (act G H f s) p :=
  PtAt.iff_regAt.mp (PtAt.act (PtAt.iff_regAt.mpr regAt_id) f)

@[fun_prop] lemma continuous_act (f : G.alg ⟶ H.alg) (s : S.pt ℂ) :
    Continuous (act G H f s) :=
  continuous_of_hol (regAt_act _)

@[fun_prop] lemma regAt_pt (f : G ⟶ H) (p : G.pt s) :
    RegAt k (f.pt s) p :=
  PtAt.iff_regAt.mp (PtAt.pt (PtAt.iff_regAt.mpr regAt_id) f)

@[fun_prop] lemma continuous_pt (f : G ⟶ H) (s : S.pt ℂ) :
    Continuous (f.pt s) :=
  continuous_of_hol (regAt_pt f)

@[fun_prop] lemma regAt_pairPt {p : M → G.pt s} {q : M → H.pt s}
    (h : RegAt k p x) (k' : RegAt k q x) :
    RegAt k (fun y => pairPt (p y) (q y)) x :=
  PtAt.iff_regAt.mp (PtAt.pairPt (PtAt.iff_regAt.mpr h) (PtAt.iff_regAt.mpr k'))

@[fun_prop] lemma continuous_pairPt {N : Type*} [TopologicalSpace N]
    {p : N → G.pt s} {q : N → H.pt s} (h : Continuous p) (k : Continuous q) :
    Continuous (fun y => pairPt (p y) (q y)) :=
  (continuous_of_hol fun _ => regAt_pairPt regAt_id.fst regAt_id.snd).comp (h.prodMk k)

namespace Cart
variable {G' : AGp T} {t : T.pt ℂ} {u : S ⟶ T} (a : Cart u G G') (e : u.pt s = t)

@[fun_prop] lemma regAt_pt (p : G.pt s) :
    RegAt k (a.pt e) p :=
  PtAt.iff_regAt.mp (PtAt.cart (PtAt.iff_regAt.mpr regAt_id) a (fun _ => e))

@[fun_prop] lemma continuous_pt : Continuous (a.pt e) :=
  continuous_of_hol (regAt_pt a e)

@[fun_prop] lemma regAt_symm_pt (p : G'.pt t) :
    RegAt k (a.pt e).symm p :=
  PtAt.iff_regAt.mp (PtAt.cart_symm (PtAt.iff_regAt.mpr regAt_id) a (fun _ => e) regAt_const)

@[fun_prop] lemma continuous_symm_pt : Continuous (a.pt e).symm :=
  continuous_of_hol (regAt_symm_pt a e)

def homeo : G.pt s ≃ₜ G'.pt t where
  __ := (a.pt e).toEquiv
  continuous_toFun := continuous_pt ..
  continuous_invFun := continuous_symm_pt ..

@[simp] lemma homeo_apply (p : G.pt s) :
    a.homeo e p = a.pt e p := rfl

@[simp] lemma symm_homeo_apply (p : G'.pt t) :
    (a.homeo e).symm p = (a.pt e).symm p := rfl

end Cart

instance : T2Space (G.pt s) := by
  have : T0Space (G.pt s) := (t0Space_iff_inseparable _).mpr fun p q h => by
    have hv := h.map continuous_val
    have hs := (hv.map Scheme.pt.continuous_support).eq
    exact pt.ext (Scheme.pt.eq_of_eval_reg _ _ hs fun _ hr =>
      (hv.map_of_continuousAt (Scheme.pt.regAt_eval (k := .hol) hr).continuousAt
        (Scheme.pt.regAt_eval (k := .hol) (by rw [← hs]; exact hr)).continuousAt).eq)
  infer_instance

/-! ### Lie algebra as complex Banach space -/

instance : NormedAddCommGroup (G.Lie s) :=
  NormedAddCommGroup.induced _ _ (Module.finBasis ℂ (G.Lie s)).equivFun (LinearEquiv.injective _)

instance : NormedSpace ℂ (G.Lie s) :=
  NormedSpace.induced _ _ _ (Module.finBasis ℂ (G.Lie s)).equivFun

instance : NormedSpace ℝ (G.Lie s) :=
  NormedSpace.induced _ _ _ ((Module.finBasis ℂ (G.Lie s)).equivFun.restrictScalars ℝ)

instance : Module.Finite ℝ (G.Lie s) :=
  Module.Finite.trans ℂ _

instance : CompleteSpace (G.Lie s) :=
  FiniteDimensional.complete ℂ _

instance : Plots (G.Lie s) := Plots.ofComplex _
instance : IsHolModel (G.Lie s) := isHolModel_ofComplex _

end OAI.NumberTheory.Transcendence.AGp
