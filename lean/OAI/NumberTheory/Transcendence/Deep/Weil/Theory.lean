module

public import OAI.NumberTheory.Transcendence.Deep.Weil.Base
public import OAI.NumberTheory.Transcendence.Deep.Weil.PencilSpec
public import OAI.NumberTheory.Transcendence.Deep.Weil.CohSpectrum

/-!
# A cohomology theory package for the Weil argument

This is a proof-organization layer. `Theory S` packages the cohomology data
we will need, including standard properties from Betti and the action of
special morphisms.

At the end we will instantiate this with Betti cohomology for a scalar
extension of `S.O` to ℂ, for *any* action of special morphisms satisfying
the compatibility with composition, reduction and products.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open Function (Injective Surjective Bijective)

namespace OAI.NumberTheory.Transcendence.Deep.Weil

variable {S : Setting} {X Y Z : SchFT S.O}

def Partition {T : Scheme.{0}} {B : SFT T} {ι : Type} {A : ι → SFT T}
    (f : ∀ j, A j ⟶ B) : Prop :=
  ∀ {K : Type} [Field K] (x : T.pt K),
    Bijective (fun a : Σ j, (A j).pt x => (f a.1).pt a.2)

/-- Weak Lefschetz property for a pullback. `d` the dimension of
the ambient variety. -/
structure WL {A B : Coh} (d : ℕ) (a : A ⟶ B) : Prop where
  inj (i : ℤ) : i < d → Injective (a.app i)
  surj (i : ℤ) : i+1 < d → Surjective (a.app i)

lemma WL.bij {A B : Coh} {d : ℕ} {a : A ⟶ B} (w : WL d a) (i : ℤ)
    (hi : i+1 < d) : Bijective (a.app i) :=
  ⟨w.inj i (by omega), w.surj i hi⟩

/-- Cohomology theory for the Weil argument. -/
structure Theory (S : Setting) where
  H (X : SchFT S.O) : Coh
  pull {X Y : SchFT S.O} (f : X ⟶ Y) : H Y ⟶ H X
  pull_id (X : SchFT S.O) : pull (𝟙 X) = 𝟙 (H X)
  pull_comp {X Y Z : SchFT S.O} (f : X ⟶ Y) (g : Y ⟶ Z) : pull (f ≫ g) = pull g ≫ pull f
  respects {X Y : SchFT S.O} (f : X ⟶ Y) : (pull f).Respects
  product (X Y : SchFT S.O) : Coh.Product (pull (X.fst Y)) (pull (X.snd Y))
  mv {X Y Z W : SchFT S.O} {a : Y ⟶ X} {b : Z ⟶ X} {c : W ⟶ Y} {d : W ⟶ Z}
    (pb : IsPullback c.hom d.hom a.hom b.hom)
    (exc : IsProperExcision a.hom b.hom) :
    Coh.MV (pull a) (pull b) (pull c) (pull d)
  point : (H S.bot).IsPoint
  prank (ι : Type) [Finite ι] : (H (S.space ι)).PRank (Nat.card ι - (1:ℤ))
  union {X : SchFT S.O} {ι : Type} [Finite ι] {Y : ι → SchFT S.O} [∀ j, IsProjective (Y j).π]
    {f : ∀ j, Y j ⟶ X} (h : Partition f) :
    Coh.DisjointUnion (fun j => pull (f j))
  wt (X : SchFT S.O) [Smooth X.π] [IsProjective X.π] : (H X).Weighted
  pd {X : SchFT S.O} [Smooth X.π] [IsProjective X.π] {d : ℕ} (h : Dim X d) :
    (H X).PD (2*d)
  wl {X Y : SchFT S.O} [Smooth X.π] [IsProjective X.π]
    {d : ℕ} (h : Dim X d) {i : Y ⟶ X} (cut : SFT.AffineCut i) : WL d (pull i)
  hl {X : SchFT S.O} [Smooth X.π] [IsProjective X.π] {d : ℕ} (h : Dim X d)
    {ι : Type} [Finite ι] (i : X ⟶ S.space ι) [IsClosedImmersion i.hom] :
    ∃ z, (H X).LClass d ((pull i).app 2 z)
  sp {X Y : SchFT S.O} [Smooth X.π] [IsProjective X.π] [Smooth Y.π] [IsProjective Y.π]
    (f : special X ⟶ special Y) : H Y ⟶ H X
  sp_comp {X Y Z : SchFT S.O} [Smooth X.π] [IsProjective X.π] [Smooth Y.π] [IsProjective Y.π]
    [Smooth Z.π] [IsProjective Z.π] (f : special X ⟶ special Y) (g : special Y ⟶ special Z) :
    sp (f ≫ g) = sp g ≫ sp f
  sp_red {X Y : SchFT S.O} [Smooth X.π] [IsProjective X.π] [Smooth Y.π] [IsProjective Y.π]
    (f : X ⟶ Y) : sp (red f) = pull f

namespace Theory

variable (T : Theory S)

lemma rankP (d : ℕ) : (T.H (S.P d)).PRank d := by
  simpa using T.prank (Fin (d+1))

lemma short {W : SchFT S.O} [Smooth X.π] [IsProjective X.π] [Smooth W.π] [IsProjective W.π]
    {a : Y ⟶ X} {b : Z ⟶ X} {c : W ⟶ Y} {d : W ⟶ Z}
    (pb : IsPullback c.hom d.hom a.hom b.hom)
    (exc : IsProperExcision a.hom b.hom) :
    Coh.ShortMV (T.pull a) (T.pull b) (T.pull c) (T.pull d) :=
  (T.mv pb exc).short (T.wt X) (T.wt W)

variable [Smooth X.π] [IsProjective X.π]
  [Smooth Y.π] [IsProjective Y.π] [Smooth Z.π] [IsProjective Z.π]

lemma lclass {d : ℕ} (h : Dim X d) : ∃ z, (T.H X).LClass d z := by
  obtain ⟨_,_,e,_⟩ := (PSpace.isProjective_iff_rel X).mp inferInstance
  obtain ⟨_,hz⟩ := T.hl h e
  exact ⟨_, hz⟩

lemma sp_id : T.sp (𝟙 (special X)) = 𝟙 _ := by
  rw [← red_id, T.sp_red, T.pull_id]

lemma sp_pow (f : SpecEnd X) (m : ℕ) :
    T.sp (f^m) = (CategoryTheory.End.of (T.sp f)) ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero, CategoryTheory.End.one_def, CategoryTheory.End.one_def, T.sp_id]
  | succ m ih =>
    rw [pow_succ, pow_succ', CategoryTheory.End.mul_def, CategoryTheory.End.mul_def,
      T.sp_comp, ih]

lemma sp_then (f : special Y ⟶ special Z) (g : X ⟶ Y) :
    T.sp f ≫ T.pull g = T.sp (red g ≫ f) := by rw [T.sp_comp,T.sp_red]

lemma then_sp (f : Y ⟶ Z) (g : special X ⟶ special Y) :
    T.pull f ≫ T.sp g = T.sp (g ≫ red f) := by rw [T.sp_comp,T.sp_red]

lemma compatible {f : SpecEnd X} {g : SpecEnd Y} {i : X ⟶ Y}
    (h : f ≫ red i = red i ≫ g) :
    Coh.Compatible (T.sp g) (T.sp f) (T.pull i) := by
  rw [Coh.Compatible, T.sp_then, T.then_sp, h]

lemma compatible_of_pts {f : SpecEnd X} {g : SpecEnd Y} {i : X ⟶ Y}
    (h : ∀ x, i.pt (act f x) = act g (i.pt x)) :
    Coh.Compatible (T.sp g) (T.sp f) (T.pull i) :=
  T.compatible (spec_ext fun x => by rw [act_comp,act_comp,act_red,act_red,h])

lemma konst_high (y : Pts Y) {i : ℤ} (hi : i ≠ 0) : (T.sp (konst X y)).app i = 0 := by
  have := T.point.van hi
  rw [konst_as, T.sp_comp, Coh.comp_app]
  ext x
  rw [LinearMap.comp_apply, Subsingleton.elim ((T.sp (konst S.bot y)).app i x) 0, map_zero]
  rfl

lemma konst_trace (x : Pts X) : Coh.eTrace (T.sp (konst X x)) = 1 := by
  rw [konst_as, T.sp_comp, Coh.eTrace_comm, ← T.sp_comp,
    spec_ext (f := konst _ x ≫ red X.toBase) (g := 𝟙 _) (fun _ => Subsingleton.elim _ _), T.sp_id, T.point.eTrace_id]

lemma count_profile (q m : ℕ) (f : SpecEnd X) :
    Profile.count q m (Coh.profile q (T.sp f)) = Coh.eTrace (T.sp (f^m)) := by
  rw [Coh.count_profile, T.sp_pow]

lemma profile_prod (q : ℕ) (f : SpecEnd X) (g : SpecEnd Y) :
    Coh.profile q (T.sp (specProd f g)) =
      Coh.profile q (T.sp f) * Coh.profile q (T.sp g) :=
  (T.product X Y).profile_mul (T.compatible (prod_fst f g)) (T.compatible (prod_snd f g)) q

lemma trace_prod (f : SpecEnd X) (g : SpecEnd Y) :
    Coh.eTrace (T.sp (specProd f g)) = Coh.eTrace (T.sp f) * Coh.eTrace (T.sp g) := by
  simpa only [map_mul, T.count_profile, pow_one] using
    congrArg (Profile.count 1 1) (T.profile_prod 1 f g)

/-! ## Dimension inflation for the trace argument -/

/-- Auxiliary detecting class used in the trace proof. -/
def Detects (f : SpecEnd X) (h : (T.H X).M 2) : Prop :=
  (T.sp f).app 2 h = 0 ∧
    ∀ i : ℤ, i ≤ 4 → Injective ((T.H X).cup (show 2+i=2+i from rfl) h)

lemma detects_prod (f : SpecEnd X) (y : Pts (S.P 5)) :
    ∃ h, T.Detects (specProd f (konst _ y)) h := by
  obtain ⟨z,hz⟩ := T.lclass (S.dim_P 5)
  refine ⟨(T.pull (X.snd _)).app 2 z, ?_, fun i hi => (T.product X _).inj hz rfl (by omega)⟩
  rw [← (T.compatible (prod_snd f (konst _ y))).comm, T.konst_high _ (by decide),
    LinearMap.zero_apply, map_zero]

lemma trace_of_large
    (h : ∀ (Y : SchFT S.O) [Smooth Y.π] [IsProjective Y.π] (d : ℕ) (g : SpecEnd Y) (z),
      5 ≤ d → Dim Y d → IsTraceable g → T.Detects g z →
      Coh.eTrace (T.sp g) = count g)
    {d : ℕ} (hd : Dim X d) {f : SpecEnd X} (hf : IsTraceable f) :
    Coh.eTrace (T.sp f) = count f := by
  let y : Pts (S.P 5) := PSpace.relPtLift _
    (PSpace.ofVec (fun _ => 1) (PSpace.unimod_of_isUnit (i := 0) isUnit_one))
  obtain ⟨z,hz⟩ := T.detects_prod f y
  have he := h _ (d+5) _ z (by omega) (hd.prod (S.dim_P 5))
    (hf.prod (traceable_konst y)) hz
  rwa [T.trace_prod, T.konst_trace, mul_one, count_prod, count_konst, mul_one] at he

end Theory

/-- The fixed-point trace formula on schemes of constant relative
dimension, for special endomorphisms with zero differential. -/
class TraceFormula : Prop where
  trace {S : Setting} (T : Theory S) {X : SchFT S.O} [Smooth X.π] [IsProjective X.π]
    {d : ℕ} (hd : Dim X d) {f : SpecEnd X} (hf : IsTraceable f) :
    Coh.eTrace (T.sp f) = count f

end OAI.NumberTheory.Transcendence.Deep.Weil
