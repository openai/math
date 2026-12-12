module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.Integration
public import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Descent of smooth singular cochains

For regular covers, pullback identifies smooth singular cochains with
deck invariant cochains. Used to construct primitive witnesses.
-/

public section

open Function

section CoverCriterion

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]

@[ext] private structure DeckIndex (p : E → X) where
  fn : E → E
  cont : Continuous fn
  eqn : p ∘ fn = p

/-- Local homeomorphism with sufficiently many deck maps. -/
lemma IsLocalHomeomorph.isCoveringMap_of_deck [T2Space E] [PreconnectedSpace E]
    {p : E → X} (hp : IsLocalHomeomorph p) (hs : Surjective p)
    (hd : ∀ x y, p x = p y → ∃ g : E → E, Continuous g ∧ p ∘ g = p ∧ g x = y) :
    IsCoveringMap p := by
  intro x
  obtain ⟨a,rfl⟩ := hs x
  let I := DeckIndex p
  let : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  obtain ⟨e,hea,he⟩ := hp a
  let U := e.target
  let V := p ⁻¹' U
  have hV : IsOpen V := e.open_target.preimage hp.continuous
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := I)
    ⟨inferInstance,U,by rw [he]; exact e.map_source hea,e.open_target,hV,?_⟩
  have hpe (u : U) : p (e.symm u.val) = u.val :=
    (congrFun he _).trans (e.right_inv u.property)
  have heq (t : U × I) : p (t.2.fn (e.symm t.1.val)) = t.1.val :=
    (congrFun t.2.eqn _).trans (hpe _)
  let f : U × I → V := fun t =>
    ⟨_, show p _ ∈ U from (heq t).symm ▸ t.1.property⟩
  have hb : Bijective f := by
    constructor
    · rintro ⟨u,i⟩ ⟨v,j⟩ h
      have : u = v := Subtype.ext ((heq (u,i)).symm.trans
        ((congrArg (p ∘ Subtype.val) h).trans (heq (v,j))))
      subst v
      have sep : IsSeparatedMap p := T2Space.isSeparatedMap _
      exact Prod.ext rfl (DeckIndex.ext (sep.eq_of_comp_eq hp.isLocallyInjective
        i.cont j.cont (i.eqn.trans j.eqn.symm) _ (congrArg Subtype.val h)))
    · intro y
      let u : U := ⟨p y.val,y.property⟩
      obtain ⟨g,hg,hgp,hgy⟩ := hd _ y.val (hpe u)
      exact ⟨(u,⟨g,hg,hgp⟩),Subtype.ext hgy⟩
  have hc (i : I) : Continuous (fun u => f (u,i)) :=
    (i.cont.comp e.symm.continuousOn.domRestrict).subtype_mk _
  have ho : IsOpenMap f := by
    intro s hs
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨⟨u,i⟩,hu,rfl⟩
    have hi : IsOpenMap (fun v => f (v,i)) := by
      apply Topology.IsOpenEmbedding.isOpenMap
      refine (hp.comp hV.isOpenEmbedding_subtypeVal.isLocalHomeomorph).isOpenEmbedding_of_comp
        ?_ (hc i)
      rw [show (p ∘ Subtype.val) ∘ (fun v => f (v,i)) = (Subtype.val : U → X)
        from funext fun v => heq (v,i)]
      exact e.open_target.isOpenEmbedding_subtypeVal
    refine Filter.mem_of_superset ((hi _
      (hs.preimage (continuous_id'.prodMk (continuous_const (y := i))))).mem_nhds
        ⟨u,hu,rfl⟩) ?_
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨_,hv,rfl⟩
  let H := (Equiv.ofBijective f hb).toHomeomorphOfContinuousOpen
    (continuous_prod_of_discrete_right.mpr hc) ho
  refine ⟨H.symm, fun x => (heq (H.symm x)).symm.trans ?_⟩
  exact congrArg (p ∘ Subtype.val) (H.apply_symm_apply x)

end CoverCriterion

namespace OAI.NumberTheory.Transcendence.Betti

open CategoryTheory Simplicial OAI.NumberTheory.Transcendence.Analytic

variable {E X : Type} [TopologicalSpace E] [Plots E] [TopologicalSpace X] [Plots X]

/-- Smooth covering hypotheses. -/
structure IsSmoothCover (p : C(E,X)) : Prop where
  surj : Surjective p
  chart (x) : ∃ e : RegChart .smooth E X, x ∈ e.source ∧ ⇑e = ⇑p
  covering : IsCoveringMap p

namespace IsSmoothCover

lemma of_deck [T2Space E] [PreconnectedSpace E] {p : C(E,X)}
    (hs : Surjective p) {k : Reg}
    (hc : ∀ x, ∃ e : RegChart k E X, x ∈ e.source ∧ ⇑e = ⇑p)
    (hd : ∀ x y, p x = p y → ∃ g : E → E, Continuous g ∧ p ∘ g = p ∧ g x = y) :
    IsSmoothCover p where
  surj := hs
  chart x := by
    obtain ⟨e,he,hep⟩ := hc x
    exact ⟨⟨e.toOpenPartialHomeomorph,
      fun _ h => (e.regAt h).smoothAt, fun _ h => (e.symm.regAt h).smoothAt⟩, he, hep⟩
  covering := by
    refine IsLocalHomeomorph.isCoveringMap_of_deck (fun x => ?_) hs hd
    obtain ⟨e,he,hep⟩ := hc x
    exact ⟨e.toOpenPartialHomeomorph,he,hep.symm⟩

variable {p : C(E,X)} (hp : IsSmoothCover p)
include hp

lemma smoothAt (x) : SmoothAt p x := by
  obtain ⟨e,he,hep⟩ := hp.chart x
  rw [← hep]; exact e.regAt he

lemma lift_simplex {n : ℕ} {s : C(simplex n, X)} (hs : SmoothSimplex s) :
    ∃ t : C(simplex n, E), SmoothSimplex t ∧ p.comp t = s := by
  classical
  obtain ⟨f,hf,hfs⟩ := hs
  have hopen : IsOpen {x | SmoothAt f x} :=
    isOpen_iff_mem_nhds.mpr fun _ hx => (show SmoothAt f _ from hx).eventually
  obtain ⟨δ,hδ,h⟩ := (isCompact_ordered n).exists_thickening_subset_open hopen hf
  let U := Metric.thickening δ (ordered n)
  have hi : ordered n ⊆ U := Metric.self_subset_thickening hδ _
  have ho : IsOpen U := Metric.isOpen_thickening
  let x : U := ⟨_,hi (times_mem (vertex 0))⟩
  have hcv : Convex ℝ U := (convex_ordered n).thickening δ
  have := hcv.contractibleSpace ⟨_,x.property⟩
  have := hcv.locallyPathConnectedSpace
  let f' : C(U,X) := ⟨_, (show SmoothOn f U from h).continuousOn.domRestrict⟩
  obtain ⟨y,hy⟩ := hp.surj (f' x)
  obtain ⟨g,⟨-,hg⟩,-⟩ := hp.covering.existsUnique_continuousMap_lifts f' x y hy
  let F (z) := if hz : z ∈ U then g ⟨z,hz⟩ else y
  have he (z) (hz : z ∈ U) : p (F z) = f z := by
    simpa [F,hz] using! congrFun hg ⟨z,hz⟩
  have hc : ContinuousOn F U := continuousOn_iff_continuous_domRestrict.mpr
    (g.continuous.congr fun z => by simp [F,z.property])
  have hF : SmoothOn F (ordered n) := by
    intro z hz
    obtain ⟨e,hez,hep⟩ := hp.chart (F z)
    have he' (w) (hw : w ∈ U) : e (F w) = f w := (congrFun hep _).trans (he w hw)
    have hm : f z ∈ e.target := (he' z (hi hz)) ▸ e.map_source hez
    refine ((e.symm.regAt hm).comp (hf hz)).congr ?_
    filter_upwards [ho.mem_nhds (hi hz),
      (hc.continuousAt (ho.mem_nhds (hi hz))) (e.open_source.mem_nhds hez)]
      with w hw hw'
    exact (congrArg e.symm (he' w hw).symm).trans (e.left_inv hw')
  exact ⟨ofTimes F hF, smooth_ofTimes ..,
    ContinuousMap.ext fun z => (he _ (hi (times_mem z))).trans (hfs z)⟩

lemma surjective (n : ℕ) :
    Surjective (fun t : smoothSing E _⦋n⦌ =>
      (smoothMap p hp.smoothAt).app.app _ t) := by
  intro s
  obtain ⟨t,ht,h⟩ := hp.lift_simplex s.property
  exact ⟨⟨t,ht⟩,Subtype.ext h⟩

variable {A : Type} [AddCommGroup A]

lemma pull_injective (i : ℤ) : Injective ((smoothPull A p hp.smoothAt).f i) := by
  intro x y h
  cases i with
  | ofNat n =>
    funext s
    obtain ⟨t,rfl⟩ := hp.surjective n s
    exact congrFun h t
  | negSucc => exact Subsingleton.elim ..

/-- Descent under sufficiently many deck maps. -/
lemma exists_pull {i : ℤ} (c : (smoothCochain A E).E i)
    (hd : ∀ x y, p x = p y → ∃ (g : C(E,E)) (hg : ∀ z, SmoothAt g z),
      p ∘ g = p ∧ g x = y ∧ (smoothPull A g hg).f i c = c) :
    ∃ a, (smoothPull A p hp.smoothAt).f i a = c := by
  cases i with
  | negSucc => exact ⟨0, Subsingleton.elim ..⟩
  | ofNat n =>
    choose lift hl using hp.surjective n
    refine ⟨fun s => c (lift s), funext fun t => ?_⟩
    let s := (smoothMap p hp.smoothAt).app.app _ t
    let u := lift s
    change c u = c t
    have h : p ∘ t.val = p ∘ u.val :=
      congrArg (fun s : smoothSing X _⦋n⦌ => ⇑(Subtype.val s)) (hl s).symm
    obtain ⟨g,hg,hgp,hgu,hgc⟩ := hd _ _ (congrFun h (vertex 0))
    have htg : g ∘ t.val = u.val :=
      hp.covering.eq_of_comp_eq (g.continuous.comp t.val.continuous)
        u.val.continuous (by rw [← Function.comp_assoc, hgp, h]) _ hgu
    have he : (smoothMap g hg).app.app _ t = u :=
       Subtype.ext (ContinuousMap.ext (congrFun htg))
    rw [← he]
    exact congrFun hgc t

end IsSmoothCover

/-! ## Snapping affine discrepancies

Suppose upstairs one has families of primitives with affine deck
transformation laws; compare two such systems whose affine laws match
via a coefficient field automorphism. Differential polynomials in
these primitives give forms downstairs; we want their integration
classes to match via that automorphism.

Here we give a recursive construction of cochain witnesses, enabling
descent due to a covariance property. Given already a "bridge" between
closed forms α₀ and α₁ (a cochain C with dC = σIα₀ − Iα₁), and a new pair
a₀,a₁ of primitives, we bridge da₀ α₀ to da₁ α₁ by the cochain

  σI(a₀ α₀) − I(a₁ α₁) − d(a₁(v) C).

Here I is integration, v takes vertex zero; the last summand ensures
that this bilinear construction kills conforming constant discrepancies.
-/

@[expose] noncomputable section

namespace Snap

open Analytic Form

abbrev Pair (X : Type) [TopologicalSpace X] [Plots X] := Form X × Form X

variable (σ : ℂ →+* ℂ)

abbrev postMap (X : Type) [TopologicalSpace X] [Plots X] :=
  SS.post (smoothSing X) σ.toAddMonoidHom

abbrev SC (X : Type) [TopologicalSpace X] [Plots X] := smoothCochain ℂ X

def diff (i : ℤ) : Pair X →+ (SC X).E i where
  toFun a := (postMap σ X).f i (integralCochain i a.1) - integralCochain i a.2
  map_zero' := by simp
  map_add' := by intros; simp only [Prod.fst_add, Prod.snd_add, map_add]; abel

lemma diff_apply (i) (a : Pair X) :
    diff σ i a = (postMap σ X).f i (integralCochain i a.1) - integralCochain i a.2 := rfl

def dPair : Pair X →+ Pair X where
  toFun a := (d a.1, d a.2)
  map_zero' := by simp
  map_add' := by intros; simp

lemma dPair_dPair (a : Pair X) : dPair (dPair a) = 0 := Prod.ext (d_d _) (d_d _)

lemma dPair_mul (a : Pair X) {b} (hb : dPair b = 0) :
    dPair (a * b) = dPair a * b := by
  have h₁ : d b.1 = 0 := congrArg Prod.fst hb
  have h₂ : d b.2 = 0 := congrArg Prod.snd hb
  simp [dPair, d_mul, h₁, h₂]
  rfl

lemma d_diff {i j} (h : i + 1 = j) (a : Pair X) :
    (SC X).d h (diff σ i a) = diff σ j (dPair a) := by
  rw [diff_apply, map_sub, Cx.Hom.comm, d_integralCochain, d_integralCochain]
  rfl

def group (X : Type) [TopologicalSpace X] [Plots X] :
    AddSubgroup (Pair X × ∀ i, (SC X).E i) where
  carrier := {t | dPair t.1 = 0 ∧ ∀ {i j} (h : i+1 = j),
    (SC X).d h (t.2 i) = diff σ j t.1}
  zero_mem' := by simp
  add_mem' := by
    rintro _ _ ⟨ha,ha'⟩ ⟨hb,hb'⟩
    exact ⟨by simp [ha,hb], fun h => by simp [ha',hb']⟩
  neg_mem' := by
    rintro _ ⟨ha,ha'⟩
    exact ⟨by simp [ha], fun h => by simp [ha']⟩

abbrev Bridge (X : Type) [TopologicalSpace X] [Plots X] :=
  ↥(group σ X)

variable {σ}

def forms : Bridge σ X →+ Pair X where
  toFun t := t.val.1
  map_zero' := rfl
  map_add' _ _ := rfl

def wit (i : ℤ) : Bridge σ X →+ (SC X).E i where
  toFun t := t.val.2 i
  map_zero' := rfl
  map_add' _ _ := rfl

lemma d_forms (t : Bridge σ X) : dPair (forms t) = 0 :=
  t.property.1

lemma d_wit (t : Bridge σ X) {i j} (h : i+1 = j) :
    (SC X).d h (wit i t) = diff σ j (forms t) :=
  t.property.2 h

lemma bridge_ext {a b : Bridge σ X} (hf : forms a = forms b)
    (hw : ∀ i, wit i a = wit i b) : a = b :=
  Subtype.ext (Prod.ext hf (funext hw))

def pullPair (p : C(E,X)) (hp : ∀ x, SmoothAt p x) : Pair X →+* Pair E where
  toFun a := (pullGlobal p hp a.1, pullGlobal p hp a.2)
  map_zero' := by simp
  map_one' := by simp
  map_add' := by intros; simp
  map_mul' := by intros; simp

section

variable (p : C(E,X)) (hp : ∀ x, SmoothAt p x)

lemma d_pullPair (a : Pair X) :
    dPair (pullPair p hp a) = pullPair p hp (dPair a) :=
  Prod.ext (d_pull _) (d_pull _)

lemma pull_diff (a : Pair X) (i : ℤ) :
    (smoothPull ℂ p hp).f i (diff σ i a) = diff σ i (pullPair p hp a) := by
  have h (x) : (smoothPull ℂ p hp).f i ((postMap σ X).f i x) =
      (postMap σ E).f i ((smoothPull ℂ p hp).f i x) := by
    cases i
    · rfl
    · exact Subsingleton.elim ..
  rw [diff_apply, map_sub, h, smoothPull_integralCochain, smoothPull_integralCochain]
  rfl

def pullBridge : Bridge σ X →+ Bridge σ E where
  toFun t := ⟨(pullPair p hp (forms t), fun i => (smoothPull ℂ p hp).f i (wit i t)), by
    constructor
    · exact (d_pullPair ..).trans (by rw [d_forms, map_zero])
    · intro i j h
      dsimp only
      rw [Cx.Hom.comm, d_wit, pull_diff]⟩
  map_zero' := by simp; rfl
  map_add' := by
    intros; apply Subtype.ext
    simp; rfl

lemma forms_pullBridge (t : Bridge σ X) :
    forms (pullBridge p hp t) = pullPair p hp (forms t) := rfl

lemma wit_pullBridge (i : ℤ) (t : Bridge σ X) :
    wit i (pullBridge p hp t) = (smoothPull ℂ p hp).f i (wit i t) := rfl

end

lemma integralClass_descent {p : C(E,X)} (hp : IsSmoothCover p)
    (t : Bridge σ E) {a b : Form X} (ha : d a = 0) (hb : d b = 0)
    (he : forms t = pullPair p hp.smoothAt (a,b))
    (hd : ∀ x y, p x = p y → ∃ (g : C(E,E)) (hg : ∀ z, SmoothAt g z),
      p ∘ g = p ∧ g x = y ∧ pullBridge g hg t = t)
    (i : ℤ) :
    (postMap σ X).H i (integralClass i a) = integralClass i b := by
  rw [integralClass, integralClass, Cx.Hom.H_cl _ (cycle_integralCochain _ ha),
    Cx.cl_eq_cl ((cycle_integralCochain _ ha).map _) (cycle_integralCochain _ hb)]
  change (SC X).Bdry (diff σ i (a,b))
  have hw : ∃ c, (smoothPull ℂ p hp.smoothAt).f (i-1) c = wit _ t := by
    apply hp.exists_pull
    intro x y hxy
    obtain ⟨g,hg,hg₁,hg₂,hg₃⟩ := hd x y hxy
    exact ⟨g,hg,hg₁,hg₂,congrArg (wit _) hg₃⟩
  obtain ⟨c,hc⟩ := hw
  refine ⟨c,hp.pull_injective _ ?_⟩
  rw [← Cx.Hom.comm, hc, d_wit, pull_diff, he]

lemma diff_one (σ : ℂ →+* ℂ) (i : ℤ) : diff σ i (1 : Pair X) = 0 := by
  rw [diff_apply, Prod.fst_one, Prod.snd_one, sub_eq_zero]
  by_cases hi : i = 0
  · subst i
    rw [← one_smul ℂ (1 : Form X), integralCochain_const]
    funext s
    exact map_one σ
  · have h : integralCochain i (1 : Form X) = 0 := by
      rw [← hasDeg_one.proj_self, integralCochain_proj, ite_eq_right (Ne.symm hi)]
    rw [h, map_zero]

def unit : Bridge σ X :=
  ⟨(1, fun _ => 0), Prod.ext (by simp [dPair]) (by simp [dPair]),
    by simp [diff_one]⟩

lemma forms_unit : forms (unit : Bridge σ X) = 1 := rfl

lemma pull_unit (p : C(E,X)) (hp : ∀ x, SmoothAt p x) :
    pullBridge p hp (unit : Bridge σ X) = unit :=
  bridge_ext (map_one (pullPair p hp)) (fun i => map_zero ((smoothPull ℂ p hp).f i))

/-- Vertex multiplication (needn't commute with d). -/
def vertexMul : (i : ℤ) → Pair X →+ (SC X).E i →+ (SC X).E i
  | .negSucc _ => 0
  | .ofNat n => Cx.biAdd (fun a c s => a.2.value (s.val (vertex 0)) * c s)
      (by intros; funext; simp only [Prod.snd_add, value_add, add_mul]; rfl)
      (by intros; funext; exact mul_add _ _ _)

lemma pull_vertexMul (p : C(E,X)) (hp : ∀ x, SmoothAt p x) (i : ℤ)
    (a : Pair X) (c : (SC X).E i) :
    (smoothPull ℂ p hp).f i (vertexMul i a c) =
      vertexMul i (pullPair p hp a) ((smoothPull ℂ p hp).f i c) := by
  cases i with
  | negSucc => exact Subsingleton.elim ..
  | ofNat n =>
    funext s
    change a.2.value (p (s.val (vertex 0))) * _ =
      (pullGlobal p hp a.2).value _ * _
    erw [pullGlobal, Form.value_pull _ (by trivial)]
    rfl

/-- One step of bridging. -/
def attachRaw (a : Pair X) (t : Bridge σ X) : Bridge σ X :=
  ⟨(dPair a * forms t, fun i =>
      diff σ i (a * forms t) -
      (SC X).d (sub_add_cancel i 1) (vertexMul _ a (wit _ t))), by
    constructor
    · dsimp only
      rw [dPair_mul _ (d_forms t), dPair_dPair, zero_mul]
    · intro i j h
      dsimp only
      rw [map_sub, Cx.d_d, sub_zero, d_diff, dPair_mul _ (d_forms t)]⟩

lemma forms_attachRaw (a : Pair X) (t : Bridge σ X) :
    forms (attachRaw a t) = dPair a * forms t := rfl

lemma wit_attachRaw (i : ℤ) (a : Pair X) (t : Bridge σ X) :
    wit i (attachRaw a t) =
      diff σ i (a * forms t) -
      (SC X).d (sub_add_cancel i 1) (vertexMul _ a (wit _ t)) := rfl

variable (σ)

def attach : Pair X →+ AddMonoid.End (Bridge σ X) :=
  Cx.biAdd attachRaw
    (by
      intros
      apply bridge_ext
      · simp [forms_attachRaw, add_mul]
      · intro i; simp [wit_attachRaw, add_mul]; abel)
    (by
      intros
      apply bridge_ext
      · simp [forms_attachRaw, mul_add]
      · intro i; simp [wit_attachRaw, mul_add]; abel)

lemma forms_attach (a : Pair X) (t : Bridge σ X) :
    forms (attach σ a t) = dPair a * forms t := rfl

lemma pull_attach (p : C(E,X)) (hp : ∀ x, SmoothAt p x) (a : Pair X) (t : Bridge σ X) :
    pullBridge p hp (attach σ a t) =
      attach σ (pullPair p hp a) (pullBridge p hp t) := by
  change pullBridge p hp (attachRaw a t) = attachRaw _ _
  apply bridge_ext
  · simp [forms_pullBridge, forms_attachRaw, d_pullPair]
  · intro i
    simp only [wit_pullBridge, wit_attachRaw, forms_pullBridge, map_sub, pull_diff, map_mul]
    rw [← Cx.Hom.comm, pull_vertexMul]

def discrepancy (c : ℂ) : Pair X :=
  (algebraMap ℂ _ c, algebraMap ℂ _ (σ c))

lemma vertexMul_discrepancy (c : ℂ) (i : ℤ) (x : (SC X).E i) :
    vertexMul i (discrepancy σ c) x = σ c • x := by
  cases i with
  | negSucc => exact Subsingleton.elim ..
  | ofNat n =>
    funext s
    change (algebraMap ℂ (Form X) (σ c)).value _ * _ = _
    rw [value_algebraMap _ (by trivial)]
    rfl

lemma diff_discrepancy_mul (c : ℂ) (a : Pair X) (i : ℤ) :
    diff σ i (discrepancy σ c * a) = σ c • diff σ i a := by
  rw [diff_apply, diff_apply, Prod.fst_mul, Prod.snd_mul, discrepancy]
  dsimp only
  rw [← Algebra.smul_def, ← Algebra.smul_def, map_smul, map_smul (integralCochain i), smul_sub]
  congr 1
  cases i with
  | negSucc => exact Subsingleton.elim ..
  | ofNat n =>
    funext s
    exact map_mul σ c _

lemma attach_discrepancy (c : ℂ) :
    attach σ (discrepancy σ c : Pair X) = 0 := by
  apply AddMonoidHom.ext
  intro t
  change attachRaw _ t = 0
  apply bridge_ext
  · rw [forms_attachRaw, map_zero]
    have : dPair (discrepancy σ c : Pair X) = 0 := by simp [dPair, discrepancy]
    rw [this, zero_mul]
  · intro i
    rw [wit_attachRaw, diff_discrepancy_mul, vertexMul_discrepancy,
      Cx.d_smul, d_wit, sub_self, map_zero]

end Snap
end

end OAI.NumberTheory.Transcendence.Betti
