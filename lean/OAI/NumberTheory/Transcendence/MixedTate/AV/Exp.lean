module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Analytic
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Translate
public import Mathlib.Topology.Covering.Quotient
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Exponential theory

`AGp.ExpTheory`: assembly input for analytification and exponential.
Exponential uniformizes the identity component; uniqueness via
one-parameter groups; basic analytification facts for algebraic groups.
No smoothness assumption needed on individual fibers thanks to
Cartier (char zero).

Exponential lattice API in the next file.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Topology Filter

namespace OAI.NumberTheory.Transcendence.AGp

open Analytic

class ExpTheory : Prop where
  /-- Exponential. -/
  isExp {S : Scheme} (G : AGp S) (s : S.pt ℂ) : IsExp (G.exp s)
  /-- Uniqueness. -/
  line {S : Scheme} {G : AGp S} {s : S.pt ℂ} {f : ℂ →+ G.pt s} {v : G.Lie s}
    (h : IsLine f v) (z : ℂ) : f z = G.exp s (z • v)
  /-- Local biholomorphism. -/
  exp_chart {S : Scheme} {G : AGp S} {s : S.pt ℂ} (v : G.Lie s) :
    ∃ e : Chart (G.Lie s) (G.pt s), v ∈ e.source ∧ (⇑e : _ → _) = G.exp s
  /-- Differential after translation. -/
  deriv_add_exp {S : Scheme} {G : AGp S} {s : S.pt ℂ}
    (x : G.pt s) (f : G.alg.X.Raw) (hf : G.alg.X.RegAt x.val.support f) :
    HasFDerivAt (fun v => (x + G.exp s v).val.eval f)
      (derivRaw x f).toContinuousLinearMap 0
  cartier {k : Type} [Field k] [CharZero k] (G : AGp (Sp k)) : Smooth G.alg.π
  pt_ext {k : Type} [Field k] {G H : AGp (Sp k)} {f g : G ⟶ H}
    (s : (Sp k).pt ℂ) (h : ∀ x, f.pt s x = g.pt s x) : f = g
  connected {S : Scheme} {G : AGp S} (h : GeometricallyConnected G.alg.π) (s : S.pt ℂ) :
    ConnectedSpace (G.pt s)
  compact {S : Scheme} {G : AGp S} (h : IsProjective G.alg.π) (s : S.pt ℂ) :
    CompactSpace (G.pt s)

variable {S T : Scheme.{0}} {G H : AGp S} {s : S.pt ℂ}

variable {G' : AGp T} {t : T.pt ℂ} {u : S ⟶ T}

open scoped ComplexConjugate

@[fun_prop] lemma continuous_map_conj {s' : S.pt ℂ} (e : s.map conj = s') :
    Continuous (G.map conj e) := by
  apply isEmbedding_val.continuous_iff.mpr
  simp only [Function.comp_def, val_map]
  rw [continuous_iff_continuousAt]
  intro x
  rw [Scheme.pt.continuousAt_iff]
  simp only [Scheme.pt.support_map, Scheme.pt.eval_map]
  exact ⟨(Scheme.pt.continuous_support.comp continuous_val).continuousAt, fun _ hf =>
    Complex.continuous_conj.continuousAt.comp
      (((Scheme.pt.regAt_eval (k := .hol) hf).comp (regAt_val x)).continuousAt)⟩

namespace IsLine

variable {p : ℂ →+ G.pt s} {v : G.Lie s}

lemma pt (h : IsLine p v) (f : G ⟶ H) :
    IsLine ((f.pt s).comp p) (f.d s v) where
  cont := (continuous_pt f s).continuousAt.comp h.cont
  deriv a ha := by
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, ← alg_val, Scheme.pt.eval_pt, d_raw]
    apply h.deriv
    apply Scheme.RegAt.map
    rwa [← Scheme.pt.support_pt, alg_val, map_zero]

lemma cart (h : IsLine p v) (a : Cart u G G') (e : u.pt s = t) :
    IsLine ((a.pt e).toAddMonoidHom.comp p) (a.d e v) where
  cont := (a.continuous_pt e).continuousAt.comp h.cont
  deriv f hf := by
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom,
      Cart.pt_val, Scheme.pt.eval_pt, Cart.d_raw]
    apply h.deriv
    apply Scheme.RegAt.map
    rwa [← Scheme.pt.support_pt, a.alg_zero e]

lemma map_conj (h : IsLine p v) {s' : S.pt ℂ} (e : s.map conj = s') :
    IsLine ((G.map conj e).comp (p.comp (conj : ℂ →+* ℂ).toAddMonoidHom)) (G.lieMap conj e v) where
  cont := (continuous_map_conj e).continuousAt.comp
    ((show ContinuousAt p (conj 0) from by simpa using h.cont).comp
      Complex.continuous_conj.continuousAt)
  deriv f hf := by
    rw [← show G.map conj e 0 = 0 from map_zero _, val_map, Scheme.pt.support_map] at hf
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, val_map, Scheme.pt.eval_map, lieMap_raw]
    simpa only [map_zero] using! (h.deriv f hf).conj_conj

end IsLine

variable [ExpTheory]

/-! ### Naturality -/

export ExpTheory (exp_chart)

lemma exp_isExp (G : AGp S) (s : S.pt ℂ) : IsExp (G.exp s) :=
  ExpTheory.isExp G s

lemma IsLine.exp {p : ℂ →+ G.pt s} {v : G.Lie s} (h : IsLine p v) :
    G.exp s v = p 1 := by
  rw [ExpTheory.line h, one_smul]

lemma IsExp.eq {e : G.Lie s →+ G.pt s} (h : IsExp e) :
    e = G.exp s := by
  ext1 v
  rw [(h v).exp]
  change e v = e ((1 : ℂ) • v)
  rw [one_smul]

@[simp] lemma pt_exp (f : G ⟶ H) (v : G.Lie s) :
    f.pt s (G.exp s v) = H.exp s (f.d s v) := by
  rw [((exp_isExp G s v).pt f).exp]
  change _ = f.pt s (G.exp s ((1 : ℂ) • v))
  rw [one_smul]

@[simp] lemma Cart.pt_exp (a : Cart u G G') (e : u.pt s = t) (v : G.Lie s) :
    a.pt e (G.exp s v) = G'.exp t (a.d e v) := by
  rw [((exp_isExp G s v).cart a e).exp]
  change _ = a.pt e (G.exp s ((1 : ℂ) • v))
  rw [one_smul]

@[simp] lemma Cart.symm_pt_exp (a : Cart u G G') (e : u.pt s = t) (v : G'.Lie t) :
    (a.pt e).symm (G'.exp t v) = G.exp s ((a.d e).symm v) := by
  apply (a.pt e).injective
  simp

@[simp] lemma map_conj_exp {s' : S.pt ℂ} (e : s.map conj = s') (v : G.Lie s) :
    G.map conj e (G.exp s v) = G.exp s' (G.lieMap conj e v) := by
  rw [((exp_isExp G s v).map_conj e).exp]
  change _ = G.map conj e (G.exp s (conj (1 : ℂ) • v))
  rw [map_one, one_smul]

@[simp] lemma exp_pairLie (v : G.Lie s) (w : H.Lie s) :
    (G.prod H).exp s (pairLie v w) = pairPt (G.exp s v) (H.exp s w) := by
  apply prod_pt_ext <;> simp

/-! ### Biholomorphic charts -/

variable {k : Reg} {M : Type*} [TopologicalSpace M] [Plots M]

@[fun_prop] lemma regAt_exp (v : G.Lie s) : RegAt k (G.exp s) v := by
  obtain ⟨e, he, h⟩ := exp_chart v
  rw [← h]
  exact (e.regAt he).of_holAt

@[fun_prop] lemma continuous_exp (G : AGp S) (s : S.pt ℂ) : Continuous (G.exp s) :=
  continuous_iff_continuousAt.mpr fun v => (regAt_exp (k := .hol) v).continuousAt

lemma regAt_exp_comp_iff {f : M → G.Lie s} {x : M} (hc : ContinuousAt f x) :
    RegAt k (fun y => G.exp s (f y)) x ↔ RegAt k f x := by
  obtain ⟨e, he, h⟩ := exp_chart (f x)
  rw [← h]
  exact e.regAt_postcomp_iff (Reg.le_hol k)
    (hc.tendsto.eventually (e.open_source.eventually_mem he))

lemma regAt_comp_exp_iff {f : G.pt s → M} {v : G.Lie s} :
    RegAt k (fun w => f (G.exp s w)) v ↔ RegAt k f (G.exp s v) := by
  obtain ⟨e, he, h⟩ := exp_chart v
  rw [← h]
  exact e.regAt_comp_iff (Reg.le_hol k) he

omit [ExpTheory] in
def addChart (x : G.pt s) : Chart (G.pt s) (G.pt s) where
  toOpenPartialHomeomorph := (Homeomorph.addLeft x).toOpenPartialHomeomorph
  regOn _ _ := regAt_const.add regAt_id
  regOn_symm _ _ := regAt_const.add regAt_id

lemma add_exp_chart (x : G.pt s) (v : G.Lie s) :
    ∃ e : Chart (G.Lie s) (G.pt s), v ∈ e.source ∧ ⇑e = fun w => x + G.exp s w := by
  obtain ⟨e,he,h⟩ := exp_chart v
  refine ⟨e.trans (addChart x), ⟨he, Set.mem_univ _⟩, ?_⟩
  rw [← h]
  rfl

lemma regAt_comp_add_exp_iff {f : G.pt s → M} {x : G.pt s} :
    RegAt k (fun w => f (x + G.exp s w)) 0 ↔ RegAt k f x := by
  obtain ⟨e,he,h⟩ := add_exp_chart x 0
  simpa only [h, Function.comp_def, map_zero, add_zero] using
    e.regAt_comp_iff (g := f) (Reg.le_hol k) he

lemma analyticAt_add_exp (x : G.pt s) (v : G.Lie s) (f : G.alg.X.Raw)
    (hf : G.alg.X.RegAt (x + G.exp s v).val.support f) :
    AnalyticAt ℂ (fun w => (x + G.exp s w).val.eval f) v :=
  ((Scheme.pt.regAt_eval hf).comp (f := fun w => (x + G.exp s w).val)
    ((regAt_val _).comp (f := fun w => x + G.exp s w) (regAt_const.add (regAt_exp v)))).analyticAt

lemma analyticAt_exp (v : G.Lie s) (f : G.alg.X.Raw)
    (hf : G.alg.X.RegAt (G.exp s v).val.support f) :
    AnalyticAt ℂ (fun w => (G.exp s w).val.eval f) v := by
  simpa using analyticAt_add_exp 0 v f (by simpa using hf)

lemma hasFDerivAt_add_exp (x : G.pt s) (v : G.Lie s) (f : G.alg.X.Raw)
    (hf : G.alg.X.RegAt (x + G.exp s v).val.support f) :
    HasFDerivAt (fun w => (x + G.exp s w).val.eval f)
      (derivRaw (x + G.exp s v) f).toContinuousLinearMap v := by
  have h := ExpTheory.deriv_add_exp _ f hf
  rw [← sub_self v] at h
  simpa only [Function.comp_def, id_eq, map_sub, add_assoc, add_sub_cancel,
    ContinuousLinearMap.comp_id] using
      h.comp (f := fun w => w - v) v ((hasFDerivAt_id v).sub_const v)

lemma hasFDerivAt_exp (v : G.Lie s) (f : G.alg.X.Raw)
    (hf : G.alg.X.RegAt (G.exp s v).val.support f) :
    HasFDerivAt (fun w => (G.exp s w).val.eval f)
      (derivRaw (G.exp s v) f).toContinuousLinearMap v := by
  simpa using hasFDerivAt_add_exp 0 v f (by simpa using hf)

lemma hasDerivAt_add_exp (x : G.pt s)
    {p : ℂ → G.Lie s} {z : ℂ} {v : G.Lie s} (hp : HasDerivAt p v z)
    (f : G.alg.X.Raw) (hf : G.alg.X.RegAt (x + G.exp s (p z)).val.support f) :
    HasDerivAt (fun y => (x + G.exp s (p y)).val.eval f)
      ((translate (x + G.exp s (p z)) v).raw f) z :=
  (hasFDerivAt_add_exp x _ f hf).comp_hasDerivAt z hp

lemma hasDerivAt_add_exp_real (x : G.pt s)
    {p : ℝ → G.Lie s} {z : ℝ} {v : G.Lie s} (hp : HasDerivAt p v z)
    (f : G.alg.X.Raw) (hf : G.alg.X.RegAt (x + G.exp s (p z)).val.support f) :
    HasDerivAt (fun y => (x + G.exp s (p y)).val.eval f)
      ((translate (x + G.exp s (p z)) v).raw f) z :=
  ((hasFDerivAt_add_exp x _ f hf).restrictScalars ℝ).comp_hasDerivAt z hp

/-! ### Topology -/

variable (G s)

lemma isLocalHomeomorph_exp : IsLocalHomeomorph (G.exp s) := by
  apply IsLocalHomeomorph.mk
  intro v
  obtain ⟨e, he, h⟩ := exp_chart v
  exact ⟨e.toOpenPartialHomeomorph, he, fun _ _ => congrFun h.symm _⟩

lemma isOpenMap_exp : IsOpenMap (G.exp s) :=
  (isLocalHomeomorph_exp G s).isOpenMap

lemma isDiscrete_lattice : _root_.IsDiscrete (G.lattice s : Set (G.Lie s)) :=
  (isLocalHomeomorph_exp G s).isLocalHomeomorphOn.isDiscrete_of_image
    ((Set.finite_singleton 0).isDiscrete.mono <| Set.image_subset_iff.mpr fun _ => (mem_lattice.mp ·))

instance : DiscreteTopology (G.lattice s) :=
  (isDiscrete_lattice G s).to_subtype

lemma isClosed_lattice : IsClosed (G.lattice s : Set (G.Lie s)) :=
  isClosed_singleton.preimage (continuous_exp G s)

lemma isClopen_range_exp : IsClopen (Set.range (G.exp s)) :=
  ⟨AddSubgroup.isClosed_of_isOpen (G.exp s).range
    (isOpenMap_exp G s).isOpen_range, (isOpenMap_exp G s).isOpen_range⟩

lemma range_exp : Set.range (G.exp s) = connectedComponent 0 := by
  have hm : 0 ∈ Set.range (G.exp s) := ⟨0, map_zero _⟩
  exact Set.Subset.antisymm
    ((isPreconnected_range (continuous_exp G s)).subset_connectedComponent hm)
    ((isClopen_range_exp G s).connectedComponent_subset hm)

lemma surjective_exp [PreconnectedSpace (G.pt s)] : Function.Surjective (G.exp s) :=
  Set.range_eq_univ.mp <| (isClopen_range_exp G s).eq_univ (Set.range_nonempty _)

lemma isQuotientMap_exp [PreconnectedSpace (G.pt s)] : IsQuotientMap (G.exp s) :=
  (isOpenMap_exp G s).isQuotientMap (continuous_exp G s) (surjective_exp G s)

lemma isAddQuotientCoveringMap_exp [PreconnectedSpace (G.pt s)] :
    IsAddQuotientCoveringMap (G.exp s) (G.exp s).ker :=
  (isQuotientMap_exp G s).isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom
    (isDiscrete_lattice G s)

lemma isCoveringMap_exp [PreconnectedSpace (G.pt s)] : IsCoveringMap (G.exp s) :=
  (isAddQuotientCoveringMap_exp G s).isCoveringMap

variable {G s}

lemma Good.connected (h : G.Good) (s : S.pt ℂ) : ConnectedSpace (G.pt s) :=
  ExpTheory.connected h.geo s

lemma Good.exp_surjective (h : G.Good) (s : S.pt ℂ) : Function.Surjective (G.exp s) :=
  have := h.connected s
  surjective_exp G s

lemma Good.covering (h : G.Good) (s : S.pt ℂ) : IsCoveringMap (G.exp s) :=
  have := h.connected s
  isCoveringMap_exp G s

lemma AbVar.compact (h : G.AbVar) (s : S.pt ℂ) : CompactSpace (G.pt s) :=
  ExpTheory.compact h.projective s

/-! ### Faithfulness of Lie -/

variable {K : Type} [Field K] {A B : AGp (Sp K)}

lemma d_injective_of_connected (q : (Sp K).pt ℂ) [PreconnectedSpace (A.pt q)] :
    Function.Injective (fun f : A ⟶ B => f.d q) := by
  intro f g h
  apply ExpTheory.pt_ext q
  intro x
  obtain ⟨v,rfl⟩ := surjective_exp A q x
  dsimp only at h
  rw [pt_exp, pt_exp, h]

lemma Good.d_injective (h : A.Good) (q : (Sp K).pt ℂ) :
    Function.Injective (fun f : A ⟶ B => f.d q) :=
  have := h.connected q
  d_injective_of_connected q

lemma Good.d_injective' (h : A.Good) (q : (Sp K).pt ℂ)
    {R : Type} [CommRing R] [IsLocalRing R] (r : (Sp K).pt R) :
    Function.Injective (fun f : A ⟶ B => f.d r) := by
  intro f g e
  have h₀ : f.d (Sp.pt (.id K)) = g.d _ :=
    (d_eq_iff_lieMap r.toRingHom (by simp) f g).mp e
  exact h.d_injective q ((d_eq_iff_lieMap q.toRingHom (by simp) f g).mpr h₀)

lemma Good.dEnd_injective (h : A.Good) (q : (Sp K).pt ℂ) :
    Function.Injective (A.dEnd q) :=
  h.d_injective q

lemma Good.torsionFree (h : A.Good) (q : (Sp K).pt ℂ) (B : AGp (Sp K)) :
    Module.IsTorsionFree ℤ (A ⟶ B) :=
  have : Module.IsTorsionFree ℤ (A.Lie q →ₗ[ℂ] B.Lie q) := .trans ℂ
  Function.Injective.moduleIsTorsionFree (dHom A B q) (h.d_injective q) (fun _ _ => map_zsmul _ _ _)

end OAI.NumberTheory.Transcendence.AGp
