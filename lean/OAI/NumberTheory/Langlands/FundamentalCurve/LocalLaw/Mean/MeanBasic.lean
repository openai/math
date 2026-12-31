module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Mean
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Tactic.Ring
import Mathlib.Topology.UrysohnsLemma

/-!
# Basic properties of mean values on compact spaces
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Mean

open Set Filter Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

lemma Full.strictMono {m : Mean X} (hm : m.Full) {f g : X → ℝ}
    (cf : Continuous f) (cg : Continuous g) (h : ∀ x, f x ≤ g x)
    (h' : ∃ x, f x < g x) : m.expect f < m.expect g := by
  obtain ⟨x, hx⟩ := h'
  rw [← sub_pos, ← expect_sub]
  exact hm _ (cg.sub cf) (fun x => sub_nonneg.mpr (h x)) ⟨x, sub_pos.mpr hx⟩

lemma Full.eq_zero {m : Mean X} (hm : m.Full) {f : X → ℝ}
    (cf : Continuous f) (h : ∀ x, 0 ≤ f x) (h' : m.expect f ≤ 0) (x) : f x = 0 :=
  le_antisymm (le_of_not_gt fun hx => h'.not_gt (hm _ cf h ⟨x, hx⟩)) (h x)

def point (x : X) : Mean X where
  onC f := f x
  addC _ _ := rfl
  smulC _ _ := rfl
  constC _ := rfl
  nonnegC _ h := h x

lemma expect_point (x : X) {f : X → ℝ} (cf : Continuous f) :
    (point x).expect f = f x :=
  expect_coe (point x) ⟨f, cf⟩

instance [Nonempty X] : Nonempty (Mean X) := Nonempty.map point inferInstance

def map (m : Mean X) (f : X → Y) (cf : Continuous f) : Mean Y where
  onC g := m.expect (fun x => g (f x))
  addC _ _ := m.expect_add ..
  smulC _ _ := m.expect_const_mul ..
  constC _ := m.expect_const _
  nonnegC g h := m.nonneg (g.continuous.comp cf) (fun _ => h _)

lemma expect_map (m : Mean X) (f : X → Y) (cf : Continuous f)
    {g : Y → ℝ} (cg : Continuous g) :
    (m.map f cf).expect g = m.expect (fun x => g (f x)) :=
  expect_coe (m.map f cf) ⟨g, cg⟩

lemma Full.map {m : Mean X} (hm : m.Full) (f : X → Y) (cf : Continuous f)
    (hf : Function.Surjective f) : (m.map f cf).Full := by
  rintro g cg hg ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := hf y
  rw [expect_map _ _ _ cg]
  exact hm _ (cg.comp cf) (fun _ => hg _) ⟨x, hy⟩

lemma map_map (m : Mean X) (f : X → Y) (g : Y → Z) (cf : Continuous f)
    (cg : Continuous g) :
    (m.map f cf).map g cg = m.map (g ∘ f) (cg.comp cf) :=
  ext fun _ ch => (expect_map _ _ _ ch).trans
    ((expect_map _ _ _ (ch.comp cg)).trans (expect_map _ _ _ ch).symm)

def mix (m n : Mean X) (t : ℝ) (ht : t ∈ Icc 0 1) : Mean X where
  onC f := (1-t) * m.onC f + t * n.onC f
  addC _ _ := by rw [m.addC, n.addC]; ring
  smulC _ _ := by rw [m.smulC, n.smulC]; ring
  constC _ := by rw [m.constC, n.constC]; ring
  nonnegC f h := add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (m.nonnegC f h))
    (mul_nonneg ht.1 (n.nonnegC f h))

lemma expect_mix (m n : Mean X) (t : ℝ) (ht : t ∈ Icc 0 1) (f : X → ℝ) :
    (m.mix n t ht).expect f = (1-t) * m.expect f + t * n.expect f := rfl

lemma onC_embedding : IsEmbedding (@onC X _) := ⟨⟨rfl⟩, onC_injective⟩

instance : T2Space (Mean X) := onC_embedding.t2Space

lemma continuous_expect (f : X → ℝ) : Continuous (fun m : Mean X => m.expect f) :=
  (continuous_apply (toContinuous f)).comp onC_embedding.continuous

lemma continuous_of_expect {F : Y → Mean X}
    (h : ∀ f, Continuous f → Continuous fun y => (F y).expect f) : Continuous F :=
  onC_embedding.continuous_iff.mpr (continuous_pi fun f => by
    simpa only [Function.comp_apply, expect_coe] using h f f.continuous)

lemma continuous_point : Continuous (@point X _) :=
  continuous_of_expect fun _ cf => cf.congr (fun x => (expect_point x cf).symm)

variable [CompactSpace X]

lemma norm_onC_le (m : Mean X) (f : C(X, ℝ)) : ‖m.onC f‖ ≤ ‖f‖ := by
  rw [← expect_coe]
  exact m.abs_le f.continuous f.norm_coe_le_norm

instance : CompactSpace (Mean X) := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.mpr fun u _ => ?_⟩
  have ex (f : C(X, ℝ)) : ∃ x, Tendsto (fun m : Mean X => m.onC f) u (𝓝 x) := by
    obtain ⟨x, _, hx⟩ := (isCompact_closedBall (0 : ℝ) ‖f‖).ultrafilter_le_nhds
      (u.map (fun m => m.onC f))
      (le_principal_iff.mpr <| mem_map.mpr <| univ_mem' (by
        intro m
        simpa only [mem_preimage, Metric.mem_closedBall, dist_zero_right] using m.norm_onC_le f))
    exact ⟨x, hx⟩
  choose F h using ex
  let m : Mean X :=
    { onC := F
      addC := fun f g => tendsto_nhds_unique_of_eventuallyEq (h _) ((h f).add (h g))
        (.of_forall fun m => m.addC ..)
      smulC := fun a f => tendsto_nhds_unique_of_eventuallyEq (h _) ((h f).const_mul a)
        (.of_forall fun m => m.smulC ..)
      constC := fun _ => tendsto_nhds_unique_of_eventuallyEq (h _) tendsto_const_nhds
        (.of_forall fun m => m.constC _)
      nonnegC := fun f hf => ge_of_tendsto (h f) (.of_forall fun m => m.nonnegC f hf) }
  exact ⟨m, trivial, tendsto_id'.mp <| onC_embedding.tendsto_nhds_iff.mpr
    (tendsto_pi_nhds.mpr h)⟩

omit [CompactSpace X] in
lemma subC (m : Mean X) (f g : C(X, ℝ)) : m.onC (f - g) = m.onC f - m.onC g :=
  map_sub m.linearC f g

lemma tendsto_onC {ι : Type*} {l : Filter ι} {m : ι → Mean X} {n : Mean X}
    {f : ι → C(X, ℝ)} {g : C(X, ℝ)}
    (hm : Tendsto m l (𝓝 n)) (hf : Tendsto f l (𝓝 g)) :
    Tendsto (fun i => (m i).onC (f i)) l (𝓝 (n.onC g)) := by
  have h : Tendsto (fun i => (m i).onC (f i) - (m i).onC g) l (𝓝 0) := by
    apply squeeze_zero_norm (a := fun i => ‖f i - g‖)
    · intro i; rw [← subC]; exact norm_onC_le ..
    · exact tendsto_iff_norm_sub_tendsto_zero.mp hf
  have k : Tendsto (fun i => (m i).onC g) l (𝓝 (n.onC g)) :=
    ((continuous_apply g).comp onC_embedding.continuous).continuousAt.tendsto.comp hm
  simpa only [zero_add, sub_add_cancel] using h.add k

lemma continuous_expect₂ {m : Y → Mean X} {f : Y → X → ℝ}
    (hm : Continuous m) (hf : Continuous (Function.uncurry f)) :
    Continuous fun y => (m y).expect (f y) := by
  let g := ContinuousMap.curry ⟨_, hf⟩
  have : Continuous fun y => (m y).onC (g y) :=
    continuous_iff_continuousAt.mpr fun _ => tendsto_onC hm.continuousAt g.continuous.continuousAt
  exact this.congr fun y => ((m y).expect_coe (g y)).symm

lemma continuous_mean (m : Mean X) {f : Y → X → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous fun y => m.expect (f y) :=
  continuous_expect₂ continuous_const hf

/-- Simultaneously make a cone of functions have nonnegative mean, provided
each is nonnegative somewhere. Only the continuous members are promised. -/
lemma feasible (P : (X → ℝ) → Prop) (zero : P 0)
    (add : ∀ f g, P f → P g → P (f + g))
    (smul : ∀ (a : ℝ) f, 0 ≤ a → P f → P (a • f))
    (feas : ∀ f, P f → ∃ x, 0 ≤ f x) :
    ∃ m : Mean X, ∀ f, Continuous f → P f → 0 ≤ m.expect f := by
  obtain ⟨p, -⟩ := feas _ zero
  let D : Submodule ℝ C(X, ℝ) :=
    { carrier := {f | ∀ x, f x = f p}
      zero_mem' := fun _ => rfl
      add_mem' := fun hf hg x => congrArg₂ (· + ·) (hf x) (hg x)
      smul_mem' := fun a _ hf x => congrArg (a * ·) (hf x) }
  let F : C(X, ℝ) →ₗ.[ℝ] ℝ :=
    ⟨D, { toFun := fun f => f.val p, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }⟩
  let c (a : ℝ) : F.domain := ⟨ContinuousMap.const _ a, fun _ => rfl⟩
  let S : PointedCone ℝ C(X, ℝ) :=
    { carrier := {f | ∃ g, P g ∧ ∀ x, g x ≤ f x}
      zero_mem' := ⟨0, zero, fun _ => le_rfl⟩
      add_mem' := by
        rintro _ _ ⟨_, hf, hf'⟩ ⟨_, hg, hg'⟩
        exact ⟨_, add _ _ hf hg, fun x => add_le_add (hf' x) (hg' x)⟩
      smul_mem' := by
        rintro a _ ⟨_, hf, hf'⟩
        exact ⟨_, smul a.val _ a.property hf,
          fun x => mul_le_mul_of_nonneg_left (hf' x) a.property⟩ }
  obtain ⟨G, e, pos⟩ := riesz_extension S F
    (by
      rintro ⟨f, hf⟩ ⟨_, hg, hg'⟩
      obtain ⟨x, hx⟩ := feas _ hg
      exact hx.trans ((hg' x).trans_eq (hf x)))
    (fun f => ⟨c ‖f‖, 0, zero, fun x =>
      neg_le_iff_add_nonneg'.mp (_root_.abs_le.mp (f.norm_coe_le_norm x)).1⟩)
  let m : Mean X :=
    { onC := G, addC := map_add G, smulC := map_smul G, constC := fun a => e (c a)
      nonnegC := fun f hf => pos f ⟨0, zero, hf⟩ }
  exact ⟨m, fun f cf hf => (pos ⟨f, cf⟩ ⟨_, hf, fun _ => le_rfl⟩).trans_eq
    (m.expect_coe ⟨f, cf⟩).symm⟩

lemma exists_ge (m : Mean X) {f : X → ℝ} (cf : Continuous f) :
    ∃ x, m.expect f ≤ f x := by
  have := m.nonempty
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty cf.continuousOn
  exact ⟨x, m.le cf fun _ => hx trivial⟩

/-- Lift a mean through a continuous map `π`, assuming values are
no higher than the maximum over the image of `π`. -/
lemma lift (m : Mean Y) (π : X → Y) (cπ : Continuous π)
    (h : ∀ f, Continuous f → ∃ x, m.expect f ≤ f (π x)) :
    ∃ n : Mean X, n.map π cπ = m := by
  let P (g : X → ℝ) := ∃ f, Continuous f ∧ 0 ≤ m.expect f ∧ g = f ∘ π
  obtain ⟨n, hn⟩ := feasible P
    ⟨fun _ => 0, continuous_const, by simp, rfl⟩
    (by
      rintro _ _ ⟨_, cf, hf, rfl⟩ ⟨_, cg, hg, rfl⟩
      exact ⟨_, cf.add cg, (m.expect_add ..).symm ▸ add_nonneg hf hg, rfl⟩)
    (by
      rintro a _ ha ⟨f, cf, hf, rfl⟩
      exact ⟨_, continuous_const.mul cf, (m.expect_const_mul a f).symm ▸ mul_nonneg ha hf, rfl⟩)
    (by
      rintro _ ⟨_, cf, hf, rfl⟩
      obtain ⟨x, hx⟩ := h _ cf; exact ⟨x, hf.trans hx⟩)
  have le (f : Y → ℝ) (cf : Continuous f) : m.expect f ≤ n.expect (f ∘ π) := by
    have t : Continuous fun y => f y - m.expect f := cf.sub (continuous_const (y := m.expect f))
    have a := hn _ (t.comp cπ) ⟨_, t, by simp [expect_sub], rfl⟩
    unfold Function.comp
    rwa [Function.comp_def, expect_sub, expect_const, sub_nonneg] at a
  refine ⟨n, ext fun f cf => (expect_map _ _ _ cf).trans (le_antisymm ?_ (le f cf))⟩
  simpa only [Function.comp_def, expect_neg, neg_le_neg_iff] using le (fun y => -f y) cf.neg

omit [CompactSpace X] in
lemma simultaneous {ι : Type*} [Nonempty ι] [CompactSpace Y] (P : ι → Y → Prop)
    (closed : ∀ i, IsClosed {y | P i y})
    (exists' : ∀ i, ∃ y, P i y)
    (joint : ∀ i j, ∃ k, ∀ y, P k y → P i y ∧ P j y) :
    ∃ y, ∀ i, P i y := by
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun i => {y | P i y})
    (fun i j => by
      obtain ⟨k, hk⟩ := joint i j
      exact ⟨k, fun _ h => (hk _ h).1, fun _ h => (hk _ h).2⟩)
    exists' (fun i => (closed i).isCompact) closed
  exact ⟨y, mem_iInter.mp hy⟩

/-- The support: zero locus of every nonnegative continuous
function of zero mean. -/
def support (m : Mean X) : Set X :=
  {x | ∀ f, Continuous f → (∀ x, 0 ≤ f x) → m.expect f = 0 → f x = 0}

omit [CompactSpace X] in
lemma isClosed_support (m : Mean X) : IsClosed m.support := by
  simp only [support, ofPred_forall]
  exact isClosed_iInter fun f => isClosed_iInter fun cf =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq cf continuous_const

lemma exists_support_ge (m : Mean X) {f : X → ℝ} (cf : Continuous f) :
    ∃ x ∈ m.support, m.expect f ≤ f x := by
  let I := {g // Continuous g ∧ (∀ x, 0 ≤ g x) ∧ m.expect g = 0}
  let z : I := ⟨_, continuous_const, fun _ => le_rfl, m.expect_const 0⟩
  have : Nonempty I := ⟨z⟩
  obtain ⟨x, hx⟩ := simultaneous (fun (i : I) x => m.expect f ≤ f x - i.val x)
    (fun i => isClosed_le continuous_const (cf.sub i.property.1))
    (fun ⟨g,cg,_,hg⟩ => by
      change ∃ y, m.expect f ≤ f y - g y
      rw [← sub_zero (m.expect f), ← hg, ← expect_sub]
      exact m.exists_ge (cf.sub cg))
    (fun ⟨g,cg,hg,eg⟩ ⟨h,ch,hh,eh⟩ =>
      ⟨⟨fun x => g x + h x, cg.add ch, fun x => add_nonneg (hg x) (hh x),
          by rw [expect_add, eg, eh, zero_add]⟩,
        fun x e => ⟨e.trans (sub_le_sub_left (le_add_of_nonneg_right (hh x)) _),
          e.trans (sub_le_sub_left (le_add_of_nonneg_left (hg x)) _)⟩⟩)
  refine ⟨x, fun g cg hg eg => le_antisymm (le_of_not_gt fun h => ?_) (hg x),
    (hx z).trans_eq (sub_zero _)⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((f x - m.expect f) / g x)
  rw [div_lt_iff₀ h] at hn
  exact hn.not_ge (le_sub_comm.mp (hx
    ⟨fun x => n * g x, continuous_const.mul cg,
      fun x => mul_nonneg (Nat.cast_nonneg _) (hg x), by rw [expect_const_mul, eg, mul_zero]⟩))

lemma mono_support (m : Mean X) {f g : X → ℝ} (cf : Continuous f) (cg : Continuous g)
    (h : ∀ x ∈ m.support, f x ≤ g x) : m.expect f ≤ m.expect g := by
  obtain ⟨x, hx, e⟩ := m.exists_support_ge (cf.sub cg)
  rw [← sub_nonpos, ← expect_sub]
  exact e.trans (sub_nonpos.mpr (h x hx))

lemma congr_support (m : Mean X) {f g : X → ℝ} (cf : Continuous f) (cg : Continuous g)
    (h : ∀ x ∈ m.support, f x = g x) : m.expect f = m.expect g :=
  le_antisymm (m.mono_support cf cg fun x hx => (h x hx).le)
    (m.mono_support cg cf fun x hx => (h x hx).ge)

omit [CompactSpace X] in
lemma full_iff (m : Mean X) : m.Full ↔ m.support = univ := by
  refine ⟨fun hm => eq_univ_of_forall fun x _ cf hf e => hm.eq_zero cf hf e.le x, ?_⟩
  rintro h f cf hf ⟨x, hx⟩
  exact (m.nonneg cf hf).lt_of_ne fun e =>
    hx.ne ((show x ∈ m.support by rw [h]; trivial) f cf hf e.symm).symm

lemma support_map [CompactSpace Y] [T2Space Y] (m : Mean X) (f : X → Y)
    (cf : Continuous f) :
    (m.map f cf).support = f '' m.support := by
  refine subset_antisymm (fun y hy => ?_) ?_
  · by_contra h
    obtain ⟨g, zero, one, bound⟩ := exists_continuous_zero_one_of_isClosed
      (m.isClosed_support.isCompact.image cf).isClosed isClosed_singleton
      (disjoint_singleton_right.mpr h)
    apply zero_ne_one' ℝ
    refine (hy _ g.continuous (fun x => (bound x).1) ?_).symm.trans (one (mem_singleton y))
    rw [expect_map _ _ _ g.continuous]
    exact (m.congr_support (g.continuous.comp cf) continuous_const
      (fun x hx => zero (mem_image_of_mem _ hx))).trans (m.expect_const 0)
  · rintro _ ⟨x,hx,rfl⟩ g cg hg e
    rw [expect_map _ _ _ cg] at e
    exact hx _ (cg.comp cf) (fun _ => hg _) e

instance (m : Mean X) : CompactSpace m.support :=
  isCompact_iff_compactSpace.mp m.isClosed_support.isCompact

lemma on_support [T2Space X] (m : Mean X) :
    ∃ n : Mean m.support, n.Full ∧ n.map _ continuous_subtype_val = m := by
  obtain ⟨n, hn⟩ := m.lift (Subtype.val : m.support → X) continuous_subtype_val
    (fun _ cf => by
      obtain ⟨x,hx,e⟩ := m.exists_support_ge cf
      exact ⟨⟨x,hx⟩, e⟩)
  have s := n.support_map _ continuous_subtype_val
  rw [hn] at s
  refine ⟨n, n.full_iff.mpr (eq_univ_of_forall fun x => ?_), hn⟩
  obtain ⟨y,hy,h⟩ := s.subset x.property
  exact (Subtype.val_injective h) ▸ hy

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Mean
