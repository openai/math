module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.PuncturedLineVariation
public import OAI.NumberTheory.Transcendence.Curves.Punctured
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Monodromy on families of punctured lines

Admissibility is open for paths with moving endpoints. Along each fiber,
monodromy is locally constant in path space and descends to based homotopy
classes, with multiplication in reverse traversal order.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Matrix Groups Curves Set Filter Topology Path.Homotopic.Quotient
open scoped unitInterval

variable {α : Type*} {l : Filter α}
  {a b c : ℂ} {a' b' c' : α → ℂ}

/-- Convergence of paths with variable endpoints. -/
def PathLimit (p' : ∀ i, Path (a' i) (b' i)) (l : Filter α) (p : Path a b) : Prop :=
  Tendsto (fun i => (p' i).toContinuousMap) l (𝓝 p.toContinuousMap)

namespace PathLimit

variable {p : Path a b} {p' : ∀ i, Path (a' i) (b' i)}

lemma mapLimit (h : PathLimit p' l p) :
    Tendsto (fun i => (p' i).toContinuousMap) l (𝓝 p.toContinuousMap) := h

lemma source (h : PathLimit p' l p) : Tendsto a' l (𝓝 a) := by
  simpa using h.mapLimit.eval (tendsto_const_nhds (x := 0))

lemma target (h : PathLimit p' l p) : Tendsto b' l (𝓝 b) := by
  simpa using h.mapLimit.eval (tendsto_const_nhds (x := 1))

lemma iff {q : α → Path a b} :
    PathLimit q l p ↔ Tendsto q l (𝓝 p) :=
  (IsInducing.induced Path.toContinuousMap).tendsto_nhds_iff.symm

lemma comp {β : Type*} {l' : Filter β} {f : β → α} (h : PathLimit p' l p)
    (hf : Tendsto f l' l) : PathLimit (fun j => p' (f j)) l' p :=
  h.mapLimit.comp hf

lemma uniform :
    PathLimit p' l p ↔ ∀ ε > 0, ∀ᶠ i in l, ∀ t, dist (p' i t) (p t) < ε := by
  unfold PathLimit
  simp only [Metric.tendsto_nhds, ContinuousMap.dist_lt_iff_of_nonempty]
  rfl

lemma symm (h : PathLimit p' l p) : PathLimit (fun i => (p' i).symm) l p.symm :=
  uniform.mpr fun _ hε => ((uniform.mp h) _ hε).mono fun _ hi _ => hi _

lemma trans {q : Path b c} {q' : ∀ i, Path (b' i) (c' i)}
    (hp : PathLimit p' l p) (hq : PathLimit q' l q) :
    PathLimit (fun i => (p' i).trans (q' i)) l (p.trans q) := by
  refine uniform.mpr fun ε hε => ?_
  filter_upwards [(uniform.mp hp) _ hε, (uniform.mp hq) _ hε] with i hpi hqi t
  rw [Path.trans_apply, Path.trans_apply]
  split
  · exact hpi _
  · exact hqi _

lemma const (p : Path a b) : PathLimit (fun _ => p) l p :=
  tendsto_const_nhds

lemma segment (ha : Tendsto a' l (𝓝 a)) (hb : Tendsto b' l (𝓝 b)) :
    PathLimit (fun i => .segment (a' i) (b' i)) l (.segment a b) := by
  have h : Continuous (fun z : ℂ × ℂ => (Path.segment z.1 z.2).toContinuousMap) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : (ℂ × ℂ) × I => Path.segment z.1.1 z.1.2 z.2)
    simp only [Path.segment_apply, AffineMap.lineMap_apply_module]
    exact ((continuous_const.sub continuous_snd.subtype_val).smul continuous_fst.fst).add
      (continuous_snd.subtype_val.smul continuous_fst.snd)
  have hh := (h.tendsto (a, b)).comp (ha.prodMk_nhds hb)
  simpa only [PathLimit, Function.comp_def] using hh

lemma refl (ha : Tendsto a' l (𝓝 a)) :
    PathLimit (fun i => .refl (a' i)) l (.refl a) := by
  simpa only [Path.segment_same] using segment ha ha

end PathLimit

variable {ι : Type} {x y : ι → ℂ} {y' : α → (ι → ℂ)} {B : PuncturedLineFamily x}

namespace PuncturedLineFamily

lemma pole_cont (hy : y ∈ B.U) : ContinuousAt B.pole y :=
  B.cont.continuousAt (B.isOpen.mem_nhds hy)

lemma AvoidsPole.zero (hy : y ∈ B.U) : B.AvoidsPole y 0 := ⟨hy, B.not_zero _ hy⟩

lemma AvoidsPole.eventually (ha : B.AvoidsPole y a)
    (hy : Tendsto y' l (𝓝 y)) (hz : Tendsto a' l (𝓝 a)) :
    ∀ᶠ i in l, B.AvoidsPole (y' i) (a' i) := by
  apply (hy.eventually (B.isOpen.eventually_mem ha.1)).and
  simp only [mem_range, not_exists, eventually_all]
  intro j
  have ht := tendsto_pi_nhds.mp ((pole_cont ha.1).tendsto.comp hy) j
  exact (ht.prodMk_nhds hz).eventually <|
    (isOpen_ne_fun continuous_fst continuous_snd).eventually_mem fun e => ha.2 ⟨j, e⟩

lemma valid_segment :
    B.Valid y (.segment a b) ↔ segment ℝ a b ⊆ {z | B.AvoidsPole y z} := by
  rw [← Path.range_segment, range_subset_iff]
  rfl

lemma AvoidsPole.valid (ha : B.AvoidsPole y a) : B.Valid y (.refl a) := fun _ => ha

variable {p : Path a b}

lemma Valid.source (hp : B.Valid y p) : B.AvoidsPole y a :=
  p.source ▸ hp 0

lemma Valid.target (hp : B.Valid y p) : B.AvoidsPole y b :=
  p.target ▸ hp 1

lemma Valid.symm (hp : B.Valid y p) : B.Valid y p.symm :=
  fun _ => hp _

lemma Valid.trans {q : Path b c} (hp : B.Valid y p) (hq : B.Valid y q) :
    B.Valid y (p.trans q) := by
  intro t
  rw [Path.trans_apply]
  split
  · exact hp _
  · exact hq _

lemma Valid.mark {p : Path (0 : ℂ) b} (hp : B.Valid y p) :
    B.IsBasedPath y p.toContinuousMap :=
  ⟨p.source, hp⟩

lemma Valid.persistence (hp : B.Valid y p) :
    ∀ᶠ z : (ι → ℂ) × C(I, ℂ) in 𝓝 (y, p.toContinuousMap),
      ∀ t, B.AvoidsPole z.1 (z.2 t) := by
  suffices ∀ᶠ z : (ι → ℂ) × C(I, ℂ) in 𝓝 (y, p.toContinuousMap),
    ∀ t ∈ univ, B.AvoidsPole z.1 (z.2 t) by simpa using this
  refine isCompact_univ.eventually_forall_of_forall_eventually fun t _ =>
    (hp t).eventually (continuous_fst.fst.tendsto _)
      ((continuous_fst.snd.eval continuous_snd).tendsto ((y, p.toContinuousMap), t))

lemma Valid.eventually {p' : ∀ i, Path (a' i) (b' i)} (hp : B.Valid y p)
    (hy : Tendsto y' l (𝓝 y)) (hq : PathLimit p' l p) :
    ∀ᶠ i in l, B.Valid (y' i) (p' i) :=
  (hy.prodMk_nhds hq.mapLimit).eventually hp.persistence

lemma Valid.eventually_fixed (hp : B.Valid y p) :
    ∀ᶠ z in 𝓝 y, B.Valid z p :=
  hp.eventually tendsto_id (.const p)

lemma AvoidsPole.near_segment (h : B.AvoidsPole y a) :
    ∀ᶠ z : (ι → ℂ) × ℂ in 𝓝 (y, a), B.Valid z.1 (.segment a z.2) := by
  have h0 : B.Valid y (.segment a a) := Path.segment_same a ▸ h.valid
  exact h0.eventually (continuous_fst.tendsto _)
    (.segment tendsto_const_nhds (continuous_snd.tendsto (y, a)))

end PuncturedLineFamily

variable {n : Type} [DecidableEq n] [Fintype n]

namespace PuncturedLineVariation
variable (W : PuncturedLineVariation B n)

lemma hod_limit {p : Path (0 : ℂ) b} (hp : B.Valid y p)
    {p' : ∀ i, Path (0 : ℂ) (b' i)}
    (hy : Tendsto y' l (𝓝 y)) (hq : PathLimit p' l p) :
    Tendsto (fun i => W.hod (y' i) (p' i).toContinuousMap) l
      (𝓝 (W.hod y p.toContinuousMap)) :=
  (W.continuous_hod (y, p.toContinuousMap) hp.mark).tendsto.comp <|
    tendsto_nhdsWithin_iff.mpr ⟨hy.prodMk_nhds hq.mapLimit,
      (hp.eventually hy hq).mono fun _ hi => hi.mark⟩

lemma mon_limit {p : Path (0 : ℂ) 0} (hp : B.Valid y p)
    {p' : α → Path (0 : ℂ) 0}
    (hy : Tendsto y' l (𝓝 y)) (hq : PathLimit p' l p) :
    ∀ᶠ i in l, W.mon (y' i) (p' i) = W.mon y p :=
  (hy.prodMk_nhds (PathLimit.iff.mp hq)).eventually (W.mon_loc _ _ hp)

lemma mon_refl (hy : y ∈ B.U) : W.mon y (.refl 0) = 1 := by
  have hv := (PuncturedLineFamily.AvoidsPole.zero hy).valid
  have h := W.mon_mul y _ _ hv hv
  rw [Path.refl_trans_refl] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

end PuncturedLineVariation

/-! ## Homotopy classes -/

namespace PuncturedLineFamily

abbrev punctures (B : PuncturedLineFamily x) (y : ι → ℂ) : Finset ℂ :=
  Finset.univ.image (B.pole y)

abbrev domain (B : PuncturedLineFamily x) (y) :=
  Curves.U (B.punctures y)

lemma ord_iff : B.AvoidsPole y a ↔ y ∈ B.U ∧ a ∈ B.domain y := by
  simp [AvoidsPole, domain, punctures, mem_range]

lemma AvoidsPole.mem (ha : B.AvoidsPole y a) : a ∈ B.domain y :=
  (ord_iff.mp ha).2

abbrev AvoidsPole.point (ha : B.AvoidsPole y a) : B.domain y :=
  ⟨a, ha.mem⟩

abbrev base (hy : y ∈ B.U) : B.domain y :=
  (AvoidsPole.zero hy).point

variable {u v : B.domain y}

lemma domain_valid (hy : y ∈ B.U) (p : Path u v) :
    B.Valid y (p.map continuous_subtype_val) :=
  fun t => ord_iff.mpr ⟨hy, (p t).prop⟩

lemma AvoidsPole.exists_valid (ha : B.AvoidsPole y a) (hb : B.AvoidsPole y b) :
    ∃ p : Path a b, B.Valid y p :=
  ⟨_, domain_valid ha.1 (PathConnectedSpace.somePath ha.point hb.point)⟩

namespace Valid

variable {p : Path a b}

def lift (hp : B.Valid y p) : Path hp.source.point hp.target.point where
  toFun t := (hp t).point
  continuous_toFun := p.continuous.subtype_mk _
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

def «class» (hp : B.Valid y p) : πpath hp.source.point hp.target.point :=
  .mk hp.lift

lemma class_domain (hy : y ∈ B.U) (p : Path u v) :
    (domain_valid hy p).class = .mk p :=
  rfl

lemma class_refl (ha : B.AvoidsPole y a) :
    ha.valid.class = .refl _ :=
  rfl

lemma class_symm (hp : B.Valid y p) :
    hp.symm.class = hp.class.symm :=
  rfl

lemma class_trans {q : Path b c} (hp : B.Valid y p) (hq : B.Valid y q) :
    (hp.trans hq).class = hp.class.trans hq.class := by
  suffices (hp.trans hq).lift = hp.lift.trans hq.lift from congrArg Path.Homotopic.Quotient.mk this
  refine Path.ext <| funext fun t => Subtype.ext ?_
  change p.trans q t = _
  rw [Path.trans_apply, Path.trans_apply]
  split <;> rfl

lemma eq_of_convex {q : Path a b} (hp : B.Valid y p) (hq : B.Valid y q)
    {s : Set ℂ} (hs : Convex ℝ s) (hs' : ∀ z ∈ s, B.AvoidsPole y z)
    (hp' : ∀ t, p t ∈ s) (hq' : ∀ t, q t ∈ s) :
    hp.class = hq.class :=
  πpath.eq_of_convex hs (fun z hz => (hs' z hz).mem) hp' hq'

lemma class_segment (hp : B.Valid y (.segment a b)) :
    hp.class = direct hp.source.point hp.target.point := by
  rw [direct_eq (fun z hz => (valid_segment.mp hp hz).mem)]
  rfl

end Valid
end PuncturedLineFamily

namespace PuncturedLineVariation
variable (W : PuncturedLineVariation B n)
open PuncturedLineFamily

lemma mon_homotopy (hy : y ∈ B.U) (p q : Path (base hy) (base hy))
    (H : p.Homotopy q) :
    W.mon y (p.map continuous_subtype_val) = W.mon y (q.map continuous_subtype_val) := by
  let k (s : I) : Path (0 : ℂ) 0 := (H.eval s).map continuous_subtype_val
  have hk : Continuous k := Path.continuous_uncurry_iff.mp H.continuous.subtype_val
  have hl : IsLocallyConstant (fun s => W.mon y (k s)) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun s =>
      W.mon_limit (domain_valid hy (H.eval s)) tendsto_const_nhds
        (PathLimit.iff.mpr (hk.tendsto s))
  simpa [k] using hl.apply_eq_of_preconnectedSpace 0 1

def monClass (hy : y ∈ B.U) : πpath (base hy) (base hy) → GL n ℤ :=
  Quotient.lift (fun p => W.mon y (p.map continuous_subtype_val))
    (fun p q h => h.elim (W.mon_homotopy hy p q))

lemma monClass_mk (hy : y ∈ B.U) (p : Path (base hy) (base hy)) :
    W.monClass hy (.mk p) = W.mon y (p.map continuous_subtype_val) :=
  rfl

lemma mon_eq {p : Path (0 : ℂ) 0} (hp : B.Valid y p) :
    W.mon y p = W.monClass hp.source.1 hp.class :=
  rfl

lemma monClass_refl (hy : y ∈ B.U) :
    W.monClass hy (.refl _) = 1 :=
  W.mon_refl hy

lemma monClass_trans (hy : y ∈ B.U) (p q : πpath (base hy) (base hy)) :
    W.monClass hy (p.trans q) = W.monClass hy q * W.monClass hy p := by
  induction p with | mk p =>
  induction q with | mk q =>
  rw [← mk_trans, monClass_mk, Path.map_trans]
  exact W.mon_mul y _ _ (domain_valid hy p) (domain_valid hy q)

lemma monClass_symm (hy : y ∈ B.U) (p : πpath (base hy) (base hy)) :
    W.monClass hy p.symm = (W.monClass hy p)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← monClass_trans, trans_symm, monClass_refl]

lemma mon_symm {p : Path (0 : ℂ) 0} (hp : B.Valid y p) :
    W.mon y p.symm = (W.mon y p)⁻¹ :=
  W.monClass_symm hp.source.1 hp.class

variable {p q : Path (0 : ℂ) b}

lemma mon_self (hp : B.Valid y p) (hq : B.Valid y q) (h : hp.class = hq.class) :
    W.mon y (p.trans q.symm) = 1 := by
  rw [W.mon_eq (hp.trans hq.symm), hp.class_trans hq.symm, hq.class_symm, h, trans_symm,
    monClass_refl]

lemma hod_congr (hp : B.Valid y p) (hq : B.Valid y q) (h : hp.class = hq.class) :
    W.hod y p.toContinuousMap = W.hod y q.toContinuousMap := by
  have e := W.mon_self hp hq h
  funext z
  simpa only [e, map_one, one_mul, mul_one] using W.intertwine y p q hp hq z

lemma hod_trans_refl (hp : B.Valid y p) :
    W.hod y (p.trans (.refl b)).toContinuousMap = W.hod y p.toContinuousMap :=
  W.hod_congr (hp.trans hp.target.valid) hp (by
    rw [hp.class_trans hp.target.valid, Valid.class_refl hp.target, trans_refl])

lemma hod_prepend {r : Path (0 : ℂ) 0} (hr : B.Valid y r) (hp : B.Valid y p) (z : HT) :
    let M := GeneralLinearGroup.map (Int.castRingHom ℂ) (W.mon y r)
    M * W.hod y (r.trans p).toContinuousMap z = W.hod y p.toContinuousMap z * M := by
  have h := W.intertwine y _ _ (hr.trans hp) hp z
  have e : W.mon y ((r.trans p).trans p.symm) = W.mon y r := by
    rw [W.mon_eq ((hr.trans hp).trans hp.symm), (hr.trans hp).class_trans hp.symm,
      hr.class_trans hp, hp.class_symm, trans_assoc, trans_symm, trans_refl]
    rfl
  rwa [e] at h

variable {p' q' : ∀ i, Path (0 : ℂ) (b' i)}

/-- If the limit markings are homotopic, nearby markings agree. -/
lemma hod_eventually (hp : B.Valid y p) (hq : B.Valid y q) (h : hp.class = hq.class)
    (hy : Tendsto y' l (𝓝 y)) (hp' : PathLimit p' l p) (hq' : PathLimit q' l q) :
    ∀ᶠ i in l, W.hod (y' i) (p' i).toContinuousMap =
      W.hod (y' i) (q' i).toContinuousMap := by
  have hm := W.mon_self hp hq h
  filter_upwards [hp.eventually hy hp', hq.eventually hy hq',
    W.mon_limit (hp.trans hq.symm) hy (hp'.trans hq'.symm)] with i hpi hqi hi
  funext z
  simpa only [hi.trans hm, map_one, one_mul, mul_one] using W.intertwine _ _ _ hpi hqi z

lemma hod_near (hp : B.Valid y p) (hy : Tendsto y' l (𝓝 y)) (hp' : PathLimit p' l p) :
    ∀ᶠ i in l, W.hod (y' i) (p' i).toContinuousMap =
      W.hod (y' i) (p.trans (.segment b (b' i))).toContinuousMap := by
  have hs : PathLimit (fun i => .segment b (b' i)) l (.refl b) := by
    rw [← Path.segment_same]
    exact .segment tendsto_const_nhds hp'.target
  exact W.hod_eventually hp (hp.trans hp.target.valid)
    (by rw [hp.class_trans hp.target.valid, Valid.class_refl hp.target, trans_refl])
    hy hp' ((PathLimit.const p).trans hs)

end PuncturedLineVariation

end OAI.NumberTheory.Transcendence.IteratedPeriods
