module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Rule
public import OAI.NumberTheory.Langlands.FundamentalCurve.CalibrationSpectrum
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Display.Inside
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Under

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Sites Display Filter Topology TopologicalSpace
open scoped NNReal ENNReal

variable {k : Type} [CommRing k] {D : Display k}

/-- The inclusion holds near the complement of U. -/
def Near (U : D.Patch) (I J : D.Eqn) : Prop :=
  ∃ V : D.Patch, U ⊔ V = ⊤ ∧ ∀ X, V.truth X → I.on X ≤ J.on X

private theorem global_of_near [IsSite D] {U : D.Patch} {I J : D.Eqn}
    (n : Near U I J) (p : U ≤ J.patch) : I ≤ J := by
  obtain ⟨V,c,le⟩ := n
  intro X x hx
  refine J.ordinary.loc ((Patch.locally_or c X).mono ?_)
  rintro Y f (u|v)
  · rw [(J.patch_truth Y).mp ((Patch.le_iff_truth ..).mp p _ u)]
    trivial
  · exact le _ v (I.ordinary.pull f hx)

namespace Marks

variable {G : Ground} [G.Places] [G.OrbitRules]

local instance : T2Space G.Pt := Ground.OrbitRules.t2

def orbitConst (G : Ground) [G.Places] [G.OrbitRules]
    (v : Option Nat.Primes) (s : ℝ≥0) : Pattern G.Pt :=
  .const _ (G.cell v).isCompact s

theorem orbitConst_apply {v x} (hx : G.place x = v) (s) :
    orbitConst G v s x = s := by simp [orbitConst, Pattern.const_apply, G.mem_cell, hx]

variable [ContinuousConstSMul G.Z G.Pt]
variable {M : Marks G.Pt D} {T : G.Z → DisplayMap D D}

omit [G.Places] [G.OrbitRules] in
theorem Spectrum.sup_patch (h : M.Spectrum T) {K} {V : D.Patch} :
    M.patch K ⊔ V = ⊤ ↔ ∀ x ∈ K, ¬ V ≤ M.patch {x} := by
  refine ⟨fun e x hx w => (h.point_coatom x).1 (top_unique ?_),fun g => ?_⟩
  · rw [← e]; exact sup_le (h.le_point.mpr hx) w
  obtain ⟨L,i⟩ := h.upper (le_sup_left (a := M.patch K) (b := V))
  by_contra q
  obtain ⟨x,hx⟩ := h.proper.mp (i ▸ q)
  obtain ⟨a,b⟩ := sup_le_iff.mp (i ▸ h.le_point.mpr hx)
  exact g x (h.le_point.mp a) b

theorem Spectrum.open_patch (h : M.Spectrum T) (V : D.Patch) :
    IsOpen {x | ¬ V ≤ M.patch {x}} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨L,i⟩ := h.upper (le_sup_left (a := M.patch (G.cell (G.place x))) (b := V))
  refine ⟨(G.cell (G.place x) : Set G.Pt) \ L, ?_,
    (G.cell_open _).sdiff L.isCompact.isClosed, rfl, ?_⟩
  · intro y hy w
    apply hy.2
    change y ∈ L
    rw [← h.le_point,i]
    exact sup_le (h.le_point.mpr hy.1) w
  · change x ∉ L
    rw [← h.le_point,i,sup_le_iff]
    exact fun z => hx z.2

variable {x : G.Pt} {I : D.Eqn}

variable (h : M.Unary T) {s : ℝ≥0}
include h

theorem Unary.near_of_lt (i : ↑s < M.lower I x) :
    Near (M.patch {x}) I (M.ord (orbitConst G (G.place x) s)) := by
  simp only [Marks.lower, lt_iSup_iff, ENNReal.coe_lt_ofReal] at i
  obtain ⟨a,ca,ia,l⟩ := i
  let b := orbitConst G (G.place x) s
  let d := Pattern.const _ (b.isCompact.inter_right
    (isClosed_le ca (continuous_const (y := (s : ℝ))))) s
  have j : b ≤ a + d := by
    constructor
    · intro y hy
      rcases le_or_gt (a y) s with w|w
      · exact Or.inr ⟨hy,w⟩
      · exact Or.inl (Pattern.mem_carrier (s.2.trans_lt w))
    intro y
    by_cases hy : y ∈ b.carrier
    · rw [show b y = _ from orbitConst_apply hy s]
      rcases le_or_gt (a y) s with w|w
      · have : d y = s := by
          rw [Pattern.const_apply,Set.indicator_of_mem]
          exact ⟨hy,w⟩
        rw [Pattern.add_apply,this]
        exact le_add_of_nonneg_left (a.nonneg y)
      · exact w.le.trans (le_add_of_nonneg_right (d.nonneg y))
    · rw [Pattern.of_notMem hy]
      exact Pattern.nonneg ..
  refine ⟨(M.ord d).patch, ?_, fun X e => (ia X).trans ?_⟩

  · rw [h.patch,h.spectrum.sup_patch]
    rintro _ rfl p
    exact l.not_ge (h.spectrum.le_point.mp p).2
  · have z := h.anti j X
    rwa [h.add,Eqn.mul_on,((M.ord d).patch_truth X).mp e,Ideal.mul_top] at z

local instance : WeaklyLocallyCompactSpace G.Pt :=
  ⟨fun x => ⟨_, (G.cell (G.place x)).isCompact, (G.cell_open _).mem_nhds rfl⟩⟩

variable [IsSite D]

theorem Unary.le_of_near (p : Near (M.patch {x}) I (M.ord (orbitConst G (G.place x) s))) :
    ↑s ≤ M.lower I x := by
  obtain ⟨V,c,n⟩ := p
  have vx := h.spectrum.sup_patch.mp c x rfl
  let b := orbitConst G (G.place x) s
  by_contra! bad
  obtain ⟨r,t,u⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp bad
  obtain ⟨a,e,w⟩ := (Pattern.single x r).exists_envelope_under (fun y l =>
      y ∈ b.carrier ∧ ¬ V ≤ M.patch {y} ∧ l ≤ s)
    (fun _ _ _ _ i h => ⟨h.1,h.2.1,i.trans h.2.2⟩) (by
      intro y hy; change y = x at hy; subst y
      refine ⟨s, by rw [Pattern.single_apply]; exact ENNReal.coe_lt_coe.mp u, ?_⟩
      filter_upwards [(h.spectrum.open_patch V).mem_nhds vx,
        (G.cell_open (G.place x)).mem_nhds rfl] with y vy hy using ⟨hy,vy,le_rfl⟩)
  have j : a ≤ b := by
    refine ⟨fun _ hy => (w _ hy).1,fun y => ?_⟩
    by_cases hy : y ∈ a.carrier
    · rw [show b y = s from orbitConst_apply (w y hy).1 s]
      exact (w y hy).2.2
    · rw [Pattern.of_notMem hy]
      exact b.nonneg y
  have ia : I ≤ M.ord a := by
    refine global_of_near (J := M.ord a) ⟨V,?_,fun X v => (n X v).trans (h.anti j X)⟩ le_rfl
    rw [h.patch, h.spectrum.sup_patch]
    exact fun y hy => (w y hy).2.1
  have z := e.margin x rfl
  rw [Pattern.single_apply] at z
  exact t.not_ge ((ENNReal.coe_lt_ofReal.mpr z).le.trans (M.le_lower e.cutoff.continuous ia x))

theorem Unary.lower_local (I x) :
    M.lower I x = ⨆ (s : ℝ≥0) (_ : 0 < s),
      ⨆ (_ : Near (M.patch {x}) I (M.ord (orbitConst G (G.place x) s))), (s : ℝ≥0∞) := by
  refine le_antisymm ?_ (iSup_le fun _ => iSup_le fun _ => iSup_le h.le_of_near)
  by_contra! e
  obtain ⟨r,t,u⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp e
  exact t.not_ge (le_iSup_of_le r (le_iSup_of_le (ENNReal.coe_pos.mp
    (zero_le.trans_lt t)) (le_iSup_of_le (h.near_of_lt u) le_rfl)))

end Marks

end OAI.NumberTheory.Langlands.FundamentalCurve
