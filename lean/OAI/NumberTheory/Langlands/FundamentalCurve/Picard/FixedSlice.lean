module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.SampleAction
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActOrder
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SourceAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.IsLevel
public import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI
public import OAI.NumberTheory.Langlands.Base.Prime
public import OAI.NumberTheory.Langlands.WireSys.Attained
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Witness
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Split
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.RankLaws
import OAI.NumberTheory.Langlands.WireSys.Continuity
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic
import OAI.NumberTheory.Langlands.RankedLimit
import OAI.NumberTheory.Langlands.Profile.Cell.CellOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleOptimization
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Good.ProjectKernel
import OAI.NumberTheory.Langlands.Sb.BoxPlusRank
import OAI.NumberTheory.Langlands.WireSys.Sub.Approx.AttainRect
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.TransverseWire

/-!
# Identity slice of a sample

Compare the system of trajectories sampling only where the angle
is identity, with new angles, to the original system. As soon as
the identity split kernel system is known to have no new cuts, the
original system coincides with the new one on invariants.

To get this hypothesis at a discrete Lie level, use split goodness.
A rational kernel cut has clear sections, belonging to the old system;
`project` approximates its box-plus with a thin tape kernel by an old cut.
An auxiliary disjoint profile on the same tape gives a complementary kernel;
intersect to obtain approximation of a rectangle. Then transverse projection
and attainment cancel this spectator, putting the cut itself at the old level.
Finish by density.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Picard

open Filter Topology TimeGroup ArithmeticIntersections WireSys

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
variable {R : Arith} {P : PrimePlaces R} {s : Sample P G} {t : Sample P H}

private lemma subfamily {A : R.Bundle} {F : TimeGroup G → A.Cut}
    (hf : s.IsCoreFamily A F) (h : ∀ p, t.sel p ⊆ s.sel p)
    (low : ∀ γ : ReturnGerm P, γ.Selected t → ∀ x n,
      F ((x, 1) * (γ.theta s)⁻¹ * tauBack n) =
        F (x * (γ.theta t).1⁻¹ * (tauBack (G := H) n).1, 1)) :
    t.IsCoreFamily A (fun z => F (z.1, 1)) where
  neutral := hf.neutral
  visible _ := hf.visible _
  continuous := hf.continuous.comp (continuous_fst.prodMk continuous_const)
  cheap z := by
    simpa [Prod.mk_mul_mk, tauBack] using hf.cheap (z.1, 1)
  matching := by
    intro ε hε
    obtain ⟨c, hc, m⟩ := hf.matching ε hε
    refine ⟨c, hc, fun z γ hg b hb hw => ?_⟩
    have hs : γ.Selected s := hg.mono fun i hi => h _ hi
    have e := m (z.1, 1) γ hs hb hw
    simp_rw [low γ hg] at e
    exact e

private lemma at_slice [T2Space G] {A : R.Bundle} {F : TimeGroup G → A.Cut}
    (hf : s.IsCoreFamily A F) (h : ∀ p, t.sel p ⊆ s.sel p)
    (id : ∀ p e, e ∈ t.sel p → s.h p e = 1) :
    t.IsCoreFamily A (fun z => F (z.1, 1)) := by
  apply subfamily hf h
  intro γ hg x n
  have e : (γ.theta s).2 = 1 :=
    Tendsto.limUnder_eq (f := γ.filter) (g := fun i : PIndex P => s.h i.2.1 i.2.2)
      (tendsto_const_nhds.congr' (hg.mono fun i hi => (id _ _ hi).symm))
  congr 1
  exact Prod.ext rfl (by simp [e])

private lemma invariant_sub [IsTopologicalGroup G] {A : R.Bundle} {X : A.Cut}
    (hs : s.Action) (h : ∀ p, t.sel p ⊆ s.sel p) (hx : s.Core A X)
    (inv : ∀ z : TimeGroup G, z.1 = 1 → s.act A z X = X) :
    t.Core A X := by
  refine ⟨_, subfamily hx.family h ?_, hx.act_one⟩
  intro γ _ x n
  have eq (z w : TimeGroup G) (e : z.1 = w.1) : s.act A z X = s.act A w X := by
    rw [← inv_mul_cancel_right z w, hs.act_mul hx, inv _ (by simp [e])]
  exact eq _ _ rfl

variable [R.NeutralTensor]

/-- Relation of sampling systems as needed in the split step.
The new angular system has as its invariants the old species; time
action agrees. -/
structure FixedSlice (a : R.wires.SubRightAct (TimeGroup G))
    (b : R.wires.SubRightAct (TimeGroup H)) : Prop where
  fixed : b.fix {z | z.1 = 1} = a.sub
  eval (z : TimeGroup H) {X : R.N} {p : R.wires.pred X} :
    a.sub.mem p → b.eval z p = a.eval (z.1, 1) p

variable [IsTopologicalGroup G] [IsTopologicalGroup H] [T2Space G]

/-- Compare via a third (e.g., kernel) sample at the same narrowed
selection as `t` (or narrower still). -/
lemma fixedSlice
    (hs : s.Action) (ht : t.Action)
    (h : ∀ p, t.sel p ⊆ s.sel p)
    (id : ∀ p e, e ∈ t.sel p → s.h p e = 1)
    {J : Type} [TopologicalSpace J] [Group J] [IsTopologicalGroup J]
    (k : Sample P J) (hk : k.Action) (sub : ∀ p, k.sel p ⊆ t.sel p)
    (le : k.D.sub ≤ s.D.sub) :
    FixedSlice s.D t.D := by
  have lift {A : R.Bundle} {Y : A.Cut} (hy : s.Core A Y) :
      t.Core A Y ∧ ∀ z : TimeGroup H, t.act A z Y = s.act A (z.1, 1) Y := by
    have f := at_slice hy.family h id
    refine ⟨⟨_, f, hy.act_one⟩, fun z => ?_⟩
    simpa only [show ((1 : TimeGroup H).1, (1 : G)) = 1 from rfl, hy.act_one]
      using (ht.eq_act f z).symm
  constructor
  · apply le_antisymm
    · apply le_trans _ le
      intro X Y p
      obtain ⟨m, e⟩ := t.D.mem_fix.mp p
      apply (hk.D_mem _).mpr
      apply invariant_sub ht sub ((ht.D_mem _).mp m)
      simp only [ht.D_eval] at e
      exact e
    · intro X Y p
      have m := (hs.D_mem _).mp p
      refine t.D.mem_fix.mpr ⟨(ht.D_mem _).mpr (lift m).1, fun z (hz : z.1 = 1) => ?_⟩
      rw [ht.D_eval, (lift m).2, hz]
      exact m.act_one
  · intro z X Y p
    rw [ht.D_eval, hs.D_eval]
    exact (lift ((hs.D_mem _).mp p)).2 z

end OAI.NumberTheory.Langlands.FundamentalCurve.Picard

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Picard
open Filter ArithmeticIntersections WireSys Transverse
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]

private lemma pair {P : Profile G → Prop} (hp : ∀ᶠ f in Profile.thin G, P f)
    {w : ℝ} (hw : 0 < w) :
    ∃ f g, P f ∧ 0 < f.mass ∧ f.mass + g.mass = w ∧ (f ⊔ g).mass = w := by
  obtain ⟨U, t, n, _, _, b, l, p⟩ := Profile.Cell.exists_repeat_layer hp hw hw.le
  let f := U.layer t
  change (n : ℝ) * f.mass = w at b
  have hf : 0 < f.mass :=
    pos_of_mul_pos_right (b.symm ▸ hw) (by positivity)
  let time := fun z : TimeGroup G => z.1.toAdd
  have ct : Continuous time := continuous_toAdd.comp continuous_fst
  obtain ⟨r, hr⟩ := (U.compact.image ct).bddAbove
  let x : TimeGroup G := (Multiplicative.ofAdd (r+1), 1)
  have hx : x ∈ (closure (U : Set (TimeGroup G)))ᶜ :=
    fun h => (lt_add_one r).not_ge (hr ⟨_, h, rfl⟩)
  obtain ⟨V, _, _, vsub, hv⟩ :=
    Profile.Cell.exists_mem (isClosed_closure.isOpen_compl.mem_nhds hx)
  let g := V.layer ((w - f.mass)/V.size)
  have e : g.mass = w - f.mass :=
    (V.mass_layer (div_nonneg (sub_nonneg.mpr l) hv.le)).trans
      (mul_div_cancel₀ _ hv.ne')
  refine ⟨f, g, p, hf, by linarith, ?_⟩
  have sum : f ⊔ g = f + g := by
    ext y
    change max (f y) (g y) = f y + g y
    by_cases hy : y ∈ U
    · have z : g y = 0 :=
        Profile.Cell.layer_notMem
          (fun h => vsub (subset_closure h) (subset_closure hy)) _
      rw [z, max_eq_left (show 0 ≤ f y from f.nonneg y), add_zero]
    · rw [show f y = 0 from Profile.Cell.layer_notMem hy _, max_eq_right (show 0 ≤ g y from g.nonneg y), zero_add]
  rw [sum, Profile.mass_add, e]; ring

variable {A : Type} [Group A] [TopologicalSpace A]
variable {B : Base} [B.Valid] [B.R.Ambient]
  {s : Sample B.P G} {m : ℝ} {k : KernelSource B.R G} {t : Sample B.P A}
variable [KernelAPI] [BaseStrongAPI]

omit [KernelAPI] [BaseStrongAPI] in
private lemma inf_box {C : Ac} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
    {X Y : C} (x : Sb X) {y z : Sb Y} (h : y ⊓ z = ⊥) :
    x.boxPlus y ⊓ (tLeft X).sub z = (tRight Y).sub x ⊓ (tLeft X).sub z := by
  apply le_antisymm
  · refine le_inf ?_ inf_le_right
    rw [← x.boxPlus_bot, ← h, Sb.boxPlus_inf]
    exact inf_le_inf le_rfl le_sup_right
  · exact inf_le_inf le_sup_left le_rfl

variable [IsTopologicalGroup A]

private lemma recover_code (hk : k.Good s m) (ht : t.Action)
    (hat : t.D.sub.AttainClosed)
    (ker : ∀ w, 0 ≤ w → ∀ f, t.Core (k.T w) (k.ker w f))
    {X : B.R.N} (x : B.R.wires.pred X) (hc : s.Core (B.R.ofN X) x)
    (hr : (B.R.ofN X).Rational x) :
    t.D.sub.mem x := by
  have mass : B.R.wires.mass = len B.R.N :=
    funext fun X => mass_ofCategory B.R.G (B.R.nGen X)
  have := (BaseStrongAPI.strong B).universal.hasTransverse B.R.wires mass
  apply hat
  apply Sub.Approx.rect
  intro ε he
  obtain ⟨w, proj, hw⟩ := ((hk.project hc hr he).and (eventually_gt_atTop 0)).exists
  obtain ⟨f, g, est, pos, sum, sup⟩ := pair proj hw
  let D := t.D.sub
  have nt := hk.source.neutral hw.le
  let Z := nt.inN
  have km a : D.mem (X := Z) (k.ker w a) :=
    (ht.D_mem _).mpr (ker w hw.le a)
  have sm : D.mem (X := X ⊗ₒ Z) (k.sections s w (B.R.ofN X) x) :=
    (ht.D_mem _).mpr (ht.core_clear
      (hc.neutral.tensor nt) (hk.sectionLaws.clear_sections hw.le hc))
  have rank : rk (k.ker w g) = k.mult * f.mass := by
    rw [hk.rk_ker_of_le (by linarith)]; congr 1; linarith
  have disj : k.ker w f ⊓ k.ker w g = ⊥ := by
    rw [← hk.ker_sup hw.le, hk.ker_bot hw.le sup.ge]
  refine ⟨Z, k.ker w g, ?_, _, D.inf (D.sup sm (D.lcyl X (km f))) (D.lcyl X (km g)), ?_⟩
  · exact rank.symm ▸ mul_pos hk.mult_pos pos
  · let y : B.R.wires.pred (X ⊗ₒ Z) :=
      Sb.boxPlus (x : (B.R.ofN X).Cut) (k.ker w f)
    have eq : y ⊓ B.R.wires.ten.lcyl X (Y := Z) (k.ker w g) =
        B.R.wires.ten.rect x (Y := Z) (k.ker w g) := by
      rw [TensorPP.rect, B.R.wires_lcyl, B.R.wires_cyl]
      exact inf_box x disj
    rw [← eq, rank, mul_comm ε]
    refine le_trans (le_add_of_nonneg_left dist_nonneg)
      (le_trans (dist_sup_add_dist_inf ..) ?_)
    rw [dist_self, add_zero, B.R.wires_lcyl]
    exact est

variable [OptimizationAPI]

private lemma recover_all (hk : k.Good s m) (ht : t.Action)
    (hat : t.D.sub.AttainClosed)
    (ker : ∀ w, 0 ≤ w → ∀ f, t.Core (k.T w) (k.ker w f)) :
    s.D.sub ≤ t.D.sub := by
  intro X x hx
  let u := s.D.sub
  have c : IsClosed {y : u.sys.pred X | t.D.sub.mem (u.incl y)} :=
    (ht.D_closed X).preimage u.incl.isometry.continuous
  refine c.closure_subset
    ((hk.optimizerLaws.D_dense X).mono ?_ (show u.sys.pred X from ⟨x, hx⟩))
  intro y hy
  exact recover_code hk ht hat ker (u.incl y)
    ((hk.sample.action.D_mem _).mp (u.incl_mem y)) (Arith.Bundle.d_ne_bot.mp hy)

/-- Fixed-slice principle for discrete Lie levels. -/
lemma fixedSlice_level
    {F : Type} [Group F] [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
    [DiscreteTopology F] [IsCompactLie F]
    [HaveTapeSource]
    (a : PrimeMotion B.P F) (ha : a.IsLevel) (hat : a.sample.D.sub.AttainClosed)
    (ht : t.Action)
    (sel : ∀ p e, e ∈ t.sel p ↔ e ∈ a.sample.sel p ∧ a.sample.h p e = 1) :
    FixedSlice a.sample.D t.D := by
  obtain ⟨τ, l, _, hp⟩ := ha.exists_witness
  have hk := hp.source_good
  let H : OpenSubgroup F := ⟨⊥, isOpen_discrete _⟩
  have hs := hk.split_id H
  apply fixedSlice hk.sample.action ht
    (fun p e h => ((sel p e).mp h).1) (fun p e h => ((sel p e).mp h).2)
    _ hs.sample.action
  · intro p e h
    exact (sel p e).mpr ⟨h.2, h.1⟩
  · exact recover_all hs hk.sample.action hat
      (fun w hw f => hk.sectionLaws.core_ker hw (Split.lift H _ f))

end OAI.NumberTheory.Langlands.FundamentalCurve.Picard
