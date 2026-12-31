module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Roof.Born
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointCore
public import OAI.NumberTheory.Langlands.StrictPoint
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.ScoresBasic
import OAI.NumberTheory.Langlands.LWireBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Point.PointArrow
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.RankLaws
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Selection

/-! Rank bounds and faithfulness via specialization. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Roof

open ArithmeticIntersections FundamentalCurve Tower Filter _root_.Topology
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}

/-- Escaping to infinity in the prime label. -/
abbrev remote (L : T.Level) : Filter L.CompactPt :=
  comap Level.CompactPt.label cofinite

variable (L : T.Level)
section
variable [L.CompactLaws]

theorem remote_neBot : (remote L).NeBot := by
  refine comap_neBot_iff.mpr fun t ht => ?_
  obtain ⟨v,hv⟩ := Filter.nonempty_of_mem ht
  obtain ⟨x,rfl⟩ := Level.CompactPt.label_surjective (L := L) v
  exact ⟨x,hv⟩

theorem point_remote [HavePointCore] :
    Tendsto Level.CompactPt.point (remote L) (𝓝 (Point.generic L.H)) := by
  rw [tendsto_iff_ultrafilter]
  intro U hU
  let p := (U.map Level.CompactPt.point).lim
  have h : Tendsto Level.CompactPt.point U (𝓝 p) := (U.map _).le_nhds_lim
  suffices p = Point.generic L.H by rwa [← this]
  by_contra ne
  obtain ⟨x,hx⟩ : ∃ x : L.Pt, x.toPoint = p :=
    (WireSys.SubRightAct.Pt.range (D := L.D)).ge ne
  have hp : Tendsto Level.CompactPt.pt U (𝓝 x) :=
    WireSys.SubRightAct.Pt.embedding.tendsto_nhds_iff.mpr (hx.symm ▸ h)
  have e := hp.eventually_mem ((L.open_ptOrbit x).mem_nhds (MulAction.mem_orbit_self ..))
  obtain ⟨y,hy⟩ := e.exists
  have k : Tendsto (Level.CompactPt.label (L := L)) U cofinite := tendsto_iff_comap.mpr hU
  obtain ⟨z,hz,hne⟩ := (e.and (k.eventually (eventually_cofinite_ne y.label))).exists
  apply hne
  obtain ⟨u,hu⟩ : ∃ u : L.Z, u • y.pt = z.pt := (MulAction.orbit_eq_iff.mpr hy).ge hz
  exact ((y.label_eq z).mpr ⟨u,Level.CompactPt.pt_injective hu⟩).symm

end

private theorem spin_pow {z : L.Z} {x : L.CompactPt} (h : z • x = x) (n : ℕ) : z^n • x = x :=
  (MulAction.stabilizer L.Z x).pow_mem h n

private theorem spin [L.CompactLaws] (x : L.CompactPt) :
    ∃ d : ℕ → L.Z, (∀ m, d m • x = x) ∧ Tendsto (fun m => (d m).1.toAdd) atTop atTop := by
  obtain ⟨t,ht,pos⟩ : ∃ t ∈ (Place.ratEquiv.symm x.label).times, 0 < t := by
    cases Place.ratEquiv.symm x.label with
    | infinite v => exact ⟨1,trivial,by norm_num⟩
    | finite v => exact ⟨_,Place.period_mem_times _,Place.finite_period_pos _⟩
  obtain ⟨z,hz,he⟩ := (x.times _).mp ht
  refine ⟨fun m => z^m, spin_pow L hz, ?_⟩
  simp only [Prod.pow_fst, toAdd_pow, nsmul_eq_mul, he]
  exact tendsto_natCast_atTop_atTop.atTop_mul_const pos

variable [SecondCountableTopology T.K] {X Y : B.R.N}

def shadow (g : B.R.view.A X Y) (x : L.CompactPt) : ℝ :=
  B.R.view.rank (L.wires.score.tan x.pt g)

namespace Morning
variable {L} (s : Morning L) {g : B.R.view.A X Y}
include s

theorem down_strict (hg : L.wires.Strict g) :
    (L.wire X).Strict (L.wire Y) (L.downArrow g) :=
  (s.scores.strict_liftArrow _).mp (by
    rw [Level.WireRat.lift_down hg.rat]
    exact hg)

set_option backward.isDefEq.respectTransparency.types false in
private theorem obs (hg : L.wires.Strict g) (x : L.CompactPt) :
    shadow L g x = (L.wire X).obsRank (L.wire Y) x.point (L.downArrow g) := by
  have := s.scores
  refine (L.wires.score.rank_tan (hg.strictAt _)).trans ?_
  rw [← L.q0_liftArrow (s.down_strict hg).rat x.pt, Level.WireRat.lift_down hg.rat]

theorem shadow_rank (hg : L.wires.Strict g) (x : L.CompactPt)
    (P : PointFunctor L.H) (e : P.point = x.point) :
    shadow L g x = (len _).rk (P.specArrow (L.wire X) (L.wire Y) (L.downArrow g)) := by
  rw [P.specRank ((s.down_strict hg).strictAt _), e, s.obs hg]

theorem shadow_remote [HavePointCore] (hg : L.wires.Strict g) :
    Tendsto (shadow L g) (remote L) (𝓝 (B.R.view.rank g)) := by
  have := s.compact
  have lim := ((Point.continuous_obsRank _ _ (L.downArrow g)).tendsto _).comp (point_remote L)
  erw [Point.obsRank_generic (s.down_strict hg).rat, ← L.liftArrow_rank, Level.WireRat.lift_down hg.rat]
    at lim
  exact lim.congr fun x => (s.obs hg x).symm

variable [T.SecantLaws] {n : ℕ} {M : Mosaic T n} {C : Fan.Chart T n}
  {t : Pose L n → B.R.view.A X Y} {f : M.S.A X Y}

set_option backward.isDefEq.respectTransparency.types false in
theorem shadow_le (ht : Born L t) (h : Runs M C L t f) (a) (x : L.CompactPt) :
    shadow L (t a) x ≤ M.S.rank f := by
  have := s.scores
  have := s.compact
  obtain ⟨d,fix,hdi⟩ := spin L x
  let b (m : ℕ) : Pose L n := a * (fun j => d m ^ j.val)
  have sep : Separating b atTop := (pow_separating hdi).mul a
  have k := s.compatibility ht
  refine ge_of_tendsto (h.image_rank sep) (Eventually.of_forall fun m => ?_)
  have e (i : Fin n) : a i • x = b m i • x := by
    change _ = (a i * _) • x
    rw [mul_smul, spin_pow L (fix m)]
  exact le_trans (congrArg B.R.view.rank (k.residue x e)).le
    (L.wires.score.rank_tan_le ((k.strict (b m)).strictAt x.pt))

variable [HavePointCore]

set_option backward.isDefEq.respectTransparency.types false in
theorem rank_bound (ht : Born L t) (h : Runs M C L t f) (a) :
    B.R.view.rank (t a) ≤ M.S.rank f := by
  have := s.compact
  have := remote_neBot L
  exact le_of_tendsto (s.shadow_remote ((s.compatibility ht).strict a))
    (Eventually.of_forall (s.shadow_le ht h a))

theorem faithful (ht : Born L t) (h : Runs M C L t f)
    {u} (ku : Born L u) (k : Runs M C L u f) :
    t = u := by
  funext a
  have b := s.rank_bound (ht.add (s.neg ku)) (h.add k.neg) a
  change B.R.view.rank (t a + -u a) ≤ M.S.rank _ at b
  rw [add_neg_cancel, Scope.rank, Scope.rank, ← sub_eq_add_neg] at b
  apply sub_eq_zero.mp
  change B.R.view.val (t a - u a) = 0
  exact (len_faithful _).rk_eq_zero.mp ((b.trans_eq ((len _).rk_zero ..)).antisymm
    ((len _).nonneg _))

set_option backward.isDefEq.respectTransparency.types false in
theorem detects (ht : Born L t) (h : Runs M C L t f) (ne : f ≠ 0) :
    ∃ a, ∀ᶠ x in remote L, 0 < shadow L (t a) x := by
  have pos : 0 < M.S.rank f := ((len _).nonneg _).lt_of_ne
    (Ne.symm (mt (len_faithful _).rk_eq_zero.mp (show M.S.val f ≠ 0 from ne)))
  let i := C.inhabited.some
  obtain ⟨m,hm⟩ := ((h.image_rank (separates M C L (angle C i))).eventually
    (lt_mem_nhds pos)).exists
  exact ⟨_, (s.shadow_remote ((s.compatibility ht).strict _)).eventually (lt_mem_nhds hm)⟩

theorem iso (ht : Born L t) (h : Runs M C L t f) (a) (e : (t a).IsIso) :
    f.IsIso := by
  obtain ⟨p,q⟩ := (len_faithful _).isIso_iff.mp (show (B.R.view.val (t a)).IsIso from e)
  have b := s.rank_bound ht h a
  obtain ⟨j,rfl⟩ := M.S.rank_full f
    (le_antisymm (by rw [Scope.rank, Scope.mass]; exact Length.rk_le_src ..)
      (by rw [(wide M C L).mass, Scope.mass, ← p]; exact b))
    (le_antisymm (by rw [Scope.rank, Scope.mass]; exact Length.rk_le_tgt ..)
      (by rw [(wide M C L).mass, Scope.mass, ← q]; exact b))
  exact j.hom_isIso

/-- Gate denominators on distinct legs. -/
theorem gate [T.ProductLaws] (M : Mosaic T n) (C : Fan.Chart T n)
    (i j : (Context.free L.ground.Z n).Label) (ne : i.leg ≠ j.leg)
    {d : L.Z → L.Z → B.R.view.A X Y} {U} (hd : L.denoms.Has U d) :
    Born L (fun x => d (i.eval x) (j.eval x)) ∧
      ∃ f, Runs M C L (fun x => d (i.eval x) (j.eval x)) f ∧ f.IsIso := by
  have := s.scores
  have := s.denoms
  have birth : Born L (fun x => d (i.eval x) (j.eval x)) :=
    .binary hd.selected i j
  obtain ⟨f,h⟩ := s.run M C birth
  let b : Pose L n := Function.update (fun _ => i.z) j.leg j.z
  obtain ⟨m,hm⟩ := (((separates M C L (angle C i.leg)).mul b).avoid U.isCompact ne).exists
  let x := (wide M C L).z (angle C i.leg) m
  have hu : U (i.eval x / j.eval x) = 0 := by
    apply U.of_notMem
    change (b i.leg * x _) / (b j.leg * x _) ∉ _ at hm
    rw [show b i.leg = _ from Function.update_of_ne ne _ _,
      show b j.leg = _ from Function.update_self ..] at hm
    exact hm
  obtain ⟨e,he,-⟩ := Wires.Denoms.Laws.pole hd _ _ hu
  exact ⟨birth,f,h,s.iso birth h x (he ▸ e.hom_isIso)⟩

end Morning
end OAI.NumberTheory.Langlands.HeckeLFunctions.Roof
