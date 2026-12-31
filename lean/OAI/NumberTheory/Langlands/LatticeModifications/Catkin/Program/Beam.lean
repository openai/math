module

public import OAI.NumberTheory.Langlands.LatticeModifications.Catkin.Program.Clasp
public import OAI.NumberTheory.Langlands.LatticeModifications.Hatch
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology
import OAI.NumberTheory.Langlands.LatticeModifications.Strict
import OAI.NumberTheory.Langlands.LatticeModifications.SpeedGrowth
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ordered

/-!
# Light on the pose film

For every spot clasp, the paired plates shine on the original pose
at all relevant chips. Four changes:
* string and tag through fixed depth;
* offset (arm pose label differs by the realized/program offset gap;
  also the individual cube offsets);
* side (ordinary profiles);
* registration window with trivial archimedean component.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Catkin

open Link Tags.String MGL Filter Insertion FieldSetup

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {L : Patch l} {h : L.Fit} {K : Type*} {M : Program h K}
  {I : Type*} {U : UFrame I} {q : ℕ → S.QuakeShape} {r : Station I l q}
  {A : Badges} {d δ : ℝ} {a : L.Around d δ r A}
  {Ω : Set (Offset S.n F)} {ρ : ℝ}

open scoped Matrix.Norms.Operator _root_.Topology
namespace Program

variable (kin : l.Kinematics) (det : l.Detection)
include kin

/-- Comparing residual input to a site path at slightly different offset. -/
private lemma ray {s : S.QuakeShape} {z : l.Quake} (e : s = z.shape)
    {X : l.Plate s false} {y : l.RootDay s} (xy : (l.dawn s).Presents X y)
    (Y : z.Site false) {a : Offset S.n F}
    (lb : toAuto X.h = (Offset.adel a)⁻¹ • Y.label)
    {D t : ℝ} (hp : 0 < D) (ht : 0 < t)
    (tags : TagSynch t (l.dawn s).tag z.tag)
    (link : Synch t (cast (congrArg l.RootDay e) y) Y.string)
    {d : S.Dial} (hd : d.Sorted p z.shape false)
    {j : ℝ} (time : ∀ i, D * Real.exp j * S.clock.speed d.color i ≤ t) (b) :
    (X.path d b j).See (Y.path d b j) (S.move b a) D := by
  subst s
  let Z := Y.offset a
  have yz : z.Presents Z.plate Y.string := z.presents_plate ..
  have near : X.Near Z.plate (fun _ => t) := by
    refine ⟨fun i => ⟨1,?_⟩, ?_, fun _ => ⟨_,ht,?_⟩⟩
    · rw [Units.val_one,map_one,mul_one,xy.z,yz.z]
      have h := tags i
      rw [← Tags.comap_depth, Ideal.mem_comap, map_sub] at h
      exact h
    · rintro (i|i)
      · rw [Scope.Plate.post, Scope.Plate.post, Scope.Plate.lat, Scope.Plate.lat,
          xy.vertex,yz.vertex]
        exact link.lat _
      · erw [Scope.Plate.post, Scope.Plate.post, Scope.Plate.ap, Scope.Plate.ap,xy.aux,yz.aux]
        exact link.aux _
    · rw [Scope.Plate.lat,Scope.Plate.lat,xy.vertex,yz.vertex]
      exact link.lat _
  have see := kin.near xy.realized yz.realized (lb.trans Z.toAuto_base.symm) hd hp near time b
  simpa using see.trans (kin.offset Y a d b j D).symm

omit kin

def gap (M : Program h K) (g x : Offset S.n F) (b : Bool) :=
  x⁻¹ * (if b then g⁻¹*M.g₀ else 1)

structure Beam (M : Program h K) (v : PieSeason) (d δ ρ : ℝ)
    (Ω : Set (Offset S.n F)) : Prop where
  pos : 0 < min M.t d
  depth : 0 < Rates.depth v.s ρ
  tol : 0 < δ
  margin : δ + δ < v.ε
  time (e : L.Shop) (t) (h : dist t e.val.2 < δ + δ) (w i) :
    Rates.depth v.s ρ * Real.exp v.R * S.clock.speed (S.dial t w).color i ≤ min M.t d
  move : ∀ᶠ x in 𝓝 1, ∀ g ∈ Ω, ∀ b i, ‖(S.move i (M.gap g x b)).val - 1‖ < v.ε

private lemma gap_cont (M : Program h K) (lie : S.OkLie) (b i) :
    Continuous fun z : Offset S.n F × Offset S.n F =>
      ‖(S.move i (M.gap z.1 z.2 b)).val - 1‖ := by
  have mv : Continuous (S.move i) := by
    cases i
    · exact lie.embedding.continuous
    · exact continuous_const
  apply Continuous.norm
  refine (Units.continuous_val.comp (mv.comp ?_)).sub continuous_const
  unfold gap
  cases b <;> simp <;> fun_prop

lemma Good.beam (good : M.Good) (lie : S.OkLie) {v : PieSeason}
    (tol : 0 < v.ε) (hd : 0 < d) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      ∃ V ∈ 𝓝 M.g₀, ∃ δ₀ > 0, ∀ Ω ⊆ V, ∀ δ ∈ Set.Ioc 0 δ₀, M.Beam v d δ ρ Ω := by
  have drift : ∀ᶠ z in 𝓝 (M.g₀, 1), ∀ b i,
      ‖(S.move i (M.gap z.1 z.2 b)).val - 1‖ < v.ε := by
    refine eventually_all.mpr fun b => eventually_all.mpr fun i =>
      (gap_cont M lie b i).continuousAt.eventually (gt_mem_nhds ?_)
    simpa [Program.gap] using tol
  rw [nhds_prod_eq] at drift
  obtain ⟨V,hV,W,hW,dft⟩ := mem_prod_iff.mp drift
  have pos := lt_min good.synch hd
  have calm : ∀ᶠ z in 𝓝 ((0 : ℝ), (0 : S.clock.Color)), ∀ (e : L.Shop) w i,
      Rates.depth v.s z.1 * Real.exp v.R *
        S.clock.speed (S.dial (z.2 + e.val.2) w).color i ≤ min M.t d := by
    simp only [eventually_all]
    intro e w i
    exact ((continuous_const.mul continuous_fst).mul continuous_const |>.mul
      ((continuous_apply i).comp (S.clock.continuous_speed.comp
        ((S.continuous_color w).comp (continuous_snd.add continuous_const))))).continuousAt.eventually
          (ge_mem_nhds (by simpa [Rates.depth] using pos))
  rw [nhds_prod_eq] at calm
  obtain ⟨D,hD,T,hT,c⟩ := mem_prod_iff.mp calm
  obtain ⟨z,pz,b⟩ := Metric.mem_nhds_iff.mp hT
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hD] with ρ p mem
  refine ⟨V,hV,_,lt_min (half_pos pz) (half_pos (half_pos tol)), fun Ω sub δ δh =>
    ⟨pos, mul_pos (Rates.pot_pos ..) p, δh.1, ?_, ?_, ?_⟩⟩
  · linarith only [tol,(le_min_iff.mp δh.2).2]
  · intro e t dist w i
    have memT : t - e.val.2 ∈ T := by
      apply b
      rw [Metric.mem_ball,dist_zero_right, ← dist_eq_norm]
      linarith only [dist,(le_min_iff.mp δh.2).1]
    simpa using @c (ρ,t-e.val.2) ⟨mem,memT⟩ e w i
  · filter_upwards [hW] with x hx g hg
    exact @dft (g,x) ⟨sub hg,hx⟩

variable {i : I} {P : r.poses A i} {y : Bool → l.RootDay L.q.shape}
  {X : Bool → l.Plate L.q.shape false}
  {v : PieSeason} {F₀ : S.Metar}
private lemma adjust (cl : M.Clasp a P y X) (g)
    (off : P.label (a.bay true) = l.geometry.shift (P.label (a.bay false)) g)
    (x b) :
    toAuto (X b).h = (Offset.adel (M.gap g x b))⁻¹ •
      ((Offset.adel x)⁻¹ • P.label (a.bay b)) := by
  cases b
  · simp [gap,cl.base]
  · rw [cl.arm_label,off]
    change _ = _ • (_ • ((Offset.adel g)⁻¹ • _))
    simp [gap,mul_smul]

private lemma bays_tag (a : L.Around d δ r A) (hr : r.Valid U A) :
    ∀ᶠ i in U.f, ∀ z ∈ A.slots,
      TagSynch d (l.dawn L.q.shape).tag ((r.v i).tag z) := by
  refine (eventually_all_finset _).mpr fun z hz => ?_
  have t : r.v0.tag L.base = r.v0.tag z := by
    rw [a.slots] at hz
    rcases Finset.mem_insert.mp hz with rfl|e
    · rfl
    · rw [Finset.mem_singleton.mp e]; exact a.pair0
  have sh : TagSynch d (r.v0.tag z) (l.dawn L.q.shape).tag := by
    rw [← t]; exact a.shallow
  have ev : ∀ᶠ i in U.f, TagSynch d ((r.v i).tag z) (r.v0.tag z) :=
    eventually_all.mpr fun j => hr.v z hz j d
  exact ev.mono fun _ e => (e.trans sh).symm

variable (beam : M.Beam v d δ ρ Ω)
include beam kin det

private lemma beam_one
    (tags : ∀ z ∈ A.slots, TagSynch d (l.dawn L.q.shape).tag ((r.v i).tag z))
    {Q} (pq : Peek P Q) (sp : M.Spot a Ω ρ Q y)
    (cl : M.Clasp a Q y X)
    (e : L.Shop) (b side) (z : A.slots) (ez : z = a.bay b) (t x)
    (ht : Ordered p (q z) side t) (dist : dist t e.val.2 < δ + δ)
    (move : ∀ g ∈ Ω, ∀ b k, ‖(S.move k (M.gap g x b)).val - 1‖ < v.ε)
    (w k j) (hj : j ≤ v.R) :
    (X b).Shines v.s ρ v.ε e.val.2 w k j
      ((((P.pair z).site side).offset x).path (S.dial t w) k j) := by
  subst z
  obtain ⟨g,hg,off⟩ := sp.offset
  let z := a.bay b
  let q' := (r.v i).quake z
  have eq : q'.shape = L.q.shape := a.shape _ (L.slot_mem b)
  have ho : q'.shape.Ordinary := eq.symm ▸ h.ordinary
  have sorted s : (S.dial t w).Sorted p q'.shape s := by
    apply kin.sorted (subset_closure ?_)
    have same : q'.shape.order s = q'.shape.order side := by
      cases s <;> cases side
      exacts [rfl,ho,ho.symm,rfl]
    change Ordered p q'.shape s t
    rw [Ordered,same]
    exact ht
  refine ⟨kin.sane ((((P.pair z).site side).offset x).realized) (sorted side).toReady k j,
    t,_,?_,dist.trans beam.margin,move g hg b k⟩
  let Y : q'.Pair := (Q.pair z).offset x
  have time : ∀ i, Rates.depth v.s ρ * Real.exp j * S.clock.speed (S.dial t w).color i ≤
      min M.t d :=
    fun i => (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr hj) beam.depth.le) (S.clock.speed_pos _ _).le).trans
        (beam.time e t dist w i)
  have r := ray kin eq.symm (cl.presents b) (Y.site false) (adjust cl g off x b)
    beam.depth beam.pos ((tags z z.property).mono (min_le_right ..))
    ((sp.sync b).mono (min_le_left ..)) (sorted false) time k
  have r' := r.trans (kin.wall Y (fun s => (sorted s).toReady) false side k j _)
  obtain ⟨h,hw,qh⟩ := pq.pair z
  have step : ((((P.pair z).site side).offset x).path (S.dial t w) k j).Fully
      ((Y.site side).path (S.dial t w) k j) 1 := by
    dsimp [Y]
    rw [qh]
    exact window_offset_fully kin det hw _ _ _ _ _
  simpa using r'.trans (step.symm _)

def Illuminates (M : Program h K) (a : L.Around d δ r A) (v : PieSeason)
    (Ω : Set (Offset S.n F)) (ρ : ℝ) (i : I) : Prop :=
  ∀ (b : Badge), b ∈ A →
  ∀ e : L.Shop, e.val.1 = b.slot → dist (r.s0.color b.col) e.val.2 ≤ δ →
    ∀ {P Q : r.poses A i} {y X}, Peek P Q → M.Spot a Ω ρ Q y → M.Clasp a Q y X →
    ∀ hb w k j, j ≤ v.R →
      (X (L.lane e)).Shines v.s ρ v.ε e.val.2 w k j
        ((P.site (r.s i) b hb).path (S.dial ((r.s i).color b.col) w) k j)

lemma Beam.illuminates (lie : S.OkLie) (hr : r.Valid U A) (a : L.Around d δ r A) :
    ∀ᶠ i in U.f, M.Illuminates a v Ω ρ i := by
  refine (eventually_all_finset _).mpr fun b hb => ?_
  have side := ((hr.flight.big b hb).side_small (r.x b)).mono_right nhdsWithin_le_nhds
  filter_upwards [bays_tag a hr, hr.keeps_strict,
      side.eventually ((lie.chartAt_ok (r.x b).style).toLocal.near_cube beam.move),
      (hr.s.color b hb).eventually (Metric.ball_mem_nhds _ beam.tol)]
    with i tags strict move dist e es c P Q y X pq sp cl hp
  have pin : P.offset b ∈ (S.chartAt (r.x b).style).cube _ := pq.offset ▸ sp.inside b hb
  exact beam_one kin det beam tags pq sp cl e _ _ ⟨b.slot,hp⟩
    (Subtype.ext ((h.slot_lane e).trans es).symm) _ _ (strict b hb)
    ((dist_triangle ..).trans_lt (add_lt_add_of_lt_of_le (Metric.mem_ball.mp dist) c))
    (move _ pin)

end Program
end OAI.NumberTheory.Langlands.LatticeModifications.Catkin
