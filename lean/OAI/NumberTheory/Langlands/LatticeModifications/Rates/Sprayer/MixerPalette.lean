module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Sprayer.ArchLift
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Glaze.ThermalCost
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.MixerAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Ink.InkZoom
public import OAI.NumberTheory.Langlands.LatticeModifications.Length
public import OAI.NumberTheory.Langlands.Fr.FramedAPI
public import OAI.NumberTheory.Langlands.Digit.API
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Sheet.FeeState
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Theory
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PhysicalEmit
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# The mixer at one resolution

Assemble:

* `FeeState` for exact bill comparison, including glass calculation,
* `ThermalCost` for thermal pricing through compression using rowwise patch budgets,
* `ArchLift` and `Buoy` for executing the two arch gates on compressed
  packets (the only actual gate choices).

The remaining numerical and estimation problem is `Palette`, including
upstream prerequisites for fired patches. No additional conditions on
the trajectory environments.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Sprayer

open EN Compression Glaze Real ArithmeticIntersections.Meters

variable {ρ ι : Type} [Fintype ι] [Fintype ρ] (S : Sprayer ρ ι)

/-- Purely size and activation prerequisites for this mixer. -/
structure Palette (C η : ℝ) : Prop where
  dry : S.Dry (η/2)
  card : Fintype.card ρ ≤ C
  short : log (Nat.card S.label) ≤ C
  both : 2*(Ink.zoom S.s).lg^12 ≤ C
  smoke : (Ink.zoom S.s).soot + (Ink.zoom S.s).lg^11 ≤ C
  fire : Fired (Ink.zoom S.s)
  ripe : ∀ i, RipeAt (Ink.zoom S.s) (body S.s) (S.fineMsg i)
  size : PatchSize C ((Ink.zoom S.s).lg ^ 220) (Ink.zoom S.s).smoke η
  errors : ∀ u : ℝ, 0 < u →
    let T := cap S.s ^ 6 * u
    let d := depth S.s u
    0 ≤ T ∧ T < d ∧ drift C T d η ≤ u * (pot S.s 0.003)⁻¹

private lemma local_gate (B : Matrix ρ ρ ℚ) (F : Sheet.Swatch ρ ι) :
    Mixer.Routed B (S.gate B F) where
  localize s hs x y hy i hi :=
    (S.stencil B F).spray_congr x y i (hy _ hi) fun j h =>
      hy _ ((hs _ _ (stencil_active _ _ _ h).2).mp hi)
  idle i hi x := (S.stencil B F).spray_fix x i fun j => by
    by_contra h
    have a := stencil_active _ _ _ h
    exact a.2 (hi j a.1).1

section

variable {S} {C η : ℝ} (k : S.Palette C η)
  [DecidableEq ι] {p : Nat.Primes}
  {H : Geo finiteKit} {P : PhysicalModel p H} {w : ℝ} (ok : Player P w)
  {v : ρ → Sheet p ι} {d : ℝ}
  (hv : ∀ i, ∃ T₀, (v i).Valid S.s d T₀)

private abbrev bay (X : Sheet p ι) : Traj.Env p ι := ⟨X.T.Λ, X.g, X.b⟩

private abbrev stamps (v : ρ → Sheet p ι) :=
  Mark.pi fun i => (v i).mark

include k hv

private lemma patch (i) :
    Patch (S.fineMsg i) (v i).mark (100 * body S.s)
      ((Ink.zoom S.s).lg ^ 220) (Ink.zoom S.s).smoke := by
  obtain ⟨_,h⟩ := hv i
  exact k.fire.patch (k.ripe i) (E := bay (v i)) h.bounds.le ⟨h.thick_g,h.thick_b⟩

private lemma calibrate [ShellBaseAPI] (z : ρ → ℝ) (a : ℝ) :
    a + Mixer.Baseline ι S.t S.s H w S.level z =
      a + (∑ i, z i * (v i).digitRate) +
        ∑ i, z i * backLen H w (S.fineMsg i) (v i).mark.J := by
  rw [add_assoc, ← Finset.sum_add_distrib]
  refine congrArg (a + ·) (Finset.sum_congr rfl fun i _ => ?_)
  obtain ⟨_,h⟩ := hv i
  have hrate := (bay (v i)).rate_eq (T := (v i).T) rfl
  rw [h.sane.mean, zero_add] at hrate
  change (v i).digitRate = _ at hrate
  change z i * (S.fineMsg i).net H w = _ +
    z i * backLen H w (S.fineMsg i) (bay (v i)).dest.J
  rw [(bay (v i)).backLen_eq (k.ripe i).valid, hrate]
  ring

include ok

private lemma run [StructuralAPI] (hd : 0 ≤ d) :
    OK w S.post (stamps v) d (Sheet.colorPoints v P d) ∧
    Mixer.run P S.level v d (t := S.t) (s := S.s) =
      compress S.post (stamps v) d (Sheet.colorPoints v P d) := by
  let x i := (bay (v i)).point P (v i).T.M d
  have ok_i i : OK w (S.fineMsg i) (bay (v i)).dest d (x i) := by
    obtain ⟨_,h⟩ := hv i
    exact (k.fire.shell ok (k.ripe i)).toPlayLaws.ok _ (k.ripe i).valid hd h.bounds
  obtain ⟨o,e,_⟩ := StructuralAPI.pi ok.good hd (m := S.fineMsg) (fun _ => rfl) ok_i
  refine ⟨o, Eq.trans ?_ e.symm⟩
  refine congrArg (tensPi (.fpi _)) (funext fun i => ?_)
  obtain ⟨_,h⟩ := hv i
  exact (k.fire.shell ok (k.ripe i)).toPlayLaws.played_eq (bay (v i))
    (k.ripe i).valid hd h.bounds

/-- Both column matrices in a sheet give thick period windows. Their
relative index (digit size) thus inherits a bound. -/
private lemma short_digit :
    shortLabels (fun i => (v i).tileLab.lab) C := by
  intro i
  obtain ⟨_,h⟩ := hv i
  have sh := k.fire.shell ok (k.ripe i)
  have t := sh.thick_base (E := bay (v i)) ⟨h.thick_g, h.thick_b⟩
  have b := sh.thick_base (E := ⟨(v i).T.Λ, (v i).b, (v i).b⟩) ⟨h.thick_b, h.thick_b⟩
  dsimp [bay, Traj.Env.base] at t b
  rw [Period.logVol_atP] at t b
  change log (Nat.card (Period.Rel _ _)) ≤ C
  rw [Period.log_card_rel h.bounds.le]
  refine le_trans ?_ k.both
  linear_combination (abs_le.mp t).2 + (abs_le.mp b).1

private lemma run_radius (hd : 0 < d) :
    dist (Mixer.run P S.level v d (t := S.t) (s := S.s)) 0 ≤ C*d*√w := by
  have hC := k.size.nonneg.trans k.size.small
  have hw := ok.good.pos.le
  apply le_of_sq_le_sq _ (by positivity)
  rw [Mixer.run, ← tensPi_zero (.fpi _), dist_tensPi, mul_pow, sq_sqrt hw]
  calc
    _ ≤ ∑ _i : ρ, C*d^2*w := Finset.sum_le_sum fun i _ => by
      obtain ⟨_,h⟩ := hv i
      have hb : (v i).T.Bounded (body S.s) :=
        ⟨d, hd, _, _, h.bounds, h.thick_g, h.thick_b⟩
      have sh := k.fire.shell ok (k.ripe i)
      have e := (abs_le.mp (sh.norm_sq hb hd.le)).2
      rw [h.sane.mean, add_zero, sub_le_iff_le_add, ← add_mul, ← add_mul] at e
      exact e.trans (by gcongr; exact (add_le_add le_rfl sh.disp.2).trans k.smoke)
    _ ≤ C*(C*d^2*w) := by simpa using mul_le_mul_of_nonneg_right k.card (by positivity)
    _ = _ := by ring

private lemma estimate [DecidableEq ρ] [ShellBaseAPI]
    [Digit.API] [Fr.API p] [PatchAPI]
    {y : State H S.envelope}
    {B : Matrix ρ ρ ℚ} {f : Sheet.bundleRel v ≃+ Sheet.bundleRel v}
    (pair : Sheet.Glazed v B f)
    (sim :
      let x := push (Sheet.colorGate v f) (Sheet.colorPoints v P d)
      OK w S.post (stamps v) d x ∧ dist y (compress S.post (stamps v) d x) ≤ η*d*√w)
    {z : ρ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hd : T < d)
    (hz : ∀ i, z i ∈ Set.Icc 0 T)
    (fee : RaySteam.Fee) (hy : dist y 0 ≤ C*d*√w) :
    |response y d 0 (Mixer.temperature H z) -
      w * (Sheet.bill v B z + Mixer.Baseline ι S.t S.s H w S.level z)| ≤
      w * drift C T d η := by
  have hp := hT.trans_lt hd
  rw [calibrate k hv]
  have price := pair.charge ok.model hv hz hp.le hd
  refine compressed_response ok.good k.size (patch k hv) (fun _ => rfl)
    (fun _ => k.short) k.card hT hp hz sim.1.caps sim.2 fee ?_ (short_digit k ok hv) hd.le hy price
  rw [← Sheet.read_tinted ok.model hv f hp.le]
  have h := ((Sheet.tinted_ray hv f).window ⟨hp.le,le_rfl⟩).valid
  exact ((ok.model.emulates (Sheet.tilePack v)).emit h h).mpr ((Sheet.bundleG v).gap_self h)

end

/-- Deterministic mixer, under upstream interfaces. -/
lemma Palette.works [DecidableEq ρ] [DecidableEq ι]
    [RealAPI] [ReadAPI] [StructuralAPI] [ShellBaseAPI]
    [Digit.API] [∀ p : Nat.Primes, Fr.API p] [PatchAPI]
    {S : Sprayer ρ ι} {C η : ℝ} (k : S.Palette C η) (f : RaySteam.Fee) :
    Mixer.Works (ι := ι) (t := S.t) (s := S.s) S.level S.gate where
  routed _ F := local_gate _ _ F
  fee ok u up z hz v hv _ _ _ _ hb hb' ready late := by
    intro d
    obtain ⟨hT, hd, err⟩ := k.errors _ up
    have hp := hT.trans_lt hd
    have wet := ready.wet ⟨hb.diagonal,hb.step⟩
    have wet' := late.wet ⟨hb'.diagonal,hb'.step⟩
    have a := k.dry.buoy _ ready wet
    have b := k.dry.buoy _ late wet'
    obtain ⟨o,e⟩ := run k ok hv hp.le
    have sim := a.twice b rfl o
    have est := estimate k ok hv (wet.glazed.seq wet'.glazed) sim hT hd hz f (by
      rw [dist_push_zero, dist_push_zero, ← e]
      exact run_radius k ok hv hp)
    rw [e, mul_assoc _ u]
    exact est.trans (mul_le_mul_of_nonneg_left err ok.good.pos.le)

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Sprayer
