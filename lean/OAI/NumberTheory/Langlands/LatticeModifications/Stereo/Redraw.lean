module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.StereoBeacon
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Replay
import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.ReflectionMoves

/-!
# Redrawing conditions through a repeating mission

First reindex to the old appointment, constrained by nested
tracks in the remote case. Unsplice these tracks. The discrepancy
of issuing the new year's prediction at the very end of the tracks
rather than using the old reindexed position tends to zero on the
clock of each fixed old year; consequently this holds even after
division by the old stipend that year. Division by that stipend is
equivalent, by calibration repeated on our new clock, to division by
the actual unit. So this discrepancy doesn't affect earning on the
new appointment.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo

open Filter _root_.Topology Supply PIT Anchor Almanac Emission Cuisine.Tide
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {g : Foundry B S} {s : g.Shop}
  {I J : Type} {W : I → WireSys B.N} {Y : J → WireSys B.N}
  {U : UFrame I} {V : UFrame J}

variable [GenericKit.{0}] [VelocityKit.{0}]
    {M : Meeting S W} {p : I → Shipment} {q : J → Shipment}
    {g₀ : I → ℝ} {c μ ν : ℝ} {b : U.Branch V}
    {f : Face} {Ω : Plaque S}

abbrev Meeting.report (M : Meeting S W) (p : I → Shipment) : Diary M.o M.b W p :=
  ⟨M.run, prospectus ..⟩

variable (good : (M.report p).Good U g₀ c μ)
    (spot : ∀ᶠ i in U.f, InFrame f (p i))
    (same : ∀ᶠ i in U.f, ∀ᶠ j in (b.over i).f, p i = q j)
    [U.CI] [V.CI]

include good spot same

theorem Escrow.copy
    {k : Tracks W (fun _ : J => M.o.sys)}
    {T : J → Terrain M.l (fun _ => M.a)} (e : Escrow f b k M.run T)
    (hq : (prospectus M.o M.b T q).Invests V ν)
    (x : Dispatch S W p) (earned : (M.report p).Reads U Ω x) :
    Tendsto (fun j => g₀ (b.base j) / (T j).unit B.gears (q j).w) V.f (𝓝 c) ∧
      ∃ y, (prospectus M.o M.b T q).Earns V Ω y ∧ Flows b k x y := by
  obtain ⟨φ, base, mirror, rep⟩ := e.reflect good.calib.works
  have eq := (b.assemble (P := fun i j => p i = q j)).mpr same
  have a : ∀ᶠ j in V.f,
      Replay.At f (M.run.site (φ j)) (T j) (p (φ j).1) (q j) := by
    filter_upwards [mirror, b.tendsto.eventually spot, eq] with j m sp e
    rw [base j]
    exact ⟨m, sp, e⟩
  obtain ⟨y, flow, ey⟩ :=
    rep (word p) (word q) (eq.mono fun _ h => congrArg Shipment.w h) x
  refine ⟨(good.calib.rate.comp φ.tendsto).congr' ?_, y,
    Replay.earns a good.redeemed.invests hq earned ey, flow⟩
  filter_upwards [a] with j aj
  simp only [Function.comp_apply, show word p (φ j).1 = (p (φ j).1).w from rfl]
  rw [aj.unit, base]

variable {r : Mission.Run Y M.o M.l (fun _ => M.a)}
    {k : Tracks W Y}

omit [GenericKit.{0}] [VelocityKit.{0}] good spot same [U.CI] in
lemma tracks_near {L : I → Type*} [∀ i, Lattice (L i)] [∀ i, OrderBot (L i)]
    [∀ i, Ranked (L i)] {T : Tariff U L} {x y : ∀ i, L i} {k}
    (hx : T.Tracks x k)
    (t : Tendsto (fun i => rdist (y i) (x i) / T.fee i) U.f (𝓝 0)) :
    T.Tracks y k := by
  have p : T.Paid y := by
    apply hx.1.of_gap (B := 1)
    filter_upwards [t.eventually (gt_mem_nhds zero_lt_one), T.nonneg] with i h a
    exact (div_le_div_of_nonneg_right (gap_le_rdist ..) a).trans h.le
  exact ⟨p, (p.tracks.eq_iff hx).mpr t⟩

theorem Pact.copy {g' c'} (hq : ((M.next r).report q).Good V g' c' ν)
    (e : Pact f b k M.run r)
    (x : Dispatch S W p) (earned : (M.report p).Reads U Ω x) :
    ∃ y, ((M.next r).report q).Reads V Ω y ∧ Flows b k x y := by
  obtain ⟨φ, base, mirror, rep⟩ := e.reflect good.calib.works hq.calib.works
  have eq := (b.assemble (P := fun i j => p i = q j)).mpr same
  obtain ⟨y,z, flow, ez, dist⟩ :=
    (rep (word p) (word q) (eq.mono fun _ h => congrArg Shipment.w h)
      (spot.mono fun _ h => h.w) _ _ good.calib).2 x
  have a : ∀ᶠ j in (r.during V).f,
      Replay.At f (M.run.site (φ j)) (r.site j) (p (φ j).1) (q j.1) := by
    filter_upwards [mirror, (r.down V).tendsto.eventually (b.tendsto.eventually spot),
      (r.down V).tendsto.eventually eq] with j m sp e
    rw [base j]
    exact ⟨m, sp, e⟩
  have hz := Replay.earns a good.redeemed.invests hq.redeemed.invests earned ez
  exact ⟨y, tracks_near hz dist, flow⟩

omit same

omit good spot [VelocityKit.{0}] in
private lemma shadow_heq {W : WireSys B.N} {r : Mission W M.o M.l (fun _ => M.a)}
    {w w' : Sigils} (e : w = w') {x : B.Cuts S W w} {y : B.Cuts S W w'}
    (hx : x ≍ y)
    {z : r.I → M.o.Cuts S w} (hz : r.Shadow x z) :
    ∃ z' : r.I → M.o.Cuts S w', r.Shadow y z' ∧ ∀ u, z u ≍ z' u := by
  subst w'
  rw [eq_of_heq hx] at hz
  exact ⟨_,hz,fun _ => .refl _⟩

theorem Encore.copy {g' c'} {r : Mission.Run W M.o M.l (fun _ => M.a)}
    {q : I → Shipment}
    (same : ∀ᶠ i in U.f, p i = q i)
    (hq : ((M.next r).report q).Good U g' c' ν)
    (e : Encore f U M.run r)
    {x : Dispatch S W p} (earned : (M.report p).Reads U Ω x)
    {y : Dispatch S W q} (eq : ∀ᶠ i in U.f, x i ≍ y i) :
    ((M.next r).report q).Reads U Ω y := by
  let n := M.run.lifted x
  have h : ∀ᶠ i in U.f, ∃ φ : (r i).I → (M.run i).I,
      ∃ z : (r i).I → M.o.Cuts S (q i).w,
        Tendsto φ (r i).U.f (M.run i).U.f ∧ (r i).Shadow (y i) z ∧
        ∀ᶠ j in (r i).U.f, n ⟨i,φ j⟩ ≍ z j ∧
          Replay.At f (M.run.site ⟨i, φ j⟩) (r.site ⟨i,j⟩) (p i) (q i) := by
    filter_upwards [e, same, spot, eq, good.calib.works.takes x]
      with i he s sp eq xl
    obtain ⟨φ,m,rp⟩ := he
    obtain ⟨z,zl,ze⟩ := shadow_heq (congrArg Shipment.w s) eq
      (rp _ _ _ xl)
    refine ⟨φ,z,φ.tendsto,zl,?_⟩
    filter_upwards [m] with j mj
    exact ⟨ze j, mj, sp, s⟩
  have : ∀ i, Nonempty (M.run i).I := fun i => (M.run i).U.nonempty
  obtain ⟨φ,hφ⟩ := U.eventually_exists.mp h
  obtain ⟨z,hz⟩ := U.eventually_exists.mp hφ
  let θ : (r.during U).Reindex (M.run.during U) := {
    toFun j := ⟨j.1, φ _ j.2⟩
    tendsto' := by
      intro a ha
      change (∀ᶠ i in U.f, ∀ᶠ u in (M.run i).U.f, (⟨i,u⟩ : M.run.Log) ∈ a) at ha
      change (∀ᶠ i in U.f, ∀ᶠ u in (r i).U.f, (⟨i,φ i u⟩ : M.run.Log) ∈ a)
      filter_upwards [ha,hz] with i hi zi
      exact zi.1.eventually hi
  }
  have t : r.Takes U y (fun a => z a.1 a.2) :=
    hz.mono fun _ h => h.2.1
  apply (hq.reads_take t).mpr

  have a : ∀ᶠ j in (r.during U).f, n (θ j) ≍ z j.1 j.2 ∧
      Replay.At f (M.run.site (θ j)) (r.site j) (p (θ j).1) (q j.1) := by
    apply U.eventually_bind.mpr
    exact hz.mono fun _ h => h.2.2
  exact Replay.earns (φ := θ) (μ := μ) (ν := ν) (x := n)
    (a.mono fun _ h => h.2) good.redeemed.invests hq.redeemed.invests earned
    (a.mono fun _ h => h.1)

end OAI.NumberTheory.Langlands.LatticeModifications.Stereo
