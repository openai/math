module

public import OAI.NumberTheory.Transcendence.Schanuel.PathProfiles.SiteStates
public import OAI.NumberTheory.Transcendence.Schanuel.PathProfiles.Travel
public import OAI.NumberTheory.Transcendence.Schanuel.Swap.Comparison
import OAI.NumberTheory.Transcendence.Schanuel.PathProfiles.Measurement
import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.RecordBounds
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Permutation

/-!
# Synchronization of site measurements

Combine simultaneous representatives with the return estimates to obtain a family
of states that satisfies the calibration conditions along the path.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.PathProfiles

open Circuit CAT Presentation Calibration Pairing Swap Leakage Growth Holonomy PathTransport MovingFlags Specialization
open Filter Topology
open scoped PathTransport.Speed Alphabet

section
variable {p : Plan} {f : SelectedScales p} {E : StateFamily f}
  {Br : f.I → p.P → Broadcast} {A : f.I → p.P → StateSpace}

section
/-! ## Recording objects

`AsymptoticImage`: state families representing a measured object up to
vanishing error in distance, with user-chosen label identification.
-/

variable [StateSpace.Facts] [Recenter.Laws] (T : Relay f E Br A) (s : p.P)
  {U V : ∀ i, ThermalReg (p.sky (f.n i))}
  {X Y : f.I → Type}
  [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)]
  [∀ i, Alphabet (Y i)] [∀ i, AddCommGroup (Y i)]

def AsymptoticImage (g : ∀ i, (p.pattern (f.n i)).block (X i) ⇝ U i)
    (a : LimitState ((f.venue A).batch s) X) (x : ∀ i, StateLimit (E i s) (U i)) : Prop :=
  ∃ r : StateFamily ((f.venue A).batch s) X, StateFamily.Caps 0 1 r ∧ r.Represents a ∧
    Tendsto (fun i => dist (x i) (run (g i) ((T i s).record (r i)))) f.V (𝓝 0)

variable {T s}
variable {g : ∀ i, (p.pattern (f.n i)).block (X i) ⇝ U i}
  {h : ∀ i, (p.pattern (f.n i)).block (Y i) ⇝ V i}
  {a : LimitState ((f.venue A).batch s) X} {b : LimitState ((f.venue A).batch s) Y}
  {x : ∀ i, StateLimit (E i s) (U i)} {y : ∀ i, StateLimit (E i s) (V i)}

lemma AsymptoticImage.pack (hx : AsymptoticImage T s g a x) (hy : AsymptoticImage T s h b y) :
    AsymptoticImage T s (fun i => invG ((p.pattern (f.n i)).zip (X i) (Y i)) ⨟ g i ⨷ h i)
      (a.pack b) (fun i => x i ⊠ y i) := by
  obtain ⟨r,rc,ra,d⟩ := hx
  obtain ⟨u,uc,ub,d'⟩ := hy
  refine ⟨_,rc.pack uc,ra.pack ub,?_⟩
  have ht := d.add d'
  rw [add_zero] at ht
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [rc,uc] with i p q
  rw [StateFamily.pack, (T i s).record_pack p q, run_seq, run_inv, run_par]
  exact dist_pack_le (x i) _ (y i) _

lemma AsymptoticImage.close_run (hx : AsymptoticImage T s g a x) (hy : AsymptoticImage T s h b y)
    (e : ∀ i, X i ≃+ Y i)
    (eq : a.relabel (fun i => (e i).toEquiv) = b)
    {k : ∀ i, U i ⇝ V i}
    (co : ∀ i, g i ⨟ k i = (p.pattern (f.n i)).embed (e i).toEquiv ⨟ h i)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in f.V, dist (run (k i) (x i)) (y i) ≤ ε := by
  subst b
  obtain ⟨r,rc,ra,d⟩ := hx
  obtain ⟨u,uc,ub,d'⟩ := hy
  have ht := (d.add d').add (ra.tendsto_record f (fun i => T i s) (.addEquiv e) ub rc uc)
  simp only [add_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds hε)] with i hi
  refine (dist_triangle4_right _ _
    (run (k i) (run (g i) ((T i s).record (r i))))
    (run (h i) ((T i s).record (u i)))).trans ?_
  rw [dist_run, ← run_seq, co, run_seq, dist_run]
  exact hi

lemma AsymptoticImage.close (hx : AsymptoticImage T s g a x)
    {a'} {x'} (hx' : AsymptoticImage T s g a' x') (eq : a = a') {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in f.V, dist (x i) (x' i) ≤ ε := by
  subst a'
  have id (i) : (p.pattern (f.n i)).embed (AddEquiv.refl (X i)).toEquiv = idG := by
    door!
    intros; rfl
  refine (hx.close_run hx' (fun _ => .refl _) a.relabel_refl
    (k := fun _ => idG) (fun i => by rw [id, seq_id, id_seq]) hε).mono fun i hi => ?_
  rwa [run_id] at hi

end

/-! ## The lamp, diameter and tail estimates

`torch` is the lamp, `fire` its on state, `amount` the limit of
squared distance to cold. `stampAt` is the readout of the record,
as in `SiteStates.card`. For this state, squared distance to cold
is bounded by rescaled length, balanced to match the lamp in
the macroscopic limit.
Both have tail estimates by the general Lamp and recording APIs.
-/

variable {P : Pole} {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {N R : ℕ} {η : ℝ} {S : LogScale f.V}

variable (p d ι R) in
def torch : Lamp (pathRack d ι (band p R)) :=
  busLamp p (band p R) (fun n => WeightCut.radius R (p.K n)) (Ix d ι)

lemma torch_valid : (torch p d ι R).Valid p :=
  busLamp_valid _ _ _ _ (p.sized_bandRack _ ((fitsBand p R).width_bound _))

variable (f d ι R) in
abbrev see (i : f.I) := p.readout (ticker d ι (band p R)) (f.n i)

variable (d ι R) in
def amount : ℝ := 2 * ((R : ℝ) * Fintype.card (Ix d ι))

variable (E d ι R) in
abbrev fire (s : p.P) (i : f.I) := (torch p d ι R).on p (f.n i) (E i s)

variable (E d ι R) in
lemma torch_length (s : p.P) :
    Tendsto (fun i => dist (fire E d ι R s i) (StateLimit.cold _ _) ^ 2)
      f.V (𝓝 (amount d ι R)) := by
  refine ((((WeightCut.radius_tendsto R).comp f.K_grows).mul_const
    (Fintype.card (Ix d ι) : ℝ)).const_mul (2 : ℝ)).congr fun i => ?_
  rw [fire, torch, (eq_div_iff (p.log_K_pos _).ne').mpr (busLamp_dist_sq ..),
    band, WeightCut.band, Nat.add_sub_cancel, ComplexDigits.width_eq, Nat.card_eq_fintype_card,
    Function.comp_apply]
  ring

variable (f d ι R) in
abbrev photo (i : f.I) := ticker d ι (band p R) (f.n i)

variable [Recenter.Laws] (T : Relay f E Br A) {s : p.P}

def stampAt {i} (x : A i s (photo f d ι R i)) :=
  run (see f d ι R i) ((T i s).record x)

omit [Recenter.Laws] in
lemma see_cold (i : f.I) :
    run (see f d ι R i) (StateLimit.cold (E i s) _) = StateLimit.cold _ _ :=
  StateLimit.run_cold ..

variable [StateSpace.Facts]

lemma stamp_length {i : f.I} {x : A i s (photo f d ι R i)} (hx : StateSpace.Caps 0 1 x) :
    dist (stampAt T x) (StateLimit.cold _ _) ^ 2 ≤ f.scale.weight i * (A i s).length x := by
  have cold : (T i s).record ((A i s).anchor (photo f d ι R i) 0) =
      StateLimit.cold _ _ := by
    rw [(T i s).record_anchor _ le_rfl, Pattern.ghz, mul_zero, ThermalSystem.ghz_zero]
    rfl
  rw [stampAt, ← see_cold, dist_run, ← cold,
      (T i s).dist_record_sq hx (StateSpace.caps_anchor _ le_rfl zero_le_one)]
  apply mul_le_mul_of_nonneg_left _ (f.scale.nonneg i)
  simpa only [sub_zero, zero_mul, one_mul] using hx.dist_lower

variable {F : ∀ s, Measurement ((f.venue A).batch s) (ramp f) S N R η}
variable {X : SiteStates f A P d ι (band p R)}

lemma SiteStates.Valid.tail [∀ i s, (E i s).Buffered] (hx : X.Valid F) (ε : ℝ) (hε : 0 < ε) :
    ∃ r > 0, ∀ s (x : Node f P ι), ∀ᶠ i in f.V,
      tailNorm (StateLimit.cold _ _) ((X.card T).join (torch p d ι R) x i s) r ≤ ε := by
  obtain ⟨L,l⟩ := (torch_valid (p := p) (d := d) (ι := ι) (R := R)).fee
  obtain ⟨W,w⟩ := (fitsBand p R).width_bound (Ix d ι)
  obtain ⟨r,pos,low⟩ := exists_gt (max 0 ((L + 400 * W) / ε)) |>.imp fun _ => max_lt_iff.mp
  refine ⟨r + r, add_pos pos pos, fun s x => ?_⟩
  filter_upwards [f.tendsto.eventually l, f.tendsto.eventually w] with i li wi
  let c := StateLimit.cold (E i s) ((bandRack (ticker d ι (band p R))).post p (f.n i))
  rw [SiteReadout.join, ← StateLimit.pack_cold]
  refine (tailNorm_pack_le c _ c _ pos.le pos.le).trans ?_
  apply le_of_mul_le_mul_left _ pos
  rw [mul_add]
  refine (add_le_add (li (E i s) r) ?_).trans ((div_lt_iff₀ hε).mp low).le
  unfold c
  rw [SiteStates.card, ← see_cold, tailNorm_run (X := StateLimit (E i s)) (see f d ι R i)]
  refine ((T i s).tailNorm_record (hx.cap ..) r).trans ?_
  rw [one_pow, mul_one]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (p.log_K_pos _)).mpr wi) (by positivity)

/-! ## States seen at sites -/

variable (f d ι R) in
abbrev scopeWire (i : f.I) := (pathRack d ι (band p R)).post p (f.n i)

-- Use without_expected_type below as a performance hint,
-- helping with expected-object vs geometry-measurement unification.
variable (s F) in
/-- An observation. Used for both interpolation disks and
individual site samples. The eventual upper bound `length`
lets us read off bounds by constants and by lamp. -/
structure SiteEstimate (t : f.I → Holonomy.Site P ι)
    (y : ∀ i, StateLimit (E i s) (scopeWire f d ι R i)) : Prop where
  gentle : ControlledProfile (ramp f) d t
  main : AsymptoticImage T s (see f d ι R) (without_expected_type body d (F s) t) y
  length {D : f.I → ℝ} {m : ℝ} (hd : Tendsto D f.V (𝓝 m)) (hm : amount d ι R < m) :
    ∀ᶠ i in f.V, dist (y i) (StateLimit.cold _ _) ^ 2 ≤ D i

variable (size : ∀ j : Ix d ι, deg j ≤ N) {t : f.I → Holonomy.Site P ι}

include size in
lemma sight (ht : ControlledProfile (ramp f) d t)
    {x : StateFamily ((f.venue A).batch s) (photo f d ι R)}
    (cap : ∀ i, StateSpace.Caps 0 1 (x i)) (showing : x.Represents (without_expected_type body d (F s) t)) :
    SiteEstimate T s F t (fun i => stampAt T (x i)) where
  gentle := ht
  main := ⟨x,.of_forall cap,showing,tendsto_const_nhds.congr fun _ => (dist_self _).symm⟩
  length hd hm := by
    have len := showing.length_eq.trans (body_length (F s) size ht)
    have upper := (f.scale.eval_tendsto_iff.mp len).eventually_lt hd hm
    exact upper.mono fun i hi => (stamp_length T (cap i)).trans hi.le

include size in
lemma SiteStates.Valid.sightAt (hx : X.Valid F) (s) {r} (ht : Tendsto t f.V (𝓝 r)) :
    SiteEstimate T s F t (fun i => X.card T i s (t i) r) :=
  sight T size (calm ht) (fun _ => hx.cap ..) (hx.represents s ht)

variable {T}
variable {y : ∀ i, StateLimit (E i s) (scopeWire f d ι R i)}
variable {ε : ℝ}

include size in
lemma SiteEstimate.close (ht : SiteEstimate T s F t y) {t' y'} (ht' : SiteEstimate T s F t' y')
    {r} (h : Tendsto t f.V (𝓝 r)) (h' : Tendsto t' f.V (𝓝 r))
    (shy : RapidlyClose (ramp f) t t') (hε : 0 < ε) :
    ∀ᶠ i in f.V, dist (y i) (y' i) ≤ ε :=
  ht.main.close ht'.main (body_stable (F s) size h h' shy) hε

lemma SiteEstimate.bound (ht : SiteEstimate T s F t y) :
    ∀ᶠ i in f.V, dist (y i) (StateLimit.cold _ _) ≤ √(amount d ι R + 1) :=
  (ht.length tendsto_const_nhds (lt_add_one _)).mono fun _ h => Real.le_sqrt_of_sq_le h

variable [DigitScale.Facts]

-- Thermal correspondence with the trivial-profile measurement.
lemma radiates_fire :
    AsymptoticImage T s (see f d ι R) (without_expected_type hood d ι (F s))
      (fire E d ι R s) := by
  obtain ⟨x,represents,cap⟩ := (hood_band (d := d) (ι := ι) (F s)).exists_everywhere
  refine ⟨x,.of_forall cap,represents,?_⟩
  rw [hood_step] at represents
  exact busLamp_record f (fun i => T i s) _ _ _ (.of_forall cap) represents

variable (f d ι R) in
abbrev peer (i : f.I) :=
  invG ((p.pattern (f.n i)).zip (photo f d ι R i) (photo f d ι R i)) ⨟
    see f d ι R i ⨷ see f d ι R i

lemma SiteEstimate.joint (ht : SiteEstimate T s F t y) :
    AsymptoticImage T s (peer f d ι R) (without_expected_type cloth d (F s) t)
      (fun i => fire E d ι R s i ⊠ y i) :=
  (radiates_fire (F := F)).pack ht.main

include size in
lemma SiteStates.Valid.joint (hx : X.Valid F) (x : Node f P ι) :
    AsymptoticImage T s (peer f d ι R) (without_expected_type cloth d (F s) x.site)
      (fun i => (X.card T).join (torch p d ι R) x i s) :=
  (hx.sightAt T size s x.tendsto).joint

/-! ## Returns, interpolation and the calibration loop -/

include size

variable (T)

variable (d ι R) in
def breadth := √(amount d ι R + 1) + √(amount d ι R + 1)

lemma SiteEstimate.report (ht : SiteEstimate T s F t y) (hx : X.Valid F) :
    TravelEstimate (X.card T) (torch p d ι R) s (breadth d ι R) t
      (fun i => fire E d ι R s i ⊠ y i) where
  diameter x := by
    filter_upwards [ht.bound, (hx.sightAt T size s x.tendsto).bound] with i a b
    rw [SiteReadout.join, dist_pack_left]
    exact (dist_triangle_right ..).trans (add_le_add a b)
  home x h shy _ hε := by
    filter_upwards [ht.close size (hx.sightAt T size s x.tendsto) h x.tendsto shy hε] with i hi
    rw [SiteReadout.join, dist_pack_left]
    exact hi
  twist x j a t' h shy mon _ hε := by
    simp only [dist_comm (fire _ _ _ _ _ _ ⊠ _)]
    refine (hx.joint size x).close_run ht.joint (fun i => pairAdd d _ j (a i)) ?_ ?_ hε
    · have q := relabel_pairAdd (F s) size (calm h) ht.gentle j a mon
      rw [cloth,body_stable (F s) size h x.tendsto shy] at q
      exact q
    · intro i
      door!
      intros
      rfl

lemma SiteStates.Valid.passage (hx : X.Valid F) (s) :
    Passage (X.card T) (torch p d ι R) s (breadth d ι R) := by
  intro k safe
  obtain ⟨r,hol,cap,represents⟩ := bodyDisc (F s) size safe
  refine ⟨fun i z => fire E d ι R s i ⊠ stampAt T (d := d) (ι := ι) (R := R) (r i z),
    fun i => ?_, fun w => ?_⟩
  · exact (WHolo.const _ _).map₂
      (((T i s).wholo_record (hol i) (cap i)).map (PreservesInterpolation.wMap_run (see f d ι R i))) PreservesInterpolation.wMap_pack
  · exact (sight T size (safe.calm w) (fun i => cap i _ (w i).2) (represents w)).report T size hx

theorem SiteStates.Valid.contract [∀ i s, (E i s).Kit] [HasMarkedCover] [CauchyBound] [ShearLaws]
    (diskCalibration : DiskCalibration) (well : DiskReturn.PathReturns)
    (hx : X.Valid F) :
    Contract (fun i s => (E i s).pal) (torch p d ι R) (X.card T) where
  valid := torch_valid
  length s _ _ ht ε hε :=
    (hx.sightAt T size s ht).length ((torch_length E d ι R s).add_const ε)
      (lt_add_of_pos_right _ hε)
  stable s _ _ _ ht hu shy _ :=
    (hx.sightAt T size s ht).close size (hx.sightAt T size s hu) ht hu shy
  tail := hx.tail T
  cable s x u v green _ hε := by
    have st := hx.joint (T := T) (s := s) size x
    refine st.close_run st (fun i => cableAdd _ u v)
      (relabel_cable (F s) size (calm x.tendsto) u v green) ?_ hε
    intro i
    door!
    intros
    rfl
  mirror s x _ hε := by
    have st := hx.joint (T := T) (s := s) size x
    refine st.close_run st (fun i => mirrorAdd d ι _) (relabel_mirror (F s)) ?_ hε
    intro i
    door!
    intros
    rfl
  travel s := by
    refine (hx.passage T size s).travel diskCalibration well (fun i s => (E i s).tailed) ?_ ?_
    · unfold breadth amount
      positivity
    · intro ε hε
      obtain ⟨r,h,t⟩ := hx.tail T ε hε
      exact ⟨r,h,t s⟩

end

public theorem Synchronization.of_estimates [DigitScale.Facts] [HasMarkedCover] [CauchyBound] [ShearLaws]
    (diskCalibration : DiskCalibration) (well : DiskReturn.PathReturns) : Synchronization := by
  constructor
  intro P d ι _ _ p f E Br A _ _ _ T N R η S F size
  choose x cap represents using
    fun s (r : Holonomy.Site P ι) => body_near (F s) size r
  let X : SiteStates f A P d ι (band p R) := fun i s t r => x s r i t
  have hx : X.Valid F := ⟨fun _ _ _ _ => cap .., fun _ _ _ ht => represents _ _ _ ht⟩
  exact ⟨X,hx,_,hx.contract T size diskCalibration well⟩

end OAI.NumberTheory.Transcendence.Schanuel.PathProfiles
