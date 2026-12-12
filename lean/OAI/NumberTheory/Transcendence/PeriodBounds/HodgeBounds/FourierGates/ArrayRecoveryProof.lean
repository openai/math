module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.ArrayRecovery
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.AmplifiedTestsProof
public import OAI.NumberTheory.Transcendence.VolumeComparison.Concentration.BoundedTests
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.WindowScheduleOps
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.FourierActionProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.FourierRealizationProof
import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.ValidEvaluation
import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.Rate

/-!
# ArrayRecovery proof, from the K4 recovery interface

Uses the specific `Concentration` ticket for a finite set of row tests, fixed
window count. Solves for parameters. Interface `Echo`: once a ticket
clears, we can find stamped phases with test distance near the center.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
open scoped OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence.Schanuel Presentation VolumeComparison Puiseux Concentration PriceSelection Filter

variable {K Pkt : Type} [Field K] [NumberField K]
variable {D : PD K Pkt}

namespace HodgeEstimate

variable [InterpolationSystem] {c : HodgeEstimate K}

/-- This ear is stamped. -/
@[expose] def Admitted (t : Ticket D Spin) (e : c.PacketGrid) :=
  ∃ v : Draw D, Matches e.F v ∧ e.σ = v.σ ∧ t.Stamped v e.t

@[expose] def gauge (e : c.PacketGrid) : ℝ := e.optic.gauge / uMac c.k c.n

@[expose] def Repeats (c : HodgeEstimate K) (t : Ticket D Spin) (C' L ε : ℝ) :=
  ∀ d, c.j.Near t c.k c.n c.N C' L ε d →
    ∃ e : c.PacketGrid, Admitted t e ∧ |gauge e - d| ≤ 40 * ε

end HodgeEstimate

class Echo : Prop where
  hear [InterpolationSystem] (C' L βmax ε : ℝ) :
    0 < C' → 1 ≤ L → βmax < 1 → 0 < ε →
      ∃ H θ : ℝ, 0 < H ∧ 0 < θ ∧ ∀ᶠ k : ℝ in atTop,
        ∀ {K Pkt : Type} [Field K] [NumberField K] (D : PD K Pkt)
          (t : Ticket D Spin) (c : HodgeEstimate K) (β : ℝ),
          c.k = k → c.a.S true = k ^ β → β ≤ βmax →
          c.w.Fits k (c.a.S true) c.R H θ D.U tick →
          c.ε = ε/2 → c.Repeats t C' L ε

namespace HodgeEstimate

section
omit [NumberField K]

lemma mac_pos (c : HodgeEstimate K) : 0 < uMac c.k c.n :=
  div_pos c.pos (by positivity)

lemma half_le (c : HodgeEstimate K) : c.R / 2 ≤ uMac c.k c.n :=
  div_le_div_of_nonneg_left c.pos.le (by positivity) (by norm_num)

private lemma gauge_le [InterpolationSystem] {c : HodgeEstimate K} {e e' : c.PacketGrid} {ε : ℝ}
    (h : e.optic.Close e'.optic c.R ε) (he : 0 ≤ ε) :
    |gauge e - gauge e'| ≤ 2 * ε := by
  rw [gauge,gauge,← sub_div,abs_div,abs_of_pos c.mac_pos,div_le_iff₀ c.mac_pos]
  refine h.gauge.trans ?_
  rw [mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀' zero_lt_two).mp c.half_le) he

end

variable {c : HodgeEstimate K}

private lemma good_clear {X : Type} [Fintype X] (a : PrescribedBranch K) (h : 0 ≤ a.S)
    {s : GrowthBudget K a.e} {σ : K →+* ℂ}
    (g : s.Good a.S 1 none σ) (θ : Spin)
    {M : Matrix X X (Puiseux Bool K)} (f : s.Full M) :
    (a.port σ θ).Clear M :=
  Port.Sheltered.clear (Port.sheltered_arch _) ((f.bulk none σ).absolute_arch rfl f.pole
    (r := a.S) ⟨fun _ => (norm_tint ..).le, fun _ _ => norm_tint ..⟩
    (fun j => by simpa using (g j).trans (half_le_self (h j))))

private lemma qualifies {s : GrowthBudget K c.a.e} {i : ℕ} {σ : K →+* ℂ}
    (h : 0 ≤ c.a.S) (f : c.j.Carries i s) (g : s.Good c.a.S 1 none σ) :
    c.r.Gates fun u => ∀ θ, (c.a.port σ θ).Qualified (u i) :=
  have g' : (s.dilate (2 ^ c.M)).Good c.a.S 1 none σ := g
  (c.liftWitness.carries i s f).imp fun _ hu θ =>
    ⟨good_clear _ h g' θ hu.1, good_clear _ h g' θ hu.2⟩

variable [ExpressionTests]

open scoped Classical in
private def bins (c : HodgeEstimate K) (s : Finset ℝ) (i : ℕ) :=
  ((probes s c.R) ×ˢ Finset.univ).image fun z => c.label z.1 i z.2

variable {s : Finset ℝ}

omit [NumberField K] in
private lemma mem_bins {i : ℕ} {t} :
    t ∈ c.bins s i ↔ ∃ v ∈ probes s c.R, ∃ u, c.label v i u = t := by
  simp [bins]

private abbrev qty (s : Finset ℝ) : ℕ := (s.card + 1) * 2

omit [NumberField K] in
private lemma card_bins (c : HodgeEstimate K) (s : Finset ℝ) (i) : (c.bins s i).card ≤ qty s := by
  classical
  unfold bins
  apply Finset.card_image_le.trans
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
  exact Nat.mul_le_mul_right _ ((Finset.card_insert_le ..).trans (Nat.add_le_add_right
    Finset.card_image_le _))

omit [NumberField K] [ExpressionTests] in
private lemma probe_abs {L : ℕ} (hs : ∀ x ∈ s, |x| ≤ L) {v}
    (h : v ∈ probes s c.R) :
    |v.getD 0| ≤ L * c.R := by
  have := c.pos
  rcases Finset.mem_insert.mp h with rfl|h
  · change |(0:ℝ)| ≤ _
    rw [abs_zero]
    positivity
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    rw [Option.getD_some,abs_mul,abs_of_pos this]
    exact mul_le_mul_of_nonneg_right (hs x hx) this.le

variable [Zoom]
variable {L : ℕ} {X : ℝ}

omit [Zoom] [ExpressionTests] in
private lemma envelope {i : ℕ} {b : GrowthBudget K c.a.e}
    (p : tick i * b.pit c.a.S ≤ c.N * c.R) :
    tick i * (b.dilate (2^c.M)).pit c.a.S ≤ c.R * c.fmt L := by
  rw [GrowthBudget.pit_dilate,mul_left_comm]
  refine (mul_le_mul_of_nonneg_left p (Nat.cast_nonneg _)).trans ?_
  rw [mul_comm _ (_ * _), mul_comm (c.N : ℝ), mul_assoc,
    mul_comm (c.N : ℝ), ← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by unfold fmt format; omega)) c.pos.le

omit [NumberField K] [Zoom] [ExpressionTests] in
private lemma factor (M : ℕ) : 1 ≤ (inflation M : ℝ) :=
  Nat.one_le_cast.mpr (show 0 < inflation M by unfold inflation; positivity)

private lemma funded (h : c.j.Setup c.k c.n c.N X) (hs : ∀ x ∈ s, |x| ≤ L) :
    ∀ᶠ i in atTop, ∃ b : GrowthBudget K c.a.e,
      1/c.k + b.delta (tick i) c.R c.a.S ≤ inflation c.M * X ∧
      (∀ t ∈ c.bins s i, t.Ready (c.level i) (overhead c.N c.M L) c.a.S b) ∧
      ∀ t ∈ c.bins s i, ∀ σ, b.Good c.a.S 1 none σ → t.T.Inert c.a.e c.a.S σ := by
  have h0 : 0 ≤ c.a.S := fun j => (h.depth j).le
  filter_upwards [h.price, (c.fit.stage.mono (c.m_le L)).crew] with i hi dim
  obtain ⟨b,bc,bp,bx⟩ := hi
  refine ⟨b.dilate (inflation c.M), ?_, ?_, ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left bx (Nat.cast_nonneg _))
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left (one_div_pos.mpr c.d.hk).le (factor _))
      (b.delta_dilate_le h0 (Nat.one_le_cast.mp (factor _)))
  · intro t ht
    obtain ⟨v,hv,u,rfl⟩ := mem_bins.mp ht
    rw [inflation,GrowthBudget.dilate_mul]
    exact (c.fair v).permit.ready (c.tall _ v (probe_abs hs hv)) dim
      (c.matches_level i) h.depth (envelope bp) (c.carries i b bc v) _
  · intro t ht σ g
    obtain ⟨v,hv,u,rfl⟩ := mem_bins.mp ht
    exact c.inert i σ (qualifies h0 bc g) v _

variable (c s)

private abbrev post (N M L : ℕ) (s : Finset ℝ) (τ : ℝ) :=
  postage (overhead N M L) (qty s) (τ/2) * inflation M

private abbrev bill (D : PD K Pkt) (τ : ℝ) (b : ℕ → GrowthBudget K c.a.e) :=
  ferry c.a.S D c.hk c.n (c.bins s) b (fun (θ : Spin) j => θ j ^ (c.a.e j : ℕ))
    (τ/2) c.w.P

variable {c s} {τ : ℝ}

private lemma ticket [MeanEstimate] (D : PD K Pkt)
    (h : c.j.Setup c.k c.n c.N X) (hs : ∀ x ∈ s, |x| ≤ L) (ht : 0 < τ) :
    ∃ b, (c.bill s D τ b).Printed (hue Bool) (post c.N c.M L s τ * c.w.P * X / D.δ) := by
  obtain ⟨b,hb⟩ := (funded h hs).choice
  refine ⟨b, (printed _ _ _ _ _ _ (hue_pow _) h.depth (half_pos ht)
    (Nat.one_le_cast.mpr (NeZero.pos c.w.P))
    ((hb.filter_mono D.free).mono fun i hi =>
      ⟨Nat.cast_le.mpr (card_bins ..),hi.1,hi.2.1,fun _ h _ _ _ => hi.2.2 _ h _⟩)).weaken ?_⟩
  unfold post
  exact le_of_eq (by ring)

omit [NumberField K] [Zoom] [ExpressionTests] in
private lemma read_cast {t t' : ℝ} {p : ValuationType.arch.Price t} {q : ValuationType.arch.Price t'}
    (r : Regatta Bool K) (g : Port Bool K .arch) (ht : t = t') (hp : HEq p q) :
    r.reading PacketGrid.score g p = r.reading PacketGrid.score g q := by
  subst t'; rw [eq_of_heq hp]

variable [InterpolationSystem] {e e' : c.PacketGrid} {b : ℕ → GrowthBudget K c.a.e} {v : Option ℝ}

private abbrev target (c : HodgeEstimate K) (D : PD K Pkt) (v : Option ℝ) (u : Bool) (i : ℕ) :=
  (c.label v i u).T.target D.roof.bench (RingHom.id K) c.a.e (tick i) c.a.S

omit [Zoom] in
private lemma accurate (h : Admitted (c.bill s D τ b) e)
    (hv : v ∈ probes s c.R) (u : Bool) :
    ∀ᶠ i in D.U, |e.reading v u i - c.target D v u i| ≤ τ/2 * c.R / c.w.P := by
  obtain ⟨d,g,k,h⟩ := h
  filter_upwards [h] with i hi
  have p := hi.2 _ (mem_bins.mpr ⟨v,hv,u,rfl⟩) (e.t i) fun _ => rfl
  rw [PacketGrid.reading, read_cast _ _ (congrFun g.t i) (g.price i)]
  unfold PacketGrid.ports
  rw [k]
  exact p

omit [Zoom] in
private lemma accuracy_match
    (h : Admitted (c.bill s D τ b) e)
    (h' : Admitted (c.bill s D τ b) e') :
    Match e e' s τ := by
  have k : e.F.b.U = D.U := by obtain ⟨_,g,-⟩ := h; exact g.ultra
  have k' : e'.F.b.U = D.U := by obtain ⟨_,g,-⟩ := h'; exact g.ultra
  unfold Match
  rw [k,k']
  refine ⟨Filter.map (fun i => (i,i)) D.U, inferInstance,
    tendsto_map'_iff.mpr tendsto_id, tendsto_map'_iff.mpr tendsto_id, fun v hv u =>
    eventually_map.mpr (((accurate h hv u).and (accurate h' hv u)).mono fun i hi => ?_)⟩
  exact (abs_sub_le ..).trans ((add_le_add hi.1 ((abs_sub_comm ..).trans_le hi.2)).trans_eq
    (by ring))

omit [Zoom] in
private lemma tight {C' L ε : ℝ}
    (re : c.Repeats (c.bill s D τ b) C' L ε)
    (det : Detects c.M c.width ε s τ) (he : 0 < ε) :
    c.j.Tight (c.bill s D τ b) c.k c.n c.N C' L ε := by
  intro d d' h h'
  obtain ⟨e,ha,hb⟩ := re _ h
  obtain ⟨e',ha',hb'⟩ := re _ h'
  have hg := gauge_le (det _ _ _ le_rfl le_rfl (accuracy_match ha ha')) he.le
  rw [abs_sub_comm] at hb
  exact (abs_sub_le ..).trans ((add_le_add hb ((abs_sub_le ..).trans
    (add_le_add hg hb'))).trans (by linarith only [he]))

end HodgeEstimate

private lemma Job.Setup.rate_nonneg {k X : ℝ} {n N : ℕ} {j : Job K} (h : j.Setup k n N X)
    (hk : 2 ≤ k) : 0 ≤ X := by
  obtain ⟨_,s,_,_,hp⟩ := h.price.exists
  exact (add_nonneg (one_div_nonneg.mpr (by linarith))
    (s.delta_nonneg (tick_pos _).le (tickLevel hk n 0).R_pos.le
      (fun t => (h.depth t).le))).trans hp

open HodgeEstimate

theorem ArrayRecovery.of_prerequisites [LiftConstruction] [AmplifiedTests] [ExpressionTests] [MeanEstimate] [Echo] : ArrayRecovery where
  estimate N C' L βmax ε cp hl hβ he := by
    let := zoom
    obtain ⟨H,θ,hh,ht,e⟩ := Echo.hear _ _ _ _ cp hl hβ he
    obtain ⟨M,w,D,cap⟩ := LiftConstruction.make N _ (half_pos he)
    obtain ⟨s,τ,-,hp,det⟩ := AmplifiedTests.detects M w ε Set.univ he (by simp)
    let q := s.sup fun x => ⌈|x|⌉₊
    have hs x (hx : x ∈ s) : |x| ≤ q := Nat.ceil_le.mp
      (Finset.le_sup (f := fun x => ⌈|x|⌉₊) (s := s) hx)
    have g : 0 < post N M q s τ :=
      mul_pos (postage_pos (Nat.cast_nonneg _) (half_pos hp))
        (zero_lt_one.trans_le (factor _))
    refine ⟨post N M q s τ * (2*H/θ), by positivity, ?_⟩
    filter_upwards [e,eventually_calendar hh ht hβ,eventually_ge_atTop 2]
      with k ek cal hk K Pkt _ _ B j n β X eq ble setup
    obtain ⟨l,Z,r,liftWitness⟩ := cap.2.2 j hk n setup.toForm
    obtain ⟨a,due⟩ := cal β ble _ (tickLevel hk n 0).R_pos
    rw [← eq] at due
    obtain ⟨p,-,fits⟩ := due.settle B.U B.free
    let c : HodgeEstimate K :=
      ⟨fourierAmplification,N,ε/2,M,w,D,k,hk,n,j,l,Z,r,liftWitness,a.board p,due.speed p⟩
    obtain ⟨b,print⟩ := ticket (c := c) B setup hs hp
    refine ⟨_,print.weaken ?_,tight (ek B _ c β rfl eq ble fits rfl) det he⟩
    obtain ⟨_,mesh⟩ := Filter.Eventually.exists fits
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (setup.rate_nonneg hk)) B.pos.le
    rw [mul_assoc _ _ (k/_)]
    refine mul_le_mul_of_nonneg_left (mesh.large.trans_eq ?_) g.le
    ring

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
