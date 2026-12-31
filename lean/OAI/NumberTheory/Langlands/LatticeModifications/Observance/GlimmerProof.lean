module

public import OAI.NumberTheory.Langlands.LatticeModifications.Observance.Glimmer
public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Tangent
import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Ignition
import OAI.NumberTheory.Langlands.LatticeModifications.Observance.Recent
import OAI.NumberTheory.Langlands.LatticeModifications.Soaked
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.Glue

/-!
# Glimmer: computing the vertical limit on each epoch

This is to verify the Tide hypotheses that allow identifying
the vertical jet with horizontal cuts. In particular we calculate
the limiting length as width times sum of rents and give an approximation
by one term, uniformly in epochs. Critical step `separate`: the
individual displacements in any one term are independent, by
embedding in independent ones computed with "bare" pricing (an
upper bound from common geometry).
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Observance
open Filter Supply KH Filigree Inspector Moray Wall
open scoped Ac _root_.Topology

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [Serre.Available.{0}] [VelocityKit.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}
  {D : Daylight S} {G : Legend.Patch l} {g : Rise l Unit}
  {x : Dose o l} {K : Set S.clock.Color} {f : Face} {j : ℕ} {q b : ℚ}

-- One epoch.
structure Run (D : Daylight S) (G : Legend.Patch l) (g : Rise l Unit)
    (x : Dose o l) (K : Set S.clock.Color) (f : Face) (j : ℕ) (q b : ℚ)
    : Prop extends Cove g K x.t f j where
  input : TangentKit o D G
  healthy : x.Healthy f
  still : x.T = fun _ => x.t
  valid : x.cap.Valid x.U
  tier : XP.Live f q x.A.width b
  qpos : 0 < q
  pos : 0 < b

structure Ready (D : Daylight S) (G : Legend.Patch l)
    (K : Set S.clock.Color) (q : ℚ) (a : District g)
    {P : Province l} (u : Gallery P) : Prop where
  sound : a.Sound D G
  showFee : a.Shows G u
  cover : q ≤ 4 * a.rate K

namespace Run

section Fees
variable {a : District g} {P : Province l} {u : Gallery P}
  (s : Run D G g x K f j q b) (h : Ready D G K q a u)

abbrev delta (v : Viewport x.U) (u : Gallery P) (n) :=
  KH.displacement P j s.valid v ((b : ℝ) • u.fee n)

include s

lemma letters : x.A.slots = {j} :=
  slots_badges s.healthy.on s.tier s.pos s.slots

lemma ci : x.U.CI :=
  (show Filigree.Ticket x.U f q b x.word x.A x.z from
    ⟨.of_forall fun _ => rfl, s.healthy.on, s.healthy.mild, s.tier⟩).ci s.pos

lemma bp : (0 : ℝ) < b := by exact_mod_cast s.pos

include h

lemma test : Tested a K f j q b x := by
  refine ⟨s.healthy, ?_, s.tier, s.pos, s.qpos, h.cover⟩
  rw [s.still]
  exact s.toCove.host _

lemma fee (n) : P.O.Valid ((b : ℝ) • u.fee n) := by
  have p := h.showFee.pays s.belt n
  exact Pillar.Orchard.Valid.smul ⟨p.mem, fun _ t => (p.bounds t).1⟩ s.bp.le

lemma claim (n) (z : x.U.Sky ((Terrain.land x.T x.t x.z).poses x.A)) :
    let e := (b : ℝ) • u.fee n
    Tendsto (fun y => e (P.loc j y.2)) z.f (𝓝 (P.claim _ _ _ j e z)) := by
  have bb := (h.showFee.pays s.belt n).bounds
  exact P.tendsto_claim
    (fun t => ⟨mul_nonneg s.bp.le (bb t).1, mul_le_mul_of_nonneg_left (bb t).2 s.bp.le⟩) j z

variable {v : Viewport x.U} (w : ∀ i, v.width i = 1)
include w

lemma profile :
    IsContour (stair u.step) (fun y => x.wage a y x.t) b
      (fun n y => KH.displacement P j s.valid v (y • u.fee n)) :=
  s.input.profile h.sound h.showFee (s.test h) _ v w

lemma price (n) :
    rk (s.delta v u n) = (a.site u n).D * ∫ y in (0 : ℝ)..b, x.wage a y x.t :=
  (s.profile h w).price n _ ⟨s.bp.le, le_rfl⟩

lemma forms (n) :
    (x.cap.book s.valid v).book.surface.Forms (s.delta v u n)
      ((Terrain.land x.T x.t x.z).Home x.U x.A)
      (P.claim _ _ _ j ((b : ℝ) • u.fee n)) :=
  s.input.forms h.sound h.showFee (s.test h) _ v w n b s.bp.le

lemma compare {P' : Province l} {a' : District g} {u' : Gallery P'}
    (h' : Ready D G K q a' u') (toll : ∀ r, 0 < r → a.toll r ≤ a'.toll r)
    {n m} (le : stair u.step n ≤ stair u'.step m) :
    s.delta v u n ≤ s.delta v u' m := by
  have d := (h.showFee.pays s.belt n).pos
  obtain ⟨_, _, _, cut⟩ := h'.sound.hasMint
  apply (s.forms h w n).mono (s.forms h' w m)
  intro z _
  refine le_of_tendsto_of_tendsto' (s.claim h n z) (s.claim h' m z) ?_
  rintro ⟨i, p⟩
  have pin : (x.T i).venue.quake j = peak g := by rw [s.still]; exact s.pins
  have mem : j ∈ x.A.slots := by rw [s.letters]; exact Finset.mem_singleton_self _
  change (x.T i).venue.Pose x.A.slots at p
  change (b : ℝ) * u.fee n (P.loc j p) ≤ (b : ℝ) * u'.fee m (P'.loc j p)
  rw [h.showFee.reads_slots pin _ p mem, h'.showFee.reads_slots pin _ p mem]
  exact mul_le_mul_of_nonneg_left (((toll _ d).trans (cut.mono d le)) _) s.bp.le

lemma splice {a₁ a₂ : District g} {u₁ u₂ : Gallery P} {n}
    (h₁ : Ready D G K q a₁ u₁) (h₂ : Ready D G K q a₂ u₂)
    (graft : Splice (a₁.site u₁ n) (a₂.site u₂ n) (a.site u n)) :
    s.delta v u n = s.delta v u₁ n ⊔ s.delta v u₂ n ∧
    rk (s.delta v u n) = rk (s.delta v u₁ n) + rk (s.delta v u₂ n) := by
  constructor
  · apply (s.forms h w n).eq
    refine ((s.forms h₁ w n).max (s.forms h₂ w n)).congr ?_
    intro z _
    apply tendsto_nhds_unique ((s.claim h₁ n z).max (s.claim h₂ n z))
    apply (s.claim h n z).congr'
    refine .of_forall fun y => ?_
    have e := congrFun graft.fee (P.loc j y.2)
    exact (congrArg ((b : ℝ) * ·) e.symm).trans (mul_max_of_nonneg _ _ s.bp.le)
  · rw [s.price h w, s.price h₁ w, s.price h₂ w, graft.da, graft.db, ← mul_add,
      ← intervalIntegral.integral_add
        ((s.profile h₁ w).cont.intervalIntegrable ..)
        ((s.profile h₂ w).cont.intervalIntegrable ..)]
    refine congrArg (_ * ·) (intervalIntegral.integral_congr fun y _ => ?_)
    exact congrFun (congrFun graft.pay.symm (x.t.sched.pigment x.A)) y

end Fees

section Finite

omit [GenericKit] [Serre.Available] [VelocityKit] in
/--
Finite induction with backward compatibility of the choices on pieces.

Suppose we can glue two disjoint fans, and any choice witnessing values
on the glued fan also yields values on both pieces (adding up exactly).
Then for a nonempty finite family we can find a fan such that any choice
on it gives additive values on the original family. More precisely
we track additivity all the way up, dispensing with any associativity
property for gluing itself.
-/
lemma partition {p : Nat.Primes} {l : S.Scope p} {α : Type*} [HaveLocale]
    [SemilatticeSup α] [OrderBot α] (mass : α → ℝ)
    {Z : Type*} (W : S.FanMap → Z → Prop) (c : S.FanMap → Z → α)
    (split : ∀ {a b v z}, Split l a b v → W v z →
      W a z ∧ W b z ∧ c v z = c a z ⊔ c b z ∧ mass (c v z) = mass (c a z) + mass (c b z))
    {ι : Type*} {v : ι → S.FanMap}
    (disj : Pairwise fun i i' => Disjoint ((v i).coin l) ((v i').coin l))
    {s : Finset ι} (ne : s.Nonempty) :
    ∃ u : S.FanMap,
      (∀ i, i ∉ s → Disjoint ((v i).coin l) (u.coin l)) ∧
      ∀ z, W u z →
        (∀ i ∈ s, W (v i) z) ∧
        c u z = s.sup (fun i => c (v i) z) ∧
        mass (c u z) = ∑ i ∈ s, mass (c (v i) z) := by
  induction ne using Finset.Nonempty.cons_induction with
  | singleton i =>
    exact ⟨v i, fun k hk => disj (by simpa using hk), fun z h => by simp [h]⟩
  | cons i s n _ ih =>
    obtain ⟨b, bd, bw⟩ := ih
    obtain ⟨u, l₁, l₂, q, -⟩ := FieldSetup.FanMap.glue_coin_pair l _ _ (bd i n)
    have g : Split l (v i) b u := ⟨l₁, l₂, bd i n, q.symm⟩
    refine ⟨u, ?_, fun z h => ?_⟩
    · intro k hk
      simp only [Finset.mem_cons, not_or] at hk
      rw [← g.union, Set.disjoint_union_right]
      exact ⟨disj hk.1, bd k hk.2⟩
    · obtain ⟨wa, wb, e, r⟩ := split g h
      obtain ⟨ws, p, t⟩ := bw z wb
      refine ⟨?_, ?_, ?_⟩
      · intro k hk
        rcases Finset.mem_cons.mp hk with rfl | m
        · exact wa
        · exact ws k m
      · rw [e, p, Finset.sup_cons]
      · rw [r, t, Finset.sum_cons]

end Finite

variable {r : Reservoir} {c : Census}
  {ι : Type} [Fintype ι] {P : ι → Province l} {u : ∀ i, Gallery (P i)}
  {a : ι → District g} {v : ι → S.FanMap} {bare : Pantry g}

section Bare

variable [HaveLocale]
  (s : Run D (c.emblem l) g x K f j q b)
  (fuel : Moray.Fuel D r c o l)
  (ready : ∀ i, Ready D (c.emblem l) K q (a i) (u i))
  (ok : bare.Valid r) (rate : q ≤ 4 * bare.rate D K)
  (disj : Pairwise fun i i' => Disjoint ((v i).coin l) ((v i').coin l))
  (toll : ∀ i t, 0 < t → (a i).toll t ≤ bare.L.toll (v i) t)

include s fuel ready ok rate disj toll

lemma separate_aux {e : Diadem g} (cut : Cutglass e)
    {k : Crown e} (accept : c.accept k)
    {R : Viewport x.U} (width : ∀ i, R.width i = 1) (n m)
    (deep : ∀ i, stair (u i).step n ≤ stair e.A.depth m)
    (ne : (Finset.univ : Finset ι).Nonempty) :
    Separate (fun i => s.delta R (u i) n) := by
  let raw (w : S.FanMap) z := bare.L.room k z (w.coin l)
  have h {w z} (hz : bare.L.Aligned w z) :
      Ready D (c.emblem l) K q (bare.district D w) (raw w z) :=
    ⟨fuel.sound ok w, fuel.shows ok cut accept hz, rate⟩
  let d w z := s.delta R (raw w z) m
  obtain ⟨w, -, join⟩ := partition rk bare.L.Aligned d (by
    intro u v w z g hz
    have ha := hz.sub g.sub₁
    have hb := hz.sub g.sub₂
    exact ⟨ha, hb, s.splice (h hz) width (h ha) (h hb)
      (Pantry.Clear.splice (P := bare) ⟨s.toCove, ok⟩ g k cut z m)⟩)
      disj ne
  obtain ⟨z, hz⟩ := ok.ready w
  obtain ⟨ws, join', sum⟩ := join z hz
  rw [join'] at sum
  refine Separate.of_le (y := fun i => d (v i) z) sum ?_
  intro i
  exact s.compare (ready i) width (h (ws i (Finset.mem_univ i))) (toll i) (deep i)

/-- At a fixed depth index the pieces are independent. Choose one
larger depth in a common bare geometry; gluing at this larger depth
certifies independence, which passes back down. -/
lemma separate {R : Viewport x.U} (width : ∀ i, R.width i = 1) (n) :
    Separate (fun i => s.delta R (u i) n) := by
  rcases (Finset.univ : Finset ι).eq_empty_or_nonempty with eq | ne
  · rw [Separate, eq, Finset.sup_empty, Finset.sum_empty, Snapshot.rk_bot]
  obtain ⟨t, -, cut, k, accept⟩ := fuel.issuer ok.ordinary 0
  obtain ⟨m, deep⟩ := exists_stair (polar g t).A.positive (fun i => stair (u i).step n)
  exact s.separate_aux fuel ready ok rate disj toll cut accept width n m deep ne

lemma spark {h ε : ℝ} (hp : 0 < h) (he : 0 < ε) {n}
    (recent : Recent (fun i => (u i).step) (fun i y => x.wage (a i) y x.t) h b ε n) :
    Spark a j b P u x h n ε := by
  intro _ R width
  have := s.ci
  obtain ⟨J, m, t, rank, dist⟩ := recent.earns (fun i => (ready i).showFee.step) s.bp hp.le
    (fun i => s.profile (ready i) width) (x := jointFee j b P u x s.valid R) (fun _ => rfl)
    (s.separate fuel ready ok rate disj toll width)
  refine ⟨J, ⟨m, t⟩, ?_, ?_⟩
  · rw [rank, sub_self, abs_zero]
    exact he.le
  · rwa [dist_eq_rdist]

end Bare

omit [Fintype ι] in
lemma credential (s : Run D G g x K f j q b)
    (ready : ∀ i, Ready D G K q (a i) (u i)) :
    Credential G j b P u x := by
  exact ⟨s.ci, s.healthy.climate.valid s.healthy.on, s.valid, s.letters,
    fun i => (ready i).showFee.openAt _ j s.pins,
    fun i => s.fee (ready i), fun _ _ w i => s.forms (ready i) w⟩

end Run

/-! ## Passing to the year -/

variable {I : Type} {y : ℕ → S.QuakeShape}
  {U : UFrame I} {w : I → Sigils}

omit [Serre.Available] [VelocityKit] in
lemma palette {d : Deck U} (yr : OpenYear d f 1 0 w) (t : Terrain l y) :
    ∃ K, IsCompact K ∧
      ∀ᶠ i in U.f, ∀ A z, Filigree.Ticket (d.epoch.inn i) f 1 0 w A z →
        t.sched.pigment A ∈ K := by
  obtain ⟨c, hc⟩ := yr.qty
  refine ⟨(t.sched.paint f) '' Set.Icc 0 (fun _ => c),
    isCompact_Icc.image (t.sched.paint f).continuous_of_finiteDimensional, ?_⟩
  filter_upwards [hc] with i hi A z tick
  refine ⟨_, ⟨?_, ?_⟩, t.sched.paint_width tick.on.face⟩
  · intro j
    exact Rat.cast_nonneg.mpr (tick.live.white.nonneg j)
  · intro j
    refine le_trans ?_ (hi tick)
    rw [qty_eq A tick.on.face, Rat.cast_le]
    exact Finset.single_le_sum (fun k _ => tick.live.white.nonneg k) j.2

public theorem makeGlimmer [HaveLocale] {r : Reservoir} {c : Census}
    (kit : TangentKit o D (c.emblem l)) :
    Glimmer o l D r c where
  tide := by
    intro fuel I ι _ U d y t g f j b w P u bare M v K q
      gt ok disj toll showFee bp yr qp small smaller live
    let a i := (M i).district D (v i)
    have ready (i) : Ready D (c.emblem l) K q (a i) (u i) :=
      ⟨fuel.sound (ok i) _, showFee i, smaller i⟩
    have run : ∀ᶠ i in U.f, ∀ A z, Filigree.Ticket (d.epoch.inn i) f 1 0 w A z →
        Run D (c.emblem l) g (stayDose (o := o) d t i A z) K f j q b := by
      filter_upwards [live] with i pay A z tick
      obtain ⟨tier, valid⟩ := pay A z tick
      exact ⟨gt.toCove, kit, ⟨gt.fits, gt.fits.legal.climate (.of_forall fun _ => rfl),
        tick.on, tick.mild⟩, rfl, valid, tier, qp, bp⟩
    have ci : ∀ᶠ i in U.f, (d.epoch.inn i).CI := by
      filter_upwards [run, yr.epic] with i hi tix
      obtain ⟨A, z, tick⟩ := tix
      exact (hi A z tick).ci
    refine ⟨⟨bp, fun i => (ready i).sound, showFee, yr, ci,
      run.mono (fun _ h A z tick => (h A z tick).valid),
      fun k => ⟨K, q, run.mono (fun _ h A z tick => (h A z tick).test (ready k))⟩,
      ?_⟩, run.mono (fun _ h A z tick => (h A z tick).credential ready)⟩
    intro h hp ε he
    obtain ⟨_, comp, mem⟩ := palette yr t
    obtain ⟨n, rc⟩ := (eventually_recent (fun i => (showFee i).step) (Rat.cast_pos.mpr bp)
      (R := fun i => (a i).rent) (fun i => ((showFee i).pays gt.belt 1).cont) h he comp).exists
    use n
    filter_upwards [run, mem] with i s hm A z tick
    exact (s A z tick).spark fuel ready gt.valid small disj toll hp he (rc _ (hm A z tick))

end OAI.NumberTheory.Langlands.LatticeModifications.Observance
