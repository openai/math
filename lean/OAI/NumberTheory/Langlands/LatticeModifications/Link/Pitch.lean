module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Weft
public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Tape
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bean.Redeems.Redeem
public import OAI.NumberTheory.Langlands.LatticeModifications.Castling
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Tiara.Ribbon

@[expose] public noncomputable section

/-!
## Levy — Paying taxes across a simplex

At each signature there are readings for every vertex of the
simplex. We charge the same rate for each vertex. The rate
has to sit high enough over *all* the vertex thresholds at
the signature, but can still require only bounded price-
redemption accuracy as a multiple of the worst threshold there.

This file: statement of the conditions; receipt-level use of
the conditions.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link

open Wall Insertion

variable {A I M : Type} {Z : Type*} [Fintype A]

/-- Signed tax on aiming at i and receiving j. -/
def levy (score rate : I → ℝ) (_ : Option A) (i j : I) :=
  rate i * (score i - score j)

/-- `χ` the exposures. `G` a guard factor for atoms, `N` a required
depth factor, `E` a redemption cost. Rates, scores, and P explicit. -/
structure Lenient [LinearOrder I] (m : Bean Z (Option A) I)
    (T : Option A → I → ℝ) (χ : Option A → M → ℝ)
    (score rate : I → ℝ) (G N E P : ℝ) : Prop where
  guard : 0 < G
  expense : 0 < E
  chi (j) : 0 < χ none j
  pos (i) : 0 < rate i
  modest (i) : rate i ≤ 1
  early (v) {i j} : i < j → T v i ≤ levy score rate v i j
  late (v) {i j} : j < i → T v i ≤ levy score rate v i j + T v j / 2
  covers (v i j) : G * (m.K * T v i) ≤ χ none j * rate i
  redeem : ∃ c ≥ m.K^2, E*c ≤ P ∧ ∀ i, ∃ v, N * rate i ≤ c * T v i

namespace Lenient

variable {J C : Type} [LinearOrder I]
    {m : Bean Z (Option A) I} {χ : Option A → M → ℝ}
    {score rate : I → ℝ} {G N E P}
    {D : Dialect J C A I} (h : Lenient m D.T χ score rate G N E P)

include h

lemma taxes : D.Taxes (levy score rate) :=
  ⟨fun v i => by simp [levy], fun v _ => h.early v, fun v _ => h.late v⟩

variable [Fintype J] [Fintype C] [Fintype M]

lemma deliver {u} (d : D.Clean m P u) (law : m.Law) {z : Z} {test}
    (r : m.Redeems χ E z test)
    {n i} (a : D.MayUse m.F m.K (marks m u z) (m.ready D.T P u z) i n) :
    ∃ f t, N * rate i * u ≤ t ∧ test (m.F.idx n) f t ∧
      (∀ v, marks m u z v (m.F.idx n) = ∑ j, χ v j * (f j/u)) ∧
      (∀ j, 0 ≤ f j) ∧
      (∀ j, G * (f j/u) ≤ rate i) := by
  obtain ⟨c,lo,hi,g⟩ := h.redeem
  have p := d.trial.money
  obtain ⟨t,_,high,-,f,nonneg,eq,ht⟩ :=
    r.deliver h.expense law d.trial lo hi (marks_between m p z) n i
      a.here a.range a.small
  obtain ⟨v,w⟩ := g i
  have price v : marks m u z v (m.F.idx n) = ∑ j, χ v j * (f j/u) := by
    simp only [marks,eq,Finset.sum_div,mul_div_assoc]
  refine ⟨_,_,(mul_le_mul_of_nonneg_right w p.le).trans (high v),ht,price,nonneg,fun j => ?_⟩
  obtain ⟨k,hk⟩ := a.small
  apply le_of_mul_le_mul_left _ (h.chi j)
  rw [mul_left_comm]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ h.guard.le) (h.covers k i j)
  calc χ none j * (f j / u)
    _ ≤ marks m u z none (m.F.idx n) := by
      rw [price]
      exact Finset.single_le_sum
        (fun q _ => mul_nonneg (h.chi q).le (div_nonneg (nonneg q) p.le)) (Finset.mem_univ j)
    _ ≤ _ := by
      rcases lt_trichotomy (m.F.idx n) i with l|rfl|l
      · rw [(a.last l).2 none]
        exact mul_nonneg d.trial.K_pos.le (d.trial.hier.pos ..).le
      · exact hk none
      · exact (hk none).trans (mul_le_mul_of_nonneg_left
          (by linarith only [d.trial.hier.pos k (m.F.idx n),d.trial.hier.drop k l])
          d.trial.K_pos.le)

end Lenient

open Filter _root_.Topology

private lemma high {x : ℝ} (p : 0 < x) (k : ℝ) :
    ∀ᶠ b in atTop, k ≤ x*b :=
  (eventually_ge_atTop (k/x)).mono (fun _ w => (div_le_iff₀' p).mp w)

lemma scales_lenient [LinearOrder I] [Finite I] [Finite M]
    (m : Bean Z (Option A) I) (big : 1 ≤ m.K)
    {χ : Option A → M → ℝ} (pos : ∀ j, 0 < χ none j)
    {score : I → ℝ} (anti : StrictAnti score)
    {G : ℝ} (g : 0 < G) (N : ℝ) {E : ℝ} (e : 0 < E) {w : ℝ} (wp : 0 < w) :
    ∀ᶠ P in atTop,
      ∃ (t : Weft (Option A) I) (rate : I → ℝ) (k j : ℝ),
        t.Works m P k j ∧ j ≤ w ∧ Lenient m t.T χ score rate G N E P := by
  -- rate i = b * largest T at i
  have guard : ∀ᶠ b in atTop, ∀ j, G * m.K ≤ χ none j * b :=
    eventually_all.mpr fun j => high (pos j) _
  have separated : ∀ᶠ b in atTop, ∀ i j, i < j → 1 ≤ (score i - score j) * b := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i < j
    · exact (high (sub_pos.mpr (anti h)) 1).mono fun _ x _ => x
    · exact Eventually.of_forall fun _ u => (h u).elim
  obtain ⟨b,bp,paid,tall⟩ := ((eventually_gt_atTop 0).and (guard.and separated)).exists
  let c := max (m.K^2) (N*b)
  filter_upwards [eventually_gt_atTop (m.K^2), eventually_ge_atTop (E*c)] with P mP cP
  have h : ∀ᶠ k in atTop, ∀ i j, 2*(1 + b*(score j-score i)) ≤ k :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  obtain ⟨k,hk⟩ := h.exists
  obtain ⟨t,wt⟩ := m.choose_weft (Option A) big mP k (lt_min wp (div_pos zero_lt_one bp))
  choose a max using fun i => Finite.exists_max (fun v => t.T v i)
  have lo (i) := wt.hier.pos (a i) i
  refine ⟨t,fun i => b*t.T (a i) i,_,_,wt,min_le_left ..,
    g,e,pos,fun i => mul_pos bp (lo i),
    fun i => (le_div_iff₀' bp).mp ((wt.upper _ _).trans (min_le_right ..)),?_,?_,?_,?_⟩
  · intro v i j lt
    refine (max i v).trans ?_
    simpa only [levy,mul_assoc,mul_comm,mul_left_comm,one_mul] using
      mul_le_mul_of_nonneg_right (tall _ _ lt) (lo i).le
  · intro v i j lt
    unfold levy
    have u := (mul_le_mul_of_nonneg_right (hk i j) (lo i).le).trans
      (wt.drop v (a i) lt)
    linarith only [max i v, u]
  · intro v i j
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul (paid j) (max i v) (wt.hier.pos ..).le (mul_pos (pos j) bp).le
  · exact ⟨c,le_max_left ..,cP,fun i => ⟨a i,
      (mul_assoc ..).symm.trans_le
        (mul_le_mul_of_nonneg_right (le_max_right ..) (lo i).le)⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Link

/-!
## Pitch — Crew and pitch

A crew has wage sockets and paired band weights to give a
simplex of effective exposures. To pitch a dialect to it
we give votes according to these, on dialed orders at an
appropriate speed and tax rate.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link

open FieldSetup Scope Quake Wall Crochet Insertion Pie

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
    {ι : Type}
    {h : Neutral l.perm (a.profile false).word}

abbrev Pin (h : Neutral l.perm (a.profile false).word) := (a.one false h).Panel

def pins (h : Neutral l.perm (a.profile false).word) :
    Pin h ≃ (a.profile false).Panel where
  toFun j := j.2
  invFun j := ⟨(),j⟩
  left_inv := by rintro ⟨⟨⟩,j⟩; rfl
  right_inv := fun _ => rfl

def pegs (h : Neutral l.perm (a.profile false).word) : Pin h ≃ a.Buckle :=
  (pins h).trans (buckleEquiv a)

def beams (h : Neutral l.perm (a.profile false).word) : Pin h ≃ S.clock.Panel :=
  (pins h).trans (a.arr false).panelEquiv

lemma pegs_beam (j : Pin h) : a.buckles (pegs h j) = beams h j :=
  buckleEquiv_panel _

structure Staffing (h : Neutral l.perm (a.profile false).word)
    (T : Tiara a ι) where
  w : S.clock.Panel → ℝ
  s : Simplex (Pin h)
  y : T.Socket → ℝ

variable {T : Tiara a ι}

namespace Staffing

variable (U : Staffing h T)

def tempo (j : Pin h) := U.w (beams h j)

/-- Normal cost rate per depth, active mass units. -/
def g (v : Option (Pin h)) (k : a.Buckle) :=
  U.s.slope U.tempo v ((pegs h).symm k)

def χ [Fintype ι] (v : Option (Pin h)) := T.hope p U.y (U.g v)

/-- Per socket per unit dose. Same for all vertices. -/
def use := U.y + T.spent (U.g none)

structure Ready (b N : ℕ) (L : ℝ) : Prop where
  pos (i) : 0 < U.w i
  range (v) : T.Range L U.y (U.g v) (U.g none)
  pad (v j) : Tiara.surcharge p b N * U.g v j ≤ U.g none j
  nonneg (k) : 0 ≤ U.use k

end Staffing

variable {J C I : Type} {U : Staffing h T}

/-- Pitch of the program at the given signature list, ranking.
 Carries K (Pie guard) and M (for translating to angle depth). -/
structure Pitch (U : Staffing h T) (D : Dialect J C (Pin h) I)
    (b : ℕ) where
  song : I → T.marks.Song b
  rank : T.marks.Ranking b
  rate : I → ℝ
  K : ℝ
  M : ℝ

namespace Pitch

variable {D : Dialect J C (Pin h) I} {b : ℕ} (q : Pitch U D b)

def score (i : I) := q.rank.score (q.song i)
def tax : Option (Pin h) → I → I → ℝ := levy q.score q.rate
def tariff := D.padded U.tempo q.tax

def job (v : Option (Pin h)) (i : I) : T.Order b where
  dose := D.σ
  aim := q.song i
  tax := q.rate i
  y := U.y
  g := U.g v
  h := U.g none
  limit j := limit T.hub U.w 1 D.D (a.buckles j)

set_option backward.isDefEq.respectTransparency.types false in
lemma bill [Fintype ι] (simp_ : D.toSimplex = U.s)
    (s : Speech (Pin h) I) (v : Option (Pin h)) (i t : I)
    (e : T.marks.Invoice b)
    (cost : Pin h → ℝ)
    (song : e.song = q.song t)
    (price : s.x v t = tally e.price (U.χ v)) :
    (q.job v i).bill p q.rank e (cost ∘ (pegs h).symm) =
      D.σ * D.route U.tempo q.tax cost s v i t := by
  rw [Tiara.Order.bill, Marks.Command.fare, song, one_mul,
    ← (pegs h).sum_comp,Dialect.route,Simplex.normal,simp_,price]
  simp only [job, Staffing.g, Function.comp_apply, Equiv.symm_apply_apply]
  rfl

variable [Fintype J] [Fintype C]

structure InTune [LinearOrder I] [Fintype ι]
    {Z : Type*} (m : Bean Z (Option (Pin h)) I) (E P : ℝ) : Prop where
  simp_ : D.toSimplex = U.s
  timing : (l.dawn a).Needle false T.hub U.w 1 q.K D.D
  train : Duplex.Train T.hub q.M
  pos (j) : 0 < U.w j
  lev : Lenient m D.T U.χ q.score q.rate q.K (q.M*q.K) E P

open Filter

lemma roomy {x : ℝ} (h : 0 < x) :
    ∀ᶠ B in atTop, x ∈ Set.Icc B⁻¹ B := by

  filter_upwards [eventually_ge_atTop x, eventually_ge_atTop x⁻¹] with B h₁ h₂
  exact ⟨(inv_le_comm₀ (h.trans_le h₁) h).mpr h₂,h₁⟩

variable [LinearOrder J] [LinearOrder C]

def order (k : Knot J C D.d) (j : k.paid) :=
  q.job (D.vertex k j) (D.choice k j)

def balance (k : Knot J C D.d) := D.balance q.tariff k

omit [LinearOrder J] [LinearOrder C] in
lemma regular [Finite I] {N : ℕ} {L}
    (ready : U.Ready b N L)
    (rate : ∀ i, 0 < q.rate i)
    (fit : D.Fit) :
    ∀ᶠ B in atTop, ∀ v i, (q.job v i).Regular p N L B := by
  have lim : ∀ᶠ B in atTop, ∀ j, limit T.hub U.w 1 D.D j ≤ B :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  filter_upwards [eventually_all.mpr fun i => roomy (rate i), lim] with B money hi v i
  exact ⟨⟨fit.small_.sigma.le,money i⟩, ready.range v, ready.pad v,fun _ =>
    ⟨mul_nonneg (Real.exp_pos _).le (mul_nonneg (by linarith only [fit.depth])
      (ready.pos _).le),hi _⟩⟩

omit [Fintype C] in
lemma dose (k : Knot J C D.d)
    (step : 0 ≤ D.σ) (unit : Fintype.card J * D.σ = 1) :
    ∑ j, (q.order k j).dose ≤ 1 := by
  change ∑ _ : k.paid, D.σ ≤ 1
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Fintype.card_subtype_le _)) step).trans_eq unit

omit [Fintype C] in
lemma use (k : Knot J C D.d)
    (step : 0 ≤ D.σ) (unit : Fintype.card J * D.σ = 1)
    (i) (nonneg : 0 ≤ U.use i) :
    ∑ j, (q.order k j).dose * (q.order k j).use i ≤ U.use i := by
  change ∑ j, (q.order k j).dose * U.use i ≤ _
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left nonneg (q.dose k step unit)

namespace InTune

variable [LinearOrder I] [Fintype ι] {q}
    {Z : Type*} {m : Bean Z (Option (Pin h)) I} {E P}
    (t : q.InTune m E P)
include t

lemma fits (fit : D.Fit) (unit : Fintype.card J * D.σ = 1) :
    D.Fits q.tariff :=
  D.padded_fits fit unit _ (fun _ => t.pos _) t.lev.taxes

end InTune
end Pitch
end OAI.NumberTheory.Langlands.LatticeModifications.Link

/-!
## Cert — Pitch certification

Redeem orders at the pitched fee. The vote lemma chooses
actual signatures (which can differ from the planned ones
on ballots other than the one supporting the tip).
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link.Pitch

open FieldSetup Scope Quake Wall Crochet Insertion Pie

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
    {ι : Type} {T : Tiara a ι}
    {h : Neutral l.perm (a.profile false).word}
    {x y : DayFrame l a}

structure Duo (x y : DayFrame l a) (X : T.Plates l) : Prop where
  desk (d) : ∃ z k, (z = x ∨ z = y) ∧ X d = (l.dawn a).mount z k
  dock : ∃ k b g, b = k * Offset.adel g ∧
    X (T.dock false) = (l.dawn a).mount x k ∧
    X (T.dock true) = (l.dawn a).mount y b

variable {J C I : Type} {Z : Type*}
    {U : Staffing h T} {D : Dialect J C (Pin h) I}
    {b : ℕ} (q : Pitch U D b)

/-- Physical angle test, for currency v. -/
def test (N : ℕ) (v : ℝ) (x : DayFrame l a)
    (vec : ∀ j, ((a.profile false).step j).UpperIdx → l.field.ring)
    (i : I) (f : T.marks.Atom → ℝ) (t : ℝ) : Prop :=
  Played T.marks N (Marks.first a) (atDawn h x) (q.song i) (v • f) (v*t) ∧
    ∀ j, PlayedPair N (atDawn h x) (q.song i) (v • f) (v*t) j (vec j)

namespace InTune

variable {q} [Fintype ι] [LinearOrder I]
    {m : Bean Z (Option (Pin h)) I} {E P}
    (t : q.InTune m E P)
    {s : Speech (Pin h) I}

private def rent (U : Staffing h T) (depth : ℝ) (z : Pin h → ℝ) (j) :=
  U.tempo j * (depth + z j)

variable [HaveBridge] [HaveRep] (cl : CastelLaw)
    [Fintype J] [Fintype C]
    {v u : ℝ}
    (clean : D.Clean m P u) (law : m.Law)
    (ch : Duplex U.w D.D (v*u) x y (s.z ∘ (pins h).symm))
    {N : ℕ} {z : Z} (eq : s.x = marks m u z)
    (paid : m.Redeems U.χ E z (q.test N v x (fun j => (ch.st j).v)))
    {X : T.Plates l} (pair : Duo x y X)

include t cl clean law eq paid pair

set_option backward.isDefEq.respectTransparency.types false in
private lemma earns (a₀ : Option (Pin h)) {i n}
    (r : D.MayUse m.F m.K s.x (m.ready D.T P u z) i n) :
    ∃ e,
      (q.job a₀ i).Sees N q.K (v*u) X e (rent U D.D s.z ∘ (pegs h).symm) ∧
      e.song = q.song (m.F.idx n) ∧
      (q.job a₀ i).bill p q.rank e (rent U D.D s.z ∘ (pegs h).symm) =
        D.σ * D.route U.tempo q.tax (rent U D.D s.z) s a₀ i (m.F.idx n) := by
  rw [eq] at r
  obtain ⟨f,d,deep,⟨played,duet⟩,price,-,cheap⟩ := t.lev.deliver clean law paid r

  let e : T.marks.Invoice b := ⟨q.song (m.F.idx n),fun j => f j / u⟩
  have cost : e.cost (v*u) = v • f := by
    ext j
    change v*u*(f j/u) = v*f j
    rw [mul_assoc,mul_div_cancel₀ _ clean.trial.money.ne']
  have posv := pos_of_mul_pos_left ch.pos clean.trial.money.le
  have ready : ch.Ready T.hub 1 q.K q.M (q.K*q.rate i) (v*d) := by
    refine ⟨t.timing,⟨mul_pos t.lev.guard (t.lev.pos i),
      mul_le_of_le_one_right t.lev.guard.le (t.lev.modest i)⟩, ?_, t.train⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left deep posv.le)
    exact le_of_eq (by ring)
  have bounds (j : Pin h) : s.z j ∈ Set.Icc (-1) 1 := ch.little j.2
  refine ⟨e, ⟨cheap, ?_, ?_, ?_, ?_⟩, rfl,
    q.bill t.simp_ _ _ _ _ _ _ rfl (eq ▸ price a₀)⟩
  · intro k
    obtain ⟨_,_,hday,mount⟩ := pair.desk k
    rw [mount, cost]
    exact Duplex.usual h ready hday played _
  · obtain ⟨_,_,_,hoff,l,r⟩ := pair.dock
    intro j
    obtain ⟨j,rfl⟩ := (pegs h).surjective j
    simp only [l,r,cost,Function.comp_apply,Equiv.symm_apply_apply,job,pegs_beam]
    exact Duplex.duo h ready cl _ (duet j.2) hoff
  · intro j
    exact mul_nonneg (t.pos _).le (by linarith only [clean.depth,(bounds ((pegs h).symm j)).1])
  · intro j
    obtain ⟨j,rfl⟩ := (pegs h).surjective j
    simp only [Function.comp_apply,Equiv.symm_apply_apply,job]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [pegs_beam,mul_comm]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (bounds j).2) (t.pos _).le

variable [LinearOrder J] [LinearOrder C] [Nonempty C] [Nonempty J] [Fintype I] [Nonempty I]

set_option backward.isDefEq.respectTransparency.types false in
lemma certifies (lit : s.Lit D)
    (k : Knot J C D.d) :
    ∃ w exact_,
      Tiara.Read N q.K (q.order k) q.rank (v*u) X exact_ w ∧
      s.offer D - (s.tip D k).apex - q.balance k ≤ w ∧
      (¬ (s.tip D k).Flat →
        s.offer D - (s.tip D k).apex - q.balance k = w ∧ exact_ = true ∧ 0 ≤ w) := by
  have test := clean.test law z
  rw [← eq] at test
  obtain ⟨n,r,lo,hi⟩ := lit.redeem clean.toFit _ (fun _ => t.pos _)
    (t.fits clean.toFit clean.unit)
    (rent U D.D s.z) (fun _ => rfl) test k
  choose e see eqn bill using fun j =>
    t.earns cl clean law ch eq paid pair (D.vertex k j) (r j)

  classical
  refine ⟨_,decide (¬ (s.tip D k).Flat), ?_,lo,
    fun h => ⟨(hi h).1,decide_eq_true h,?_⟩⟩
  swap
  · have pos (i) : 0 < U.tempo i := t.pos _
    have tax (v i) : q.tax v i i = 0 := t.lev.taxes.equal v i
    refine Finset.sum_nonneg fun j hj => mul_nonneg clean.small_.sigma.le ?_
    rw [Dialect.route,(hi h).2 _ hj,tax,add_zero,eq]
    refine add_nonneg (div_nonneg (law.values ..) clean.trial.money.le)
      (Finset.sum_nonneg fun i _ => mul_nonneg (add_nonneg
        (D.slope_pos _ _ _ (pos i)).le (D.slope_pos _ _ _ (pos i)).le)
        (mul_nonneg (pos i).le ?_))
    linarith only [clean.depth,(lit.spot.1 i).1]
  refine ⟨fun j => e j.1,fun _ => rent U D.D s.z ∘ (pegs h).symm,?_,fun _ => see _,?_⟩
  · intro h j
    rw [eqn,(hi (of_decide_eq_true h)).2 _ j.2]
    rfl
  · exact Finset.sum_subtype k.paid (fun _ => Iff.rfl) _ |>.trans
      (Finset.sum_congr rfl fun _ _ => (bill _).symm)

end InTune
end OAI.NumberTheory.Langlands.LatticeModifications.Link.Pitch
