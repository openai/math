module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Statement
public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Stamping
public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Adjustment

/-!
# Bids from finite-duration offers

Supplement to the reading of Displays and the arithmetic version of
the fees in the anchor Guarantee. Specialize to deployment Encore.
Bids match live arithmetic offers to negligible rank distance uniformly.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stack

open CategoryTheory.Langlands

open Duration PressureRoots Anchor EN ArithmeticIntersections Arith Filter

variable [HaveSys] [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
  [LengthComplete B.R.G] [SlopeTensor B.R] [NeutralTensor B.R]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} [(B.prime p).Central]
    {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}
variable {U : UFrame I}
variable (f : Festival B T R) (c : Encore (B.prime p)) (r : Station I l y) (A : Badges)

abbrev folio := pages r A (c.perform f)

lemma base_folio (i) : (folio f c r A).unit i = Duration.unit f r A i :=
  Reserve.top_unit ..

def SoundTicket (U : UFrame I) (t : Ticket (r.poses A)) : Prop :=
  ∀ n, ∃ m, ∀ᶠ i in U.f, ∀ x, ⟨i,x⟩ ∈ t n → r.Allows A m i x

lemma SoundTicket.arrays {t} (ht : SoundTicket r A U t) {a}
    (ha : a ∈ (folio f c r A).arrays U t) :
    a ∈ Duration.arrays f r A U := by
  obtain ⟨n,k,ha⟩ := ha
  obtain ⟨m,hm⟩ := ht n
  refine ⟨m,k,?_⟩
  filter_upwards [ha,hm] with i hi h
  refine ⟨fun x hx => h x (hi.1 x hx), ?_⟩
  have me : (folio f c r A).mass i = r.mass A i * (r.s i).weight A :=
    congrArg (· * _) (Reserve.top_mass ..)
  have hi := hi.2
  rw [me, base_folio] at hi
  exact hi

omit [HaveSys] [GenericKit] [VelocityKit] in
lemma sound_tier : SoundTicket r A U (Bank.double.tier r A) :=
  fun n => ⟨n,Eventually.of_forall fun _ _ h => h.1⟩

omit [HaveSys] [GenericKit] [VelocityKit] in
lemma sound_of_quay {t : Ticket (r.poses A)}
    (h : ∃ n, ∀ᶠ i in U.f, ∀ x m, ⟨i,x⟩ ∈ t m → r.Quay A n i x) :
    SoundTicket r A U t := by
  obtain ⟨n,h⟩ := h
  exact fun m => ⟨n,h.mono fun i hi x hx => (hi x m hx).1⟩

abbrev price (w : ℝ) : Menu r A := fun _ => w

abbrev live (d) (a) (i) (e) (w : ℝ) :=
  read f (c.seat e) (offer f r A d (price r A w) a i)

variable [Complete B.R]

set_option backward.isDefEq.respectTransparency.types false in
lemma live_bid (thin : Thin f r A U) {t} (ht : SoundTicket r A U t)
    {a} (ha : a ∈ (folio f c r A).arrays U t)
    {ε : ℝ} (he : 0 < ε)
    {H : I → ℝ} {d} (hp : ∀ᶠ i in U.f, 0 < H i) (flex : Flexible r A U H d) :
    ∀ᶠ i in U.f, ∀ e {w}, 0 < w → w ≤ H i →
      rdist (live f c r A d a i e w)
          (cash (singLab f r A (c.seat e) i) ((folio f c r A).bid a i e w)) ≤
        ε * (w * (folio f c r A).unit i) := by
  filter_upwards [Thin.offers _ _ _ thin (ht.arrays _ _ _ _ ha) he hp flex] with i hi
  intro e w hw hd
  have h := hi (c.seat e) hw.le le_rfl hd (b := price r A w) (fun _ _ => le_rfl)
  simp only [price, genTail_self] at h
  rw [base_folio, mul_comm w, ← mul_assoc]
  exact h

omit [B.R.Complete] in
lemma live_cost d w a i e :
    Duration.length f r A d (price r A w) a i e =
      gap (live f c r A d a i e w) 0 / (folio f c r A).unit i := by
  let y := (B.prime p).sections.rep (offer f r A d (price r A w) a i)
  rw [base_folio]
  change gap (y e) _ / _ =
    gap ((c.seat e).s.emb (y (c.seat e).s.e)) _ / _
  rw [← (c.seat e).s.emb.map_zero, (c.seat e).s.emb.gap_map, c.agrees]

lemma live_estimate (thin : Thin f r A U) {t} (ht : SoundTicket r A U t)
    {a} (ha : a ∈ (folio f c r A).arrays U t)
    {ε : ℝ} (he : 0 < ε)
    {H : I → ℝ} {d} (hp : ∀ᶠ i in U.f, 0 < H i) (flex : Flexible r A U H d) :
    ∀ᶠ i in U.f, ∀ e {w}, 0 < w → w ≤ H i →
      |Duration.length f r A d (price r A w) a i e -
          rk ((folio f c r A).bid a i e w) / (folio f c r A).unit i| ≤ ε * w := by
  filter_upwards [live_bid f c r A thin ht ha he hp flex] with i hi
  intro e w hw hd
  let x := live f c r A d a i e w
  let y := cash (singLab f r A (c.seat e) i) ((folio f c r A).bid a i e w)
  have eq : gap y 0 = rk ((folio f c r A).bid a i e w) := by
    dsimp only [y]
    erw [gap_cash, singLab_dim, inv_one, one_mul]
    rfl
  have up := (folio f c r A).unit_pos i
  rw [live_cost f c, ← sub_div, abs_div, abs_of_pos up, div_le_iff₀ up,
    mul_assoc, ← eq]
  refine le_trans (b := rdist x y) ?_ (hi e hw hd)
  rw [abs_sub_le_iff]
  exact ⟨(sub_le_iff_le_add.mpr (gap_triangle x y _)).trans (gap_le_rdist ..),
    (sub_le_iff_le_add.mpr (gap_triangle y x _)).trans
      ((gap_le_rdist ..).trans_eq (rdist_comm ..))⟩

section

variable {a : S.QuakeShape} (b : Banner l a) (e : Episode I l a)
  (st : Station I l (fun _ => a)) (Ω : Plaque S) (t j : ℝ)

omit [HaveSys] [GenericKit] [VelocityKit] in
lemma sound_ticket : SoundTicket st e.A e.U (ticket b e st Ω t) :=
  fun n => ⟨n,Eventually.of_forall fun _ _ h => h.1.1⟩

/-- Same pressure supremum as for the bids, using instead
finite-duration arithmetic length, for flexible hours (see `Duration.Flexible`). -/
def feesFD (d)
    (u : (home e st (c.perform f)).arrays e.U (ticket b e st Ω t)) :=
  Duration.length f st e.A d (price st e.A (j*t)) u.1

theorem Guarantee.live (thin : Thin f st e.A e.U)
    (jt : 0 < j*t) {d} (reach : Flexible st e.A e.U (fun _ => j*t) d) {z B' g}
    (gr : Guarantee e.U (fees b e st (c.perform f) Ω t j) z B' g) :
    Guarantee e.U (feesFD f c b e st Ω t j d) z B' g := by
  refine gr.congr ?_
  intro u ε he
  filter_upwards [live_estimate f c _ _ thin (sound_ticket b e st Ω t) u.property (div_pos he jt)
    (Eventually.of_forall fun _ => jt) reach] with i hi
  intro x
  exact (hi x jt le_rfl).trans_eq (div_mul_cancel₀ _ jt.ne')

end

section
open _root_.MeasureTheory
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- Lower expectation of a bounded observable (doesn't need measurability),
as minus upper expectation of minus. -/
def lower : Statistic X where
  mean g := -(Statistic.upper μ id).mean (-g)
  zero := by
    change -(Statistic.upper μ id).mean (-0) = 0
    rw [neg_zero]
    exact (congrArg Neg.neg (Statistic.upper μ id).zero).trans neg_zero
  sub_le {f g _} hf hg h := by
    rw [neg_sub_neg]
    refine (Statistic.upper μ id).sub_le hg.neg hf.neg fun x => ?_
    rw [Pi.neg_apply,Pi.neg_apply,neg_sub_neg]
    exact h x
  scale {f a} hf ha := by
    rw [mul_neg, ← (Statistic.upper μ id).scale hf.neg ha]
    simp only [Pi.neg_def, mul_neg]

omit [HaveSys] [GenericKit] [VelocityKit] in
lemma lower_eq {g : X → ℝ} (hg : Integrable g μ) :
    (lower μ).mean g = ∫ x, g x ∂μ := by
  change -(Statistic.upper μ id).mean (-g) = _
  rw [Statistic.upper_eq μ id (show Integrable (-g) μ from hg.neg)]
  simp only [id_eq, Pi.neg_apply, integral_neg, neg_neg]

end

open _root_.MeasureTheory

omit [VelocityKit] [GenericKit] [SlopeTensor B.R] [NeutralTensor B.R] [(B.prime p).Central] in
lemma lower_fd d (b : Menu r A) a i :
    (lower (B.prime p).law).mean (Duration.length f r A d b a i) =
      gap (offer f r A d b a i) 0 / Duration.unit f r A i := by
  rw [lower_eq, Duration.mean_length]
  exact (Duration.length_continuous ..).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end OAI.NumberTheory.Langlands.LatticeModifications.Stack
