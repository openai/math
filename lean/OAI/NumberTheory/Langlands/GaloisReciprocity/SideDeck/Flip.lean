module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Sky.SlabLaw
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck.Mask
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck.Deficit
import OAI.NumberTheory.Langlands.TapePrimes

/-!
# Comparing pair intersections by cross price and slab subdivision

For low to high deck flip (P8 §72). Given scalar energy law on slabs.
At full-label scalar twin slabs we compare the two (low and high)
arithmetic pair intersections of finite-fee cuts. Both ranks are close
to the common cross price by `cross_bounds`. Indeed the scalar deficit
is quadratic in slab length by hypothesis, and scalar lens rank is
contact on both sides (even before averaging over evaluations, the high
deck's transformed contact is the same for slabs, since they depend only
on time).

Pair rank adds over splitting by masks. Thus subdivide both slabs in
concert. Only diagonal pairs matter since off-diagonal pairs have scalar
contact zero. Now quadratic error implies equality. Conclude by fitting
any two twin slots inside a pair of twin slabs.
-/

@[expose] public section

noncomputable section

/-! ## Scalar slab geometry -/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck

open ArithmeticIntersections Seat Filter _root_.MeasureTheory

variable {R : Arith} {K : Sky} {S : Static} {k : Seat R K} {b : MountOp S R}
variable {F : Surface K S} {s : Side} {D : SideDeck k b F s}
variable {X Y U V : Shape K} {d : Shot} {w t : ℝ} {A : Alphabet}

/-- Left endpoint (slab). -/
def box (K : Sky) (c l r : ℝ) : Shape K :=
  ⟨.low, Profile.slab l r c⟩

def jump (d : Shot) : ℝ := d.index * logPrime d.p

/-- Right endpoint. -/
abbrev mate (K : Sky) (d : Shot) (c l r : ℝ) :=
  box K c (l + jump d) (r + jump d)

variable {c l r m l' r' : ℝ}

private theorem box_eq (z : K.Z) :
    (box K c l r).thick z = if l < z.1.toAdd ∧ z.1.toAdd ≤ r then max c 0 else 0 := by
  simp [box, Profile.slab, Profile.coe_bar, Set.indicator]

theorem box_regular (law : K.SlabLaw) : (box K c l r).Regular := law.regular ..

theorem box_mask (hl : l ≤ l') (hr : r' ≤ r) : (box K c l' r').Mask (box K c l r) := by
  refine Eventually.of_forall fun z => ?_
  rw [box_eq, box_eq]
  grind

theorem mate_mask (hl : l ≤ l') (hr : r' ≤ r) :
    (mate K d c l' r').Mask (mate K d c l r) :=
  box_mask (add_le_add hl le_rfl) (add_le_add hr le_rfl)

theorem box_add (hl : l ≤ m) (hr : m ≤ r) :
    ((box K c l m).thick + (box K c m r).thick).toFun =ᵐ[K.κ] (box K c l r).thick := by
  refine Eventually.of_forall fun z => ?_
  simp only [Profile.add_apply, box_eq]
  grind

theorem mate_add (hl : l ≤ m) (hr : m ≤ r) :
    ((mate K d c l m).thick + (mate K d c m r).thick).toFun =ᵐ[K.κ] (mate K d c l r).thick :=
  box_add (add_le_add hl le_rfl) (add_le_add hr le_rfl)

theorem box_band : (box K c l r).InBand l r := by
  refine Eventually.of_forall fun z => ?_
  rw [box_eq, Set.mem_Icc]
  grind

private theorem box_contains (bd : ∀ z, X.thick z ≤ c)
    (h : X.InBand l r) (hl : l' < l) (hr : r ≤ r') :
    X.Starts (box K c l' r') := by
  unfold Shape.InBand at h
  unfold Shape.Starts
  filter_upwards [h] with z hz
  by_cases ne : X.thick z = 0
  · exact ne.trans_le ((box K c l' r').thick.nonneg z)
  rw [box_eq, ite_eq_left ⟨hl.trans_le (hz ne).1, (hz ne).2.trans hr⟩]
  exact (bd z).trans (le_max_left ..)

theorem box_pair (h : d.Aims X Y) :
    ∃ c l r : ℝ, 0 < c ∧ l < r ∧ X.Starts (box K c l r) ∧ Y.Starts (mate K d c l r) ∧
      d.Aims (box K c l r) (mate K d c l r) := by
  obtain ⟨_, l, r, lt, hx, hy⟩ := h.twin
  obtain ⟨cx,bx⟩ := X.thick.isSignal.bdd
  obtain ⟨cy,by'⟩ := Y.thick.isSignal.bdd
  let c := max (max cx cy) 1
  let r' := max r l
  have le : r' - logPrime d.p < l := by
    rw [sub_lt_iff_lt_add, max_lt_iff]
    constructor <;> linarith [logPrime_pos d.p]
  obtain ⟨l', a, b'⟩ := exists_between le
  refine ⟨c, l', r', one_pos.trans_le (le_max_right ..), b'.trans_le (le_max_right ..),
    box_contains ?_ hx b' (le_max_left ..),
    box_contains ?_ hy (add_lt_add_of_lt_of_le b' le_rfl)
      (add_le_add (le_max_left ..) le_rfl), h.valid.aims box_band box_band (by linarith)⟩
  · exact fun z => ((le_abs_self _).trans (bx z)).trans
      ((le_max_left ..).trans (le_max_left ..))
  · exact fun z => ((le_abs_self _).trans (by' z)).trans
      ((le_max_right ..).trans (le_max_left ..))

private theorem dual_eq (f : Profile K.G) (z : K.Z) :
    Side.high.form f z = Real.exp (-z.1.toAdd) * f z⁻¹ := by
  simp [Side.form_high, Profile.dual]


private theorem rate_mul (p : Nat.Primes) (j : ℤ) (u : ℝ) :
    rate p (-j) (-u) * Real.exp u * Real.exp (u + j * logPrime p) = rate p j u := by
  unfold rate
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, Int.cast_neg, neg_mul]
  congr 2
  grind

private theorem both_contact (e : k.P.Eval d.p) :
    k.contact d.p (d.offset s) e (s.form X.thick) (s.form (box K c l r).thick) =
      k.contact d.p d.index e X.thick (box K c l r).thick := by
  cases s
  · rfl
  unfold contact Shot.offset
  rw [← integral_inv_eq_self]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  let z₁ := k.hop d.p (-d.index) e z⁻¹
  have t : -z₁.1.toAdd = z.1.toAdd + d.index * logPrime d.p := by
    unfold z₁
    rw [hop_time]
    simp
    ring
  have eq : (box K c l r).thick z₁⁻¹ = (box K c l r).thick (k.hop d.p d.index e z) := by
    rw [box_eq, box_eq, hop_time, show z₁⁻¹.1.toAdd = -z₁.1.toAdd from rfl, t]
  dsimp only
  rw [dual_eq, dual_eq, inv_inv, eq, t, show z⁻¹.1.toAdd = -z.1.toAdd from rfl, neg_neg,
    ← rate_mul d.p d.index z.1.toAdd]
  ring

namespace Ready

variable (Rdy : D.Ready)
include Rdy

theorem rk_box (h : d.Setting k s X (box K c l r) w t) :
    rk (D.pair d w t (⊤ : (F.slot X).Cut A) (⊤ : (F.slot (box K c l r)).Cut A)) =
      d.area X (box K c l r) := by
  rw [Rdy.pair_top h, ← (h.stop Rdy.law).integral_elength]
  simp_rw [h.elength Rdy.law, both_contact, b.r.rank_tile, mul_one]
  exact Rdy.law.avg_contact h.aims.valid _ _

theorem box_off (h : d.Setting k s (box K c l r) (mate K d c l' r') w t)
    (sep : r ≤ l' ∨ r' ≤ l)
    (x : (F.slot (box K c l r)).Cut A) (y : (F.slot (mate K d c l' r')).Cut A) :
    rk (D.pair d w t x y) = 0 := by
  apply le_antisymm
  · refine (rk_mono (Rdy.pair_mono h le_top le_top)).trans ?_
    apply (Rdy.rk_box h).trans_le
    rw [Shot.area, ← Rdy.law.avg_contact h.aims.valid]
    refine le_of_eq (integral_eq_zero_of_ae (Eventually.of_forall fun e => ?_))
    refine contact_zero _ _ _ _ (Eventually.of_forall fun z => ?_)
    rw [box_eq, box_eq, hop_time]
    unfold jump
    grind
  · exact (rk_ap_bot (X := _)).symm.trans_le (rk_mono bot_le)

end Ready
end OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck

/-! ## Flip by cross price and slab subdivision -/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck

open ArithmeticIntersections Seat Filter _root_.MeasureTheory

variable {R : Arith} {K : Sky} {S : Static} {k : Seat R K} {b : MountOp S R}
variable {F : Surface K S}
variable {X Y U V : Shape K} {d : Shot} {w t : ℝ} {A : Alphabet}

variable {c l r m : ℝ}

section
variable {s : Side} {D : SideDeck k b F s} [Arith.EvalRank]

private theorem right₂ (rd : D.Ready) (h : d.Setting k s X Y w t)
    (n : U.Mask Y) (n' : V.Mask Y) (add : (U.thick + V.thick).toFun =ᵐ[K.κ] Y.thick)
    (x : (F.slot X).Cut A) (y : (F.slot Y).Cut A) :
    rk (D.pair d w t x y) =
      rk (D.pair d w t x ((F.res n).cut y)) +
      rk (D.pair d w t x ((F.res n').cut y)) := by
  have k := rd.rk_pair_two h.flip n n' add y x
  simp only [pair_flip] at k
  exact k

private theorem box_split (rd : D.Ready) (le : l ≤ m) (le' : m ≤ r)
    (h : d.Setting k s (box K c l r) (mate K d c l r) w t)
    (x : (F.slot (box K c l r)).Cut A) (y : (F.slot (mate K d c l r)).Cut A) :
    rk (D.pair d w t x y) =
      rk (D.pair d w t ((F.res (box_mask le_rfl le')).cut x)
        ((F.res (mate_mask le_rfl le')).cut y)) +
      rk (D.pair d w t ((F.res (box_mask le le_rfl)).cut x)
        ((F.res (mate_mask le le_rfl)).cut y)) := by
  have mx := box_mask (K := K) (c := c) (le_refl l) le'
  have mx' := box_mask (K := K) (c := c) le (le_refl r)
  have my := mate_mask (K := K) (c := c) (d := d) (le_refl l) le'
  have my' := mate_mask (K := K) (c := c) (d := d) le (le_refl r)
  rw [rd.rk_pair_two h mx mx' (box_add le le') x y,
    right₂ rd (h.mono mx.starts (.refl _)) my my' (mate_add le le'),
    right₂ rd (h.mono mx'.starts (.refl _)) my my' (mate_add le le'),
    rd.box_off (h.mono mx.starts my'.starts) (.inl le_rfl),
    rd.box_off (h.mono mx'.starts my.starts) (.inr le_rfl), zero_add, add_zero]
end

private theorem subdivide {δ : ℝ} (P : ℝ → ℝ → Prop) (hδ : 0 < δ) (hr : l < r)
    (base : ∀ a b, l ≤ a → a < b → b ≤ r → b - a ≤ δ → P a b)
    (step : ∀ a m b, a ≤ m → m ≤ b → P a m → P m b → P a b) : P l r := by
  have go (n : ℕ) (a : ℝ) (ha : l ≤ a) (hb : a < r) (len : r - a ≤ n * δ) : P a r := by
    induction n generalizing a with
    | zero => simp at len; exact (hb.not_ge len).elim
    | succ n ih =>
      by_cases short : r - a ≤ δ
      · exact base _ _ ha hb le_rfl short
      have hm : a + δ < r := by linarith
      have pos : a < a + δ := by linarith
      rw [Nat.cast_succ, add_mul] at len
      exact step _ _ _ pos.le hm.le (base _ _ ha pos hm.le (by linarith))
        (ih _ (ha.trans pos.le) hm (by linarith))
  obtain ⟨n, hn⟩ := exists_nat_gt ((r - l) / δ)
  exact go n l le_rfl hr ((div_lt_iff₀ hδ).mp hn).le

private theorem error_small (law : K.SlabLaw) (hd : d.Valid K) (low : d.start = .low)
    (hc : 0 < c) (l r : ℝ) {ε : ℝ} (pos : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ a g, l ≤ a → a < g → g ≤ r → g - a ≤ δ →
      let X := box K c a g
      let Y := mate K d c a g
      priceTop X Y - d.area X Y ≤ ε * (g - a) := by
  obtain ⟨C,hC,δ,hδ,bd⟩ := law.mix d.p hd.1 d.j hd.2 l r c hc
  refine ⟨min δ (ε / (C+1)), lt_min hδ (by positivity), ?_⟩
  intro a g ha hg hr len X Y
  have bound : priceTop X Y ≤ d.area X Y + C * (g-a)^2 := by
    rw [Shot.area, Shot.contact, low]
    have j : jump d = d.j * Real.log d.p.val := by
      simp [jump, Shot.index, low, logPrime]
    unfold Y mate
    rw [j]
    exact bd _ _ ha hg hr (le_min_iff.mp len).1
  have le : C * (g - a) ≤ ε := by
    linarith [(le_div_iff₀ (by positivity : 0 < C + 1)).mp (le_min_iff.mp len).2]
  linear_combination bound + mul_le_mul_of_nonneg_right le (sub_nonneg.mpr hg.le)

variable [Arith.EvalRank] {D : Deck k b F}
variable (ready : ∀ s, (D s).Ready) (law : K.SlabLaw)
include ready law

local notation "L" => D Side.low
local notation "H" => D Side.high

private theorem box_lt (hd : d.Valid K) (low : d.start = .low) (hc : 0 < c)
    (lr : l < r) {ε : ℝ} (pos : 0 < ε) :
    ∀ (_ : ∀ s, d.Setting k s (box K c l r) (mate K d c l r) w t)
      (x : (F.slot (box K c l r)).Cut A) (y : (F.slot (mate K d c l r)).Cut A),
      Paid F x → Paid F y →
      |rk ((L).pair d w t x y) - rk ((H).pair d w t x y)| ≤ ε * (r - l) := by
  obtain ⟨δ,hδ,bd⟩ := error_small law hd low hc l r pos
  refine subdivide (fun l r => ∀ (_ : ∀ s, d.Setting k s (box K c l r) (mate K d c l r) w t)
      (x : (F.slot (box K c l r)).Cut A) (y : (F.slot (mate K d c l r)).Cut A),
      Paid F x → Paid F y →
      |rk ((L).pair d w t x y) - rk ((H).pair d w t x y)| ≤ ε * (r - l)) hδ lr ?_ ?_
  · intro a g ha ag gr le h x y fx fy
    have bounds (s) := (ready s).cross_bounds (h s) rfl
      (box_regular law) (box_regular law) fx fy
    have price := bd a g ha ag gr le
    dsimp only at price
    obtain ⟨ll,ul⟩ := bounds .low
    obtain ⟨lh,uh⟩ := bounds .high
    rw [(ready _).rk_box (h _)] at ul
    rw [(ready _).rk_box (h _)] at uh
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · intro a m g am mg ih ih' h x y fx fy
    have u := box_mask (K := K) (c := c) (le_refl a) mg
    have u' := box_mask (K := K) (c := c) am (le_refl g)
    have v := mate_mask (K := K) (d := d) (c := c) (le_refl a) mg
    have v' := mate_mask (K := K) (d := d) (c := c) am (le_refl g)
    have hs := (ready .low).slot
    have one := ih (fun s => (h s).mono u.starts v.starts) _ _
      (fx.res hs (box_regular law) (box_regular law) u)
      (fy.res hs (box_regular law) (box_regular law) v)
    have two := ih' (fun s => (h s).mono u'.starts v'.starts) _ _
      (fx.res hs (box_regular law) (box_regular law) u')
      (fy.res hs (box_regular law) (box_regular law) v')
    rw [box_split (ready .low) am mg (h _) x y, box_split (ready .high) am mg (h _) x y,
      add_sub_add_comm]
    exact (abs_add_le ..).trans ((add_le_add one two).trans_eq (by ring))

private theorem compareLow (low : d.start = .low)
    {v u} (hl : d.Setting k .low X Y w t) (hh : d.Setting k .high X Y v u)
    (rx : X.Regular) (ry : Y.Regular)
    {x : (F.slot X).Cut A} {y : (F.slot Y).Cut A} (fx : Paid F x) (fy : Paid F y) :
    rk ((L).pair d w t x y) = rk ((H).pair d v u x y) := by
  obtain ⟨c,l,r,hc,lr,mx,my,aim⟩ := box_pair hl.aims
  obtain ⟨W,h₁,h₂⟩ := ((aim.eventually_wide (k := k) (s := .low)).and
    (aim.eventually_wide (k := k) (s := .high))).exists
  obtain ⟨T,h₁,h₂⟩ := (h₁.and h₂).exists
  have h (s) : d.Setting k s (box K c l r) (mate K d c l r) W T := by
    cases s <;> assumption
  rw [(ready _).pairWeight hl (h₁.mono mx my), (ready _).pairWeight hh (h₂.mono mx my)]
  have same (s) :
      (D s).pair d W T (F.into mx x) (F.into my y) = (D s).pair d W T x y := by
    rw [pair, (ready s).sp_into (h s).broad_left, (ready s).sp_into (h s).broad_right]
    rfl
  rw [← same .low, ← same .high]
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  refine le_of_forall_pos_le_add fun ε pos => ?_
  rw [zero_add]
  have hs := (ready .low).slot
  exact (box_lt ready law hl.aims.valid low hc lr (div_pos pos (sub_pos.mpr lr)) h _ _
    ((Paid.into_iff hs (box_regular law) rx mx _).mpr fx)
    ((Paid.into_iff hs (box_regular law) ry my _).mpr fy)).trans_eq
      (div_mul_cancel₀ _ (sub_pos.mpr lr).ne')

theorem flipFair (hon : (L).Honest) : (H).Fair := by
  intro d X Y v u hh rx ry A x y fx fy
  obtain ⟨w,g⟩ := (hh.aims.eventually_wide (k := k) (s := .low)).exists
  obtain ⟨t,hl⟩ := g.exists
  rw [hon hl]
  change rk ((L).pair d w t x y) = rk ((H).pair d v u x y)
  cases e : d.start with
  | low => exact compareLow ready law e hl hh rx ry fx fy
  | high =>
    rw [← pair_flip (L), ← pair_flip (H)]
    exact compareLow ready law (by simp [e]) hl.flip hh.flip ry rx fy fx

end OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck
