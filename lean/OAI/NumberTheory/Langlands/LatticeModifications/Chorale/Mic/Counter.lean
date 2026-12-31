module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chorale.Pitch
import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Prices
import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Tail
import OAI.Combinatorics.Langlands.GapSup

/-!
# Receipt accounts
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Chorale

open Filter Set
open scoped Topology

set_option autoImplicit false

open Lucent Crystal Crystal.Singer
open scoped Ac

universe u
variable {I : Type u} {U : UFrame I}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)] [∀ i, TauDepth (C i)]
  [Serre.Available.{u}] {ι S : Type} [Fintype ι]
open scoped BigOperators Classical
variable {X : Mic U C ι S} {m : Month S} {ω : ℝ}

/-!
## Raw fee accounts

Tag receipts converted to Reed/Bow by choosing fee representatives.
Two accounting lemmas: season-box caps, and raw “usable” conversion to stamp
for tied sticker units.
-/

section
namespace Mic

variable (X)

abbrev Marks (L : I → Type) := ∀ i, L i → Sb (X.obj i)
abbrev Notes (L : I → Type) (κ : Type) := ∀ i, L i → (κ → ℝ) → Sb (X.obj i)

/-- Money and fee representative for one month. -/
structure Slip (x : X.Cut) where
  cost : X.Raw
  rep : X.read cost = x
  cash : I → ℝ
  pos : ∀ᶠ i in U.f, 0 < cash i

variable {X} {x : X.Cut} {κ : Type}

abbrev Slip.reed (u : X.Slip x) {L : I → Type} (T : X.Marks L) (i) : Reed (C i) (L i) where
  obj := X.obj i
  cost := u.cost i
  unit := u.cash i
  tag := T i

abbrev Slip.bow (u : X.Slip x) {L : I → Type} (T : X.Notes L κ) (i) : Bow (C i) (L i) κ where
  obj := X.obj i
  cost := u.cost i
  unit := u.cash i
  tag := T i

/-- The slip currency is tied at levy `B`. -/
def Slip.Tied (u : X.Slip x) (r : Issue U ω m) (B : ℝ) :=
  ∀ᶠ i in U.f, u.cash i = X.sound.unit i * (X.amount * r.g i) * B

lemma Slip.usable (hw : 0 < ω) (u : X.Slip x) {r : Issue U ω m} {B : ℝ}
    (tied : u.Tied r B) (T : X.Marks r.L) (b : I → Tempo) (y : I → ℝ)
    (width : ∀ i, X.sound.width i = (b i).w) :
    ∀ᶠ i in U.f, X.amount * r.credit i * (B * (u.reed T i).usable (b i).w (y i)) =
      X.stamp (fun j => Finset.univ.sup fun l => tail (y j) (T j l)) u.cost i := by
  filter_upwards [r.number_pos hw, u.pos, tied] with i hn hp hi
  let val := gap (Finset.univ.sup fun l => tail (y i) (T i l)) (u.cost i)
  change X.amount * r.credit i * (B * (val / (r.number i * (u.cash i * (b i).w)))) =
    val / X.sound.scale i
  rw [← mul_div_assoc, ← mul_div_assoc, ← width, div_eq_div_iff
    (mul_pos hn (mul_pos hp (X.sound.width_pos i))).ne' (X.sound.scale_pos i).ne', hi]
  unfold Issue.credit Sound.scale
  ring

omit [Serre.Available.{u}] in
private lemma bill_le [Fintype κ] (B : Box κ) (p) : B.bill p ≤ 1 := by
  refine le_trans (le_abs_self _) ?_
  rw [Box.bill, Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun k _ => ?_)
  rw [Box.share]
  split
  · rw [abs_sub_le_iff]
    exact ⟨(sub_le_self _ ((p k).nonneg _)).trans ((p k).le_one _),
      (sub_le_self _ ((p k).nonneg _)).trans ((p k).le_one _)⟩
  · rw [abs_of_nonneg ((p k).nonneg _)]
    exact (p k).le_one _

omit [Serre.Available.{u}] in
lemma soften (m : Month S) {c z t K ε : ℝ} (ht : 0 < t) (hz : z ≤ K) (he : m.err * K ≤ ε)
    (h : c ≤ t * ((1+m.err)*z)) : c / t ≤ z + ε := by
  refine ((div_le_iff₀' ht).mpr h).trans ?_
  rw [add_mul, one_mul]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hz m.drill.pos.le).trans he)

omit [Serre.Available.{u}] in
lemma swell_bounds [Fintype S] {L : I → Type} (p : Pitches L S) (G : ℝ) (i l) :
    swell p G i l ∈ Icc 0 (Real.exp G ^ Fintype.card S) := by
  have h0 (k : S) := mul_nonneg (Real.exp_pos G).le ((p i l k).nonneg G)
  refine ⟨Finset.prod_nonneg (fun k _ => h0 k), ?_⟩
  rw [← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun k _ => h0 k)
    (fun k _ => mul_le_of_le_one_right (Real.exp_pos _).le ((p i l k).le_one _))

lemma envelope [Fintype κ] (r : Series S U ω) (b : I → Tempo) (A : Month S → Stencil ι)
    (u : Month S → X.Slip x) (T : ∀ m, X.Notes (r m).L κ)
    (p : ∀ m, Pitches (r m).L κ) (k : ∀ m i, (r m).L i → ℝ)
    (K : ℝ) (hk : ∀ m i l, k m i l ∈ Icc 0 K)
    (tiles : ∀ m, (X.voice (A m)).Tiles b m.err (u m).cash (k m) (p m) (T m)) :
    Envelope (L := r.L) (season S U) (fun j => b j.2)
      (fun j => (u j.1).bow (T j.1) j.2)
      (fun j => p j.1 j.2) (fun j => k j.1 j.2) where
  valid := (UFrame.eventually_prod _).mpr (.of_forall fun m => by
    filter_upwards [(u m).pos, (tiles m).valid] with i hi hv
    exact ⟨hi, fun l => (hv l).2, fun l => (hv l).1⟩)
  cells := by
    intro B hB ε he
    refine (UFrame.eventually_prod _).mpr ((err_small K he).mono fun m hm => ?_)
    filter_upwards [(u m).pos, (tiles m).cap B hB] with i hi hv l
    apply soften m hi _ hm
    · rw [← mul_assoc (1 + m.err)]
      exact hv l
    · exact (mul_le_of_le_one_right (hk m i l).1 (bill_le ..)).trans (hk m i l).2

lemma Paid.debt {b : I → Tempo} {v : ℝ} (p : X.Paid v b x)
    (hw : 0 < ω) (B : ℝ) (hp : 0 < B) (r : Series S U ω)
    (u : Month S → X.Slip x) (tied : ∀ m, (u m).Tied (r m) B)
    (T : ∀ m, X.Marks (r m).L)
    (d : I → ℝ) (t : Month S → X.Raw)
    (ht : ∀ m, X.read (t m) ≤ X.high 0)
    (shift : ∀ m, ∀ᶠ i in U.f,
      (Finset.univ.sup fun l => tail (d i) (T m i l)) = tail (b i).w (t m i)) :
    Fits (season S U) (fun j => ((u j.1).reed (T j.1) j.2).usable (b j.2).w (d j.2)) 0 := by
  refine fits_of_upper (x := 0) (mul_pos (mul_pos p.pos hw) hp) ((r.principal _).mul_const _) fun m => ?_
  have hle : X.read (fun i => Finset.univ.sup fun l => tail (d i) (T m i l)) ≤ X.read (u m).cost := by
    rw [(u m).rep]
    refine le_trans ?_ ((read_lower (ht m)).trans ((p.low_le _).trans p.fee.1))
    refine X.sound.sub_mono ((shift m).mono fun i hi => ?_)
    rw [hi, p.width]
  filter_upwards [(u m).usable hw (tied m) (T m) b d p.width, stamp_small hle m.drill.pos]
      with i hi hs
  simp only [mul_zero, zero_add]
  rw [mul_assoc, hi]
  exact hs

end Mic

end

/-!
## Tied currencies: fast and whole bills
-/

section
namespace Mic

variable [Fintype S] {x : X.Cut} {b : I → Tempo} {G : ℝ}

lemma fast [∀ i, (len (C i)).DepthBounded]
    (hw : 0 < ω) (px : X.Pure) (pay : X.Paid ω b x)
    (vb : ∀ᶠ i in U.f, (b i).Valid) (d : ℕ) (hg : 0 < G)
    (r : Series S U ω) (p : ∀ m, Pitches (r m).L S)
    (u : Month S → X.Slip x)
    (tied : ∀ m, (u m).Tied (r m) (levy d G ^ Fintype.card S))
    (T : ∀ m, X.Marks (r m).L)
    (A : Month S → Stencil ι) (fits : ∀ m, X.FitsStencil (A m))
    (rap : ∀ m, (X.voice (A m)).Rapid b d (m.program hg) (r m).g (u m).cash (p m) (T m)) :
    Fast (L := r.L) (season S U) (fun k => b k.2) d (fun k => p k.1 k.2) G
      (fun k => (u k.1).reed (T k.1) k.2) (X.cost x) where
  tempered := ⟨_, px.tremolo hw r p A fits (fun m => (rap m).cal), px.clear_one hw pay⟩
  valid := (UFrame.eventually_prod _).mpr (.of_forall fun m => by
    filter_upwards [(u m).pos, (rap m).valid] with i hi hv
    exact ⟨hi, hv⟩)
  cap ε he := by
    refine (UFrame.eventually_prod _).mpr
      ((err_small (Real.exp G ^ Fintype.card S) he).mono fun m hm => ?_)
    filter_upwards [(u m).pos, (rap m).cap] with i hi hc l
    exact soften m hi (swell_bounds (p m) G i l).2 hm (hc l)
  debt := by
    refine pay.debt hw _ (pow_pos (levy_pos d hg) _) r u tied T
      (fun i => (b i).y + (b i).w) (fun m i => Finset.univ.sup fun l => tail (b i).y (T m i l))
      (fun m => (rap m).reaches.dock) (fun m => ?_)
    filter_upwards [vb] with i hi
    rw [tail_finset_sup]
    exact Finset.sup_congr rfl fun _ _ => tail_add hi.y hi.w.le _
  reaches := by
    have heq : X.tab (X.high 0) x = X.amount * ω * (1-X.cost x) := by
      rw [pay.fee_tab pay.fee, pay.eqn]
    refine fits_of_lower (mul_pos px.pos hw) (r.principal _) ((X.spec 0).μ.real univ + 1)
      (.of_forall fun m => ?_)
    filter_upwards [px.bill (fits m) m.drill.pos m.drill.lt le_rfl (rap m).reaches pay.fee.1 (u m).rep.le,
      (u m).usable hw (tied m) (T m) b (fun i => (b i).y) pay.width] with i hi hu
    exact heq.ge.trans (hi.trans (add_le_add hu.ge le_rfl))

variable {n : Type} [Fintype n]

lemma whole (hw : 0 < ω) {R : ℝ} (pay : X.Paid (ω * R) b x)
    (d : ℕ) (hg : 0 < G)
    (r : Series S U ω) (p : ∀ m, Pitches (r m).L S) (q : ∀ m, n → Pitches (r m).L S)
    (u : Month S → X.Slip x)
    (tied : ∀ m, (u m).Tied (r m) (levy d G ^ Fintype.card S))
    (T : ∀ m, X.Notes (r m).L (n × S))
    (chor : ∀ m, (X.voice default).Chorus b (m.program hg) (u m).cash (p m) (q m) (T m)) :
    Whole (L := r.L) (season S U) (fun k => b k.2) d
      (fun k => p k.1 k.2) (fun j k => q k.1 j k.2) G R
      (fun k => (u k.1).bow (T k.1) k.2) (X.cost x) where
  envelope := envelope r b (fun _ => default) u T (fun m => voices (q m))
    (fun m => swell (p m) G) _ (fun m => swell_bounds (p m) G) (fun m => (chor m).tiles)
  debt := pay.debt hw _ (pow_pos (levy_pos d hg) _) r u tied (fun m i l => T m i l 0)
    (fun i => (b i).w) (fun m i => Finset.univ.sup fun l => T m i l 0)
    (fun m => (chor m).lands) (fun m => .of_forall fun _ => (tail_finset_sup ..).symm)
  gives := by
    refine fits_of_upper (mul_pos pay.pos hw) (r.principal _) fun m => ?_
    let top := fun i => Finset.univ.sup fun l => tail 0 (T m i l 0)
    have h : X.read top ≤ X.high 0 := by
      simpa only [Voice.Dock, top, tail_zero] using! (chor m).lands
    have fee : X.Fee (X.read (u m).cost) := (u m).rep.symm ▸ pay.fee
    have heq : X.tab (X.high 0) (X.read (u m).cost) = X.amount * ω * (R * (1-X.cost x)) := by
      rw [(u m).rep, pay.fee_tab pay.fee, pay.eqn]
      simp only [mul_assoc]
    filter_upwards [pay.stamp_upper h fee m.drill.pos,
      (u m).usable hw (tied m) (fun i l => T m i l 0) b 0 pay.width] with i hi hu
    exact hu.le.trans (hi.trans (add_le_add heq.le le_rfl))

end Mic

end

/-!
## Slow bills

For the slow side we use a tighter mechanism than total remaining rank.
Local fee ascents are selected against a cost function. We insert as cost
the uses after debt on *individual* labels; this covers the ascent and
bounds slow Tune increments.
-/

section
namespace Mic

open Combinatorics.Langlands

variable [Fintype S] {x : X.Cut} {b : I → Tempo} {G : ℝ}

variable {d : ℕ}

lemma Pure.reach (px : X.Pure) (hw : 0 < ω) (pay : X.Paid ω b x) (hg : 0 < G)
    (r : Issue U ω m) {p : Pitches r.L S}
    (u : X.Slip x) (T : X.Notes r.L S)
    {A : Stencil ι} (fits : X.FitsStencil A)
    (gen : (X.voice A).Gentle b d (m.program hg) r.g u.cash p T)
    (h : Hunt S) (hh : h ∈ (m.program hg).hunts) :
    ∀ᶠ i in U.f, X.amount * ω * (px.tune hw pay.fee).raise h.paid h.s ≤
      X.amount * r.credit i * (1+m.err) *
        (weight d h.s * 𝔼 l, (u.bow T i).solo (b i).w (b i).x h.paid h.s l) +
      ((X.spec h.s).μ.real univ + 1) * m.err := by
  let y i l s := tail (b i).x (T i l s)
  let c i l := gap (y i l h.s) (u.cost i ⊔ h.paid.sup (y i l))
  obtain ⟨F,lift,dock,budget⟩ := gen.select h hh c (fun _ _ => gap_nonneg ..)
  let batch := (X.voice A).batch b T F
  let v : X.Raw := fun i => u.cost i ⊔ h.paid.sup fun s => batch s i
  have hv : X.read v ≤ x ⊔ X.prior h.paid := by
    change X.sound.sub (u.cost ⊔ _) ≤ _
    erw [Sound.sub_sup, sub_fsup]
    refine sup_le_sup u.rep.le (Finset.sup_mono_fun (fun s hs => ?_))
    rw [sup_eq_left.mpr (h.good _ hs)]
    exact dock s hs
  filter_upwards [px.pay_raise hw pay.fee (fun k => (h.pos k).le) fits h.paid lift hv,
    budget, u.pos] with i hi hb hp
  refine hi.trans (add_le_add (stamp_pay r _ _ ?_) le_rfl)

  have hm : gap (batch h.s i) (v i) ≤ ∑ l ∈ F i, c i l :=
    (gap_sup_left ..).trans <| Finset.sum_le_sum fun l hl => gap_anti_right
      (sup_le_sup le_rfl (Finset.sup_mono_fun fun _ _ => Finset.le_sup hl)) _
  let val := X.sound.unit i * (X.amount * r.g i) * ((1+m.err) * weight d h.s)
  calc
    _ ≤ ∑ l ∈ F i, c i l := hm
    _ ≤ val * (∑ l, c i l) / u.cash i := (le_div_iff₀' hp).mpr hb
    _ = _ := by
      change _ = X.sound.width i * (val * ∑ l, c i l / (u.cash i * (b i).w))
      rw [← Finset.sum_div, ← mul_div_assoc val, ← pay.width, ← div_div]
      -- denominator cancellation
      rw [mul_div_cancel₀ _ (X.sound.width_pos _).ne']

/-- A redeemed fee representative, good even on individual labels. -/
def Redeemed {L : I → Type} (u : X.Slip x) (b : I → Tempo) (T : X.Notes L S) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, ∀ l,
    gap (tail ((b i).x + (b i).w) (T i l 0)) (u.cost i) ≤ ε * (u.cash i * (b i).w)

/-- Enlarge the raw cost representative if needed to carry individual debt claims. -/
lemma Paid.redeem (pay : X.Paid ω b x)
    {L : I → Type} [∀ i, Fintype (L i)] (v : X.Raw) (hv : X.read v = x)
    (cash : I → ℝ) (hp : ∀ᶠ i in U.f, 0 < cash i)
    {A : Stencil ι} {Q : Program S} {g : I → ℝ} {p : Pitches L S} {T : X.Notes L S}
    (gen : (X.voice A).Gentle b d Q g cash p T) :
    ∃ u : X.Slip x, u.cash = cash ∧ v ≤ u.cost ∧ Redeemed u b T := by
  obtain ⟨t, ht, spec⟩ := gen.debt
  have low : X.read t ≤ x := ht.le.trans ((pay.low_le _).trans pay.fee.1)
  have rep : X.read (v ⊔ t) = x :=
    (X.sound.sub_sup ..).trans (by change X.read v ⊔ X.read t = x; rw [hv, sup_eq_left.mpr low])
  refine ⟨⟨_, rep, _, hp⟩, rfl, le_sup_left, fun ε he => ?_⟩
  filter_upwards [spec ε he] with i hi l
  exact (gap_anti_right le_sup_right _).trans (hi l)

lemma slow [∀ i, (len (C i)).DepthBounded] (hw : 0 < ω)
    (px : X.Pure) (pay : X.Paid ω b x) (hg : 0 < G)
    (r : Series S U ω) (p : ∀ m, Pitches (r m).L S)
    (u : Month S → X.Slip x)
    (T : ∀ m, X.Notes (r m).L S)
    (A : Month S → Stencil ι) (fits : ∀ m, X.FitsStencil (A m))
    (gen : ∀ m, (X.voice (A m)).Gentle b d (m.program hg) (r m).g (u m).cash (p m) (T m))
    (redeem : ∀ m, Redeemed (u m) b (T m)) :
    Slow (L := r.L) (season S U) (fun k => b k.2) d (fun k => p k.1 k.2)
      (fun k => (u k.1).bow (T k.1) k.2) (X.cost x) where
  envelope := envelope r b A u T p _ 1 (fun _ _ _ => ⟨zero_le_one, le_rfl⟩)
    (fun m => (gen m).tiles)
  debt := by
    intro ε he
    refine (UFrame.eventually_prod _).mpr (.of_forall fun m => ?_)
    filter_upwards [(u m).pos, redeem m ε he, (r m).labels hw] with i hi hp ne
    rw [Pi.zero_apply, zero_add]
    have hpos : 0 < (u m).cash i * (b i).w := mul_pos hi (pay.width i ▸ X.sound.width_pos i)
    exact Finset.expect_le Finset.univ_nonempty (fun l _ => (div_le_iff₀ hpos).mpr (hp l))
  reaches := by
    refine ⟨_, _, px.tremolo hw r p A fits (fun m => (gen m).cal), px.clear_one hw pay,
      px.below hw pay.fee, px.paid_volume hw pay, ?_⟩
    intro P hp s hs
    let h : Hunt S := ⟨s, hs, P, hp⟩
    exact fits_of_lower (mul_pos px.pos hw) (r.gross _) ((X.spec s).μ.real univ + 1)
      ((hunts hg h).mono fun m hh =>
        px.reach hw pay hg (r m) (u m) (T m) (fits m) (gen m) h hh)

end Mic

end

end OAI.NumberTheory.Langlands.LatticeModifications.Chorale
