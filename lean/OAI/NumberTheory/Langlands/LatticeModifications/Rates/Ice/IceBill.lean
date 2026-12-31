module

public import OAI.NumberTheory.Langlands.LatticeModifications.RatesSnow
public import OAI.NumberTheory.Langlands.LatticeModifications.PriceLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Feedback
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayCompose

/-!
# Icing: pricing one full cold bank

Given layers witnessing sparse nets in each detector color and
coverage of each required charge by at least one long ring,
derives the negative bill with a cold target.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Ice

open CategoryTheory.Langlands

open FieldSetup Scope Quake MGL EN Real Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {q : l.Quake} {s : Bool}

section Ticket
variable {m : Micro} (k : Fin m.trunc) (M : Bool) (x : Chip)

def rack : Stock m where
  Leaf := m.coldBank k M
  worker i := i.val.getD (k,true)
  chip _ := x

set_option backward.isDefEq.respectTransparency.types false in
lemma leaves : Fintype.card (rack k M x).Leaf ≤ 2 := by
  simpa [rack] using show (m.coldBank k M).card ≤ 2 from by
    cases M <;> simp [Micro.coldBank]

def crew (n : ℝ) (hn : 0 < n) : Crew (rack k M x) k x n M :=
  ⟨⟨some (k,true), by cases M <;> simp [Micro.coldBank]⟩,
    ⟨some (k,!M), by cases M <;> simp [Micro.coldBank]⟩,
    rfl, rfl, rfl, rfl, hn⟩

variable [GenericKit.{0}] {K : LabelKit} {A : RateAtlas K}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [SemTensor C] {D : Vox A p C}

def tunes (t : S.clock.Color) (y : q.Site s) :
    (rack k M x).Songs S.chassis p := fun _ => y.songs t m _

set_option backward.isDefEq.respectTransparency.types false in
lemma deliver {I : Type} [Fintype I] {y : I → q.Site s} {t : S.clock.Color} {H : ℝ}
    {lo hi tol}
    (h : Pays H (fun i => (rack k M x).ticket D H (tunes k M x t (y i)))
      (rack k M x).target lo hi ((rack k M x).target * tol)) :
    let lot := (m.leafTail 0) ^ (m.coldBank k M).card
    Pays H (fun i => genRed H (D.weave.tuck
      (fun j => D.leaf x ((y i).songs t m j) 0) (m.coldBank k M)))
      lot lo hi (lot * tol) := by
  let pwr := (rack k M x).target
  let task (z : (rack k M x).Leaf → m.Leaf) :=
    Pays H (fun i => genRed H (D.weave.weave (.pack _)
      (fun j => D.leaf x ((y i).songs t m (z j)) 0))) pwr lo hi (pwr*tol)
  have hval : pwr = (m.leafTail 0) ^ (m.coldBank k M).card := by
    simp [pwr, Stock.target, rack]
  rw [← hval]
  change task (fun j => j.val)
  have e : (fun j => some ((rack k M x).worker j)) = (fun j => j.val) := by
    funext ⟨j,hj⟩
    cases j with
    | some => rfl
    | none => cases M <;> simp [Micro.coldBank] at hj
  rw [← e]
  exact h

end Ticket

/-- Mesh proximity usable on variant-none short recuts. -/
def Hook (t : S.clock.Color) (d r : ℝ) (x y : q.Site s) : Prop :=
  ∀ b j, j < 1 → ∃ g ∈ S.chart.cube r,
    (x.path (S.dial t none) b j).See (y.path (S.dial t none) b j) (S.move b g) d

variable {m : Micro} {I : Type} [Fintype I]

/-- Accounting, after colors/colors capacity set. -/
structure IceMath (m : Micro) (L : ℝ) (x : Chip) (loss H u d : ℝ) : Prop where
  leaves : 2 ≤ m.lg^10
  total : x.width ≤ rawCap m
  colors : L ≤ rawCap m
  counter : Counter (rawCap m) u H
  count : exp (m.lg^20) ≤ pot m.M 0.0001
  toll : super m * u ≤ m.coldTol u
  loss_big : 1 / rawCap m ^ 10 ≤ loss
  dur_pos : 0 < d
  dur_max : d ≤ rawCap m ^ 3 * u
  low : H + u / rawCap m ≤ d * loss / 8
  high : u / rawCap m ≤ m.coldFee u

variable [GenericKit.{0}] {K : LabelKit} {A : RateAtlas K}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] {D : Vox A p C}
variable {f : Fleet A p} {k : Fin m.trunc} {M : Bool} {x : Chip}
  {L η big b loss d u H : ℝ} {n : ℕ} {U : Set l.J}
  {t : S.clock.Color} {J : Set (AutoSpace S.n F)}
  {y : I → q.Site s} {target : I} {inside : I → Prop}

open scoped Classical

/-- A coloring consists of finite sets of detector samples, one for each bank. -/
structure Nets (M : Bool) (U : Set l.J) (r : ℝ) (t : S.clock.Color) (d mesh : ℝ)
    (y : I → q.Site s) (a : I) (inside : I → Prop)
    {Z : Type} (sets : Z → Set I) : Prop where
  apart (z) : (sets z).Pairwise fun i j => Shield U r (y i) (y j)
  far (z) (i) : i ∈ sets z → Far U r M (y i) (y a)
  cover (i) : ¬inside i → ∃ z, ∃ j ∈ sets z, Hook t d mesh (y i) (y j)

def Price (D : Vox A p C) (k : Fin m.trunc) (M : Bool) (x : Chip) (t : S.clock.Color)
    (u H : ℝ) (y : I → q.Site s) (a : I) (inside : I → Prop) : Prop :=
  let w := rack k M x
  Pays H (fun i => w.ticket D H (tunes k M x t (y i)))
    w.target
    (fun i => if inside i then 0 else H)
    (fun i => if i = a then m.coldFee u else H)
    (w.target * m.coldTol u)

variable (hmath : IceMath m L x loss H u d)
  (hs : SnowBank l f.tuner n U q.shape s t big η J m)
  (hr : SnowRings S f.tuner b η m)
  (hweek : f.RawWeek S.chassis m) (hd : f.has D)
  (hc : f.Consistent D) (hair : D.OnAir S.chassis x m)
  (hI : (Fintype.card I : ℝ) ≤ exp (m.lg^20))
  (hb : ∀ i, (y i).string.Bounded n) (hl : ∀ i, (y i).label ∈ J)
  (hcl : ∀ i j, ((y i).songs t m j).Clear)

include hmath hs hr hweek hd hc hair hI hb hl hcl

set_option backward.isDefEq.respectTransparency.types false in
private lemma fromHire {R : Reel S.clock} {g : R.Groups}
    (k' : Hire (rack k M x) R)
    {sets : Option g.Color → Set I}
    (hn : Nets M U (big * m.rowScale true) t d (4 * (b * m.rowScale true))
      y target inside sets)
    (hf : k'.RawFits g)
    (he : ∀ c, loss = g.mass m c * η)
    (blend : ∀ c, Blend k' g c M)
    (hv : ∀ j, k'.variant j = none ∧ (k'.recut j).val < 1) :
    Price D k M x t u H y target inside := by
  rw [← hc.tuner] at hs hr
  have listen := hweek.listens hf hd
  rw [← hc.tuner] at listen
  let songs := fun i => tunes k M x t (y i)
  let fm := fun i => k'.film (songs i)
  let band := k'.raw D.tuner S.chassis
  let test : band.Tests D.choir g := fun c =>
    .sparse (band.sprig D.choir g c (fun i : sets c => fm i) loss)
  have htest (i) : k'.Testable D m.coarse (songs i) :=
    ⟨fun _ => hair.taut (hcl i _), fun _ => hcl _ _ _⟩
  have rd (i c) : ReadyFilm S g c (fm i) m.coarse := fun _ => (htest i).2 _
  have fm_match (i c) : FrostMatch k' g c n t (y i) (fm i) :=
    ⟨hb _, fun _ => rfl⟩
  have fits : band.TestsFit D.choir m (rawCap m) u test := by
    intro c
    refine ⟨⟨?_, ?_⟩, fun p e => by cases e⟩
    · change (Fintype.card (sets c) : ℝ) ≤ _
      exact le_trans (by exact_mod_cast Fintype.card_subtype_le (sets c)) (hI.trans hmath.count)
    · exact fun i => (listen c).2 (htest i.val).2
  unfold Price
  refine Pays.mono (hweek.price hd hf hmath.counter fits htest ?_)
    (rack k M x).target_pos.le le_rfl le_rfl le_rfl ?_
  · intro i
    constructor
    · split
      · exact Or.inl le_rfl
      rename_i hi
      obtain ⟨c,j,hj,hij⟩ := hn.cover i hi
      refine Or.inr ⟨fun e => if e = c then d*loss/8 else 0, fun e => ?_, by simpa using hmath.low⟩
      left
      dsimp only
      split
      · subst e
        right
        refine ⟨⟨j,hj⟩, ?_⟩
        have hring := hr k' g c (Q := D.choir)
        rw [← he] at hring
        have hloss : 0 ≤ loss := le_trans (by have := rawCap_pos m; positivity) hmath.loss_big
        refine hring hc.choir (rd i c) (rd j c) hmath.dur_pos hmath.dur_max ?_
          (half_le_self hloss) le_rfl
        intro r
        rw [(fm_match i c).2 r, (fm_match j c).2 r, (hv r).1]
        exact hij _ _ (hv r).2
      · exact Or.inl le_rfl
    · split
      · subst i
        refine Or.inr ⟨fun _ => 0, fun c => ?_, by simpa using hmath.high⟩
        refine ⟨?_,le_rfl⟩
        exact (hs (blend c) hc.choir rfl (fun j : sets c => hl j.val)
          (fun i j h => hn.apart c i.prop j.prop (fun e => h (Subtype.ext e)))
          (fun j => fm_match j.val c) (he c).le hmath.loss_big).2 (fm_match _ c) (hl _)
          (fun j => hn.far c _ j.prop)
      · exact Or.inl le_rfl
  · rw [Stock.toll, mul_assoc]
    exact mul_le_mul_of_nonneg_left hmath.toll (rack k M x).target_pos.le

lemma price {Z : Type} [Fintype Z] {sets : Option Z → Set I}
    (hn : Nets M U (big * m.rowScale true) t d (4 * (b * m.rowScale true))
      y target inside sets)
    (hz : Fintype.card (Option Z) ≤ L)
    (he : loss = Coal.amount S.clock k.val x L * η) :
    Price D k M x t u H y target inside := by
  have hL : 0 < L := lt_of_lt_of_le (by positivity) hz
  let c := crew k M x L hL
  let T := fun _ : Option Z => c.tray S.clock
  have hf : Tray.Fits T := c.fits S.clock hz
  refine fromHire hmath hs hr hweek hd hc hair hI hb hl hcl (g := Tray.groups T)
    (Tray.hire T) hn ⟨hf.hire, ?_, ?_, ?_⟩ (fun i => ?_)
    (fun i => c.blend (Tray.layout T i)) (fun j => ⟨rfl, j.1.2.2.prop⟩)
  · exact le_trans (by exact_mod_cast leaves k M x) hmath.leaves
  · rw [Tray.reel_total]
    unfold T
    rw [c.mass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hz (Coal.amount_pos _ _ _ hL).le).trans ?_
    rw [Coal.amount, mul_div_cancel₀ _ hL.ne']
    exact (mul_le_of_le_one_left x.width_pos.le (min_le_left _ _)).trans hmath.total
  · change (Fintype.card Z : ℝ) ≤ _
    simp only [Fintype.card_option, Nat.cast_add, Nat.cast_one] at hz
    exact ((le_add_of_nonneg_right zero_le_one).trans hz).trans hmath.colors
  · rw [(Tray.layout T i).mass, he]
    rw [← c.mass]

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Ice
