module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse.Wizard
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Printing
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Generic
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Coronation
import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Deep
import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Aura.Fare
import OAI.NumberTheory.Langlands.LatticeModifications.SpeedRoom
import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Dial.Complete

/-!
# Coupon interpolation and depth-to-entry comparisons

Deep: at a recipient of a rationals-based ticket we may want the
entry inequality against a link at a *different* speed.
The primitive `Bank.deep_entry_of_le` lets us do this when
the changed fee is dominated by the original one.

Coupon: for the part requiring exact speed interpolation use
`halo`. From a single sample of nearby tickets we get a live
chest, top, the needed completeness and a dilation inequality
on the speed-dependent L. For all nearby rational samples the
view moreover reads the rate throughout; `halo` does the transfer.

Note on normalization: for across-speed comparisons of the
ticket data we use `photo` and `driveShot`; defeq can be very slow
at the level of the dependent chest.

-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest

set_option autoImplicit false

open PIT Supply LongBridge Mandate Filter
open scoped _root_.Topology

variable [Serre.Available.{0}]

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type} {M : Machine I} {P : Site l y}
    {r : Cab M P} {c : CurtainFor r}
    {Ω : Worth.Mask S} {j : ℚ} {x : Qty} {a : Batch M.N} {k : ℝ}

omit [Serre.Available] in
private lemma d_link (P : Site l y)
    {w w' : S.clock.Panel → ℝ} {f : ℝ} (hf : 1 ≤ f) (le : w ≤ f • w')
    {i t : ℝ} (hi : 0 ≤ i) (ht : 0 ≤ t) (m : Worth.Mask S) :
    Worth.link (P.drive w').s m (i/f) (f*t) ≤ Worth.link (P.drive w).s m i t := by
  intro x
  unfold Worth.link
  split
  · rename_i h
    obtain ⟨g,hg,xg⟩ := h
    have ti : t ≤ f * t := le_mul_of_one_le_left ht hf
    have wi (b) : w b * t ≤ w' b * (f * t) := by
      rw [← mul_assoc, mul_comm _ f]
      exact mul_le_mul_of_nonneg_right (le b) ht
    rw [ite_eq_left ⟨g,hg,xg.dilate ti wi⟩]
    have fp : 0 < f := zero_lt_one.trans_le hf
    exact le_of_eq (by field_simp)
  split
  · exact mul_nonneg hi ht
  · exact le_rfl

open Custodian Lighthouse

variable [PrintingKit]

/-- A speed/depth/aperture comparison. Uses wealth only at **one**
anchor velocity (not necessarily w or w'), and inequalities of fees. -/
private lemma d_chest (h : Rich r c) (pos : 0 < Worth.mass Ω Ω)
    (ok : Admitted r j x a k)
    (w w' : S.clock.Panel → ℝ) (f : ℝ) (hf : 1 ≤ f) (le : w ≤ f • w')
    (m : Worth.Mask S) (i t : ℝ) (hi : 0 ≤ i) (ht : 0 ≤ t) :
    driveShot r Ω x a w m i t ≤
      driveShot r Ω x a w' m (i/f) (f*t) := by
  obtain ⟨e,v⟩ := h.all Ω pos
  obtain ⟨_, _, z⟩ := ok.2
  obtain ⟨⟨_, _, sp⟩, _, _⟩ := v.bank.wind.swap.picked (audience z)
  have fp : 0 ≤ f := zero_le_one.trans hf
  exact (v.bank.fly sp).famous.anti
    (SmallFee.zero.add (Clerk.link_small (div_nonneg hi fp) (mul_nonneg fp ht)))
    (SmallFee.zero.add (Clerk.link_small hi ht))
    (add_le_add le_rfl (d_link P hf le hi ht (Ω ⊓ m)))

private lemma mono_aux :
    Rich r c → 0 < Worth.mass Ω Ω → Admitted r j x a k →
      ∀ {w₁ w₂}, w₁ ≤ w₂ → ∀ m t, 0 ≤ t →
      driveShot r Ω x a w₁ m j t ≤ driveShot r Ω x a w₂ m j t := by
  intro h pos ok w w' le m t ht
  have hj : 0 ≤ (j : ℝ) := (Rat.cast_pos.mpr ok.1.pos).le
  simpa only [one_mul, div_one] using
    d_chest h pos ok w w' 1 le_rfl (by rwa [one_smul]) m j t hj ht

private lemma deep_aux [OpenWater] :
    Rich r c → 0 < Worth.mass Ω Ω → Admitted r j x a k →
      ∀ {w}, P.s.w ≤ w → ∀ {m}, m ≤ Ω → ∀ {t}, 0 ≤ t →
      ∀ R : Receipts M a, Receipts.Valid r.U R →
      ∃ T ≥ 0, let z := chest r Ω x a
               z.cabin.icon.push ((dial r).get (z.prism.L m j T)) ≤
               (wheel r.U r.lamp).fuse.cut ((r.screen (Worth.link (P.drive w).s m j t)).claim R) := by
  intro h pos ok w le m lm t ht R hR
  have hj : 0 < (j : ℝ) := Rat.cast_pos.mpr ok.1.pos
  have low : Worth.link (P.drive w).s m j t ≤ Worth.link P.s (Ω ⊓ m) j t := by
    rw [inf_eq_right.mpr lm]
    have le' : P.s.w ≤ (1 : ℝ) • w := by rwa [one_smul]
    simpa only [one_mul, div_one] using d_link P le_rfl le' hj.le ht m
  obtain ⟨e,v⟩ := h.all Ω pos
  obtain ⟨_, _, z⟩ := ok.2
  obtain ⟨T,tT,g⟩ := v.bank.deep_entry_of_le h.aboard v.stable (audience z) hR m hj ht
    (Clerk.link_small (s := (P.drive w).s) (K := m) hj.le ht) low
  exact ⟨T,ht.trans tT,g⟩

private abbrev photo (r : Cab M P) (x : Qty) (a : Batch M.N) :=
  Clerk.filmCut (s := P.s) r.wheel (dial r) r.screen (Clerk.pick r.wheel r.lamp x a).a 0

omit [PrintingKit] in
private lemma view_aux (h : Rich r c) (pos : 0 < Worth.mass Ω Ω)
    (ok : Admitted r j x a k) :
    ∃ b : Pane.Law, b.ok j ∧ Pane.View (photo r x a) (driveShot r Ω x a P.s.w) (Worth.mass Ω) b ∧
      ∀ i, b.ok i → b.B i = k / r.W * flake P x i := by
  obtain ⟨e,v⟩ := h.all Ω pos
  obtain ⟨ys,mark,z⟩ := ok.2
  have sw : Swell M r.wheel x a ys mark k := swell_restyle z _ _ _
  obtain ⟨b,bok,V,B⟩ := v.aura.fare v.bank (audience z) sw.marked.badge sw.mass
    (v.fund ok.1 false)
  refine ⟨b,bok,V, fun i oi => ?_⟩
  have E : flake P x i =
      ClockData.PeakWidth.raw P.s.w (P.feather.paint (fun d => (x d : ℝ), i)) := by
    rw [ClockData.PeakWidth.raw, Feather.paint_total, Feather.paint_ap]
    rfl
  rw [E, ← v.valid.usable.gross]
  exact B i oi

omit [PrintingKit] in
private lemma liveReplace {L : Lamps M} {U : UFrame I} {d : WheelDial U L}
    {A : Type} (v : Vault L) (X : (wheel U L).world)
    (icon : Mor X (wire U L a))
    (m : BL (d.roll X)) (f g : A → ℝ → ℝ → BL (d.roll X)) :
    Chest.Live (d := d) (a := a) ⟨v,⟨⟨X,⟨m,f⟩⟩,icon⟩⟩ →
      Chest.Live (d := d) (a := a) ⟨v,⟨⟨X,⟨m,g⟩⟩,icon⟩⟩ := by
  rintro ⟨⟨fl,le⟩,i,hi,lo⟩
  exact ⟨⟨fl,le⟩,i,hi,lo⟩

omit [PrintingKit] in
private lemma live_base (w)
    (h : (chest (r.drive w) Ω x a).Live) :
    (chest r Ω x a).Live := by
  have go := liveReplace (U := r.U) (d := dial r) (a := a)
    (vault r) _ (Clerk.pick r.wheel r.lamp x a).icon (photo r x a)
    (driveShot r Ω x a w) (driveShot r Ω x a P.s.w)
  exact go h

variable [OpenWater] [Wizard]

private lemma coupon_aux :
    P.Good → (∀ᶠ w in 𝓝 P.s.w, (P.drive w).s.Rational → Rich (r.drive w) c) →
      0 < Worth.mass Ω Ω → Admitted r j x a k → Coupon r Ω j x a k := by
  intro g paid pos ok
  have near : ∀ᶠ w in 𝓝 P.s.w, (P.drive w).s.Rational →
      Rich (r.drive w) c ∧ Admitted (r.drive w) j x a k := by
    filter_upwards [paid, ok.1.nearby g] with w h hw using
      fun hr => ⟨h hr, hw, ok.2⟩
  obtain ⟨seq,limit,_,rat⟩ := rat_descenders P.s.w
  obtain ⟨n,sample⟩ := (limit.eventually near).exists
  obtain ⟨h₀,ok₀⟩ := sample (rat _)
  have ci : r.U.CI := h₀.ci

  -- Structural data insensitive to speed can be read off at the sample.
  have tk := ((h₀.league j).charter pos).ticket ok₀
  refine ⟨live_base _ tk.live,?_,tk.top⟩

  -- Speed-dependent L; transfer exact views using squeeze in both directions.
  refine halo P g x j ok.1.pos (k/r.W) (photo r x a)
    (fun w => driveShot r Ω x a w) (Worth.mass Ω) ?_ ?_
  · filter_upwards [near] with w hw hr
    have hh := view_aux (hw hr).1 pos (hw hr).2
    exact hh
  · have compare := d_chest h₀ pos ok₀
    exact compare

public theorem receiptAPI_of : ReceiptAPI where
  coupon := coupon_aux
  mono := mono_aux
  deep := deep_aux
  league := Rich.league

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest
