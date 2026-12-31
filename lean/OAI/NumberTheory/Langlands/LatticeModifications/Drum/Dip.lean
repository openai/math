module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Clarity.Lucid
public import OAI.NumberTheory.Langlands.LatticeModifications.Drum.Swatch
public import OAI.NumberTheory.Langlands.LatticeModifications.Examiner.ScaleScore

/-!
# Shifting one score
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Drum

open CategoryTheory.Langlands
open Real Filter

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type u} {U : UFrame I} [GenericKit.{0}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
variable {K : LabelKit} {R : RateAtlas K}
  {f : Fleet R p} (d : Drum S I) (r : Station I l y) (D : ∀ i, Vox R p (C i))
  (P : Reserve) (A : Badges) (t : d.Tape A)
variable (n : ℕ)

/-- A weighted card array. -/
structure Spray (r : Station I l y) (A : Badges) (n : ℕ) (i : I)
    (ι : Type) where
  W : ℝ
  H : ℝ
  x : ι → r.poses A i
  h : ι → ℝ
  court j : r.Court A n i (x j)
  nonneg : 0 ≤ H
  le j : h j ≤ H

namespace Spray
variable {r A n} {i : I} {ι : Type} [Fintype ι] (z : Spray r A n i ι)

def sale (z : Spray r A n i ι) (s : ι → Badge → ℝ) : ℝ :=
  rk (Finset.univ.sup fun j => genTail z.W (z.h j)
    (d.swatch r (D i) P A t i (z.x j) (s j)))

def pot (z : Spray r A n i ι) : ℝ :=
  z.H * Fintype.card ι * d.quota r P A t i

end Spray

omit [GenericKit] in
lemma quota_good (i : I) : 0 ≤ d.quota r P A t i := by
  rw [quota, stretch_eq, r.quota_eq]
  positivity

omit [GenericKit] in
lemma Spray.pot_good {n A} {r : Station I l y} {i : I} {ι : Type} [Fintype ι] {t : d.Tape A}
    (z : Spray r A n i ι) : 0 ≤ z.pot d P t :=
  mul_nonneg (mul_nonneg z.nonneg (by positivity)) (quota_good ..)

omit [GenericKit] in
lemma quota_tip (i : I) (s) :
    d.quota (r.tip s) P A t i = exp (∑ b ∈ A, s b) * d.quota r P A t i := by
  simp only [quota, stretch_eq, Station.quota_eq, Station.tip, Schedule.tip_weight]
  ring

structure Dip (i : I) (b : Badge) (B ε : ℝ) : Prop where
  shift {ι : Type} [Fintype ι] (z : Spray r A n i ι)
      (s : ι → Badge → ℝ) (hs : ∀ j, ∀ k ∈ A, |s j k| ≤ B)
      (g : ℝ) (hg : |g| ≤ B) :
    |z.sale d D P t (fun j => Function.update (s j) b (s j b + g))
      - exp (-g) * z.sale d D P t s| ≤ ε * z.pot d P t

variable   [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
structure ColorFast [VelocityKit.{0}] (U : UFrame I) (f : Fleet R p) : Prop where
  rig : f.Rigorous
  mem : ∀ i, f.has (D i)
  clarity : f.Clarity l
  fb : f.Feedback
  year : r.Valid U A

variable {r A D} [VelocityKit.{0}] [BT.AptAPI.{0}] [MixAPI.{0}] [ScaleScoreAPI]

theorem ColorFast.dip (hf : ColorFast r D A U f)
    {b : Badge} (hb : b ∈ A) {B : ℝ} (hB : 0 ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in U.f, d.Dip r D P A t n i b B ε := by
  obtain ⟨L,hL⟩ := (hf.year.s.score b hb).abs.isBoundedUnder_le
  have hb' := hf.year.flight.big _ hb
  have hm : Tendsto (fun i => r.micro i b) U.f (comap Micro.M atTop) :=
    tendsto_comap_iff.mpr hb'
  let c := B + |L|
  let K' := exp (A.card * c)
  have hK : 0 < K' := exp_pos _
  filter_upwards [hL,
    hm.eventually (hf.fb S.chassis (r.x b)),
    hb'.lg.eventually (eventually_ge_atTop 2),
    hm.eventually (ScaleScoreAPI.eventual c (div_pos hε hK)),
    hf.clarity.joint hf.mem hf.year n ⟨b,hb⟩] with i hi air lg good clr
  constructor
  intro ι _ z s hs g hg
  rcases isEmpty_or_nonempty ι with e | ⟨⟨j₀⟩⟩
  · simp [Spray.sale,Spray.pot]
  let x := (r.s i).score b
  have hc : B ≤ c := le_add_of_nonneg_right (abs_nonneg _)
  have hx : |x| ≤ |L| := le_trans hi (le_abs_self _)
  obtain ⟨v,hv,eq⟩ := hf.rig.member (hf.mem i)
  let := hv.scalar
  have hrk : v.vox.RankLaw := hv.vocal.rankLaw _ _
  obtain ⟨ex,he⟩ := d.state_examiner r P A t i hv.toValid hb
    (air hv.has) lg (clr _ (z.court j₀) none).2
  let row j u := Function.update (s j) b (u-x)
  let cut j u := d.swatch r v.vox P A t i (z.x j) (row j u)
  have main := ex.aggregate good z.W z.nonneg Finset.univ cut
    (fun j _ => he _ (clr _ (z.court j) none).2 _) (fun j => s j b + x) z.h
    (fun j _ => (abs_le.mp ((abs_add_le ..).trans (add_le_add (hs j b hb) hx))).1)
    (fun j _ => z.le j) (hg.trans hc)
  simp only [cut,row,add_sub_cancel_right, Function.update_eq_self,
    add_right_comm _ x g] at main
  unfold Spray.sale
  rw [← eq]
  refine main.trans ?_
  have hcost j : rk (cut j 0) ≤ K' * d.quota r P A t i := by
    refine (d.cut_le _ _ _ _ _ hrk _).trans ((d.lot_le ..).trans ?_)
    rw [quota_tip]
    refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (quota_good ..)
    refine Finset.sum_le_card_nsmul _ _ _ ?_ |>.trans (nsmul_eq_mul _ _).le
    intro k hk
    change -(Function.update (s j) _ _ k) ≤ _
    by_cases h : k = b
    · rw [h, Function.update_self, zero_sub, neg_neg]
      exact (abs_le.mp hx).2.trans (le_add_of_nonneg_left hB)
    · rw [Function.update_of_ne h]
      exact (neg_le_abs _).trans ((hs j k hk).trans hc)
  change ε / K' * z.H * (∑ j, rk (cut j 0)) ≤ _
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hcost j))
    (mul_nonneg (by positivity) z.nonneg)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Spray.pot]
  apply le_of_eq
  field_simp

end OAI.NumberTheory.Langlands.LatticeModifications.Drum
