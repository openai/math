module

public import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Flown
public import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Cash

/-!
# Redeeming in one slot with an outside factor

Scanner coupon is on one chip. The inside worker charges too are
on one chip (which need not be that scanner chip!). Other worker
chips are free. Scanner factor uses passive meshes for the remaining
scanner chips.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Seed.Port

open CategoryTheory.Langlands
open Lab Rates
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {shape : ℕ → S.QuakeShape} {ι : Type*}
  {r : Station ι l shape} {A : Badges} (t : Port r A)
  {K : LabelKit} {R : RateAtlas K}

variable (P : Reserve)

abbrev salary (a : Badge) := (P.bits a).wages (t.m a)

abbrev tail (a : Badge) := (t.m a).leafTail (t.score a)

lemma split_lot :
    r.lot P A t.i = (∏ a : A, t.salary P a) *
      ((∏ a : t.Rest, t.tail a.val) * t.tail t.lead) := by
  have e (a : A) :
      (P.bits a).lot (r.micro t.i a) ((r.s t.i).score a) = t.salary P a * t.tail a :=
    TrimBits.lot_split _ _ rfl _
  simp only [Station.lot, e, Finset.prod_mul_distrib]
  exact congrArg _ ((Fintype.prod_eq_mul_prod_subtype_ne
    (fun a : A => t.tail a) t.lead).trans (mul_comm ..))

abbrev handsLab (t : Port r A) (R : RateAtlas K) (P : Reserve) (a : A) :=
  S.chassis.handsLab R (r.x a) (t.m a) (P.bits a)

abbrev scannerLab (t : Port r A) (R : RateAtlas K) (a : A) :=
  S.chassis.leafLab R (r.x a) (t.m a) none

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
  [LengthComplete C]

abbrev cashHands (t : Port r A) (D : Vox R p C) (P : Reserve) (a : A) (y : r.poses A t.i) :
    D.cuts (t.handsLab R P a) :=
  D.hands (r.x a) (P.bits a) (r.joints A t.i y a)

abbrev cashScanner (t : Port r A) (D : Vox R p C) (y : r.poses A t.i) (a : A) :
    D.cuts (t.scannerLab R a) :=
  D.leaf (r.x a) (r.joints A t.i y a none) (t.score a)

abbrev solo (D : Vox R p C) (x : t.q.Pair) : D.cuts (t.scannerLab R t.lead) :=
  D.leaf (r.x t.lead)
    ((x.site (t.side t.lead)).songs (t.color t.lead) (t.m t.lead) none)
    (t.score t.lead)

variable {t} {P} {Q : Gears}
  {G I : Type*} {n : ℕ} {ε cost : ℝ}

abbrev Table.send {D : Vox R p C} (T : t.Table D Q n ε cost)
    (x : G × I → t.q.Pair) (w : G × I × T.Entries) : r.poses A t.i :=
  t.land (x (w.1,w.2.1)) (T.route w.2.2)


variable [Fintype G] [Fintype I] {q : Coupon G}
  [LocalCore C] [SemTensor C] [TailTensor C]
  [VelocityKit.{0}] {v : Vocalist R p C}
  {H earned k err slip toll δ : ℝ}

namespace Table

omit [Fintype G] in
lemma trial (T : t.Table v.vox Q n ε cost)
    (hv : v.Valid) (hlaw : v.vox.RankLaw)
    {B} (scan : Parts B (t.scannerLab R))
    (hε : ε ≤ 1) (hH : 0 < H)
    (x : G × I → t.q.Pair) (hx : ∀ i, (x i).Tier n)
    (tr : q.Trial (fun i => genRed H (t.solo v.vox (x i))) (t.tail t.lead) k err) :
    q.Trial (fun w => genRed H
      (v.vox.weave.weave scan (t.cashScanner v.vox (T.send x w))))
      ((∏ a : t.Rest, t.tail a.val) * t.tail t.lead)
      ((1-ε) * t.wind Q * k) err := by
  have := hv.scalar
  obtain ⟨L, ⟨rest⟩⟩ := Parts.exists_parts (fun a : t.Rest => t.scannerLab R a.val)
  let item (i : G × I) (a : t.Rest) (g : Offset S.n F) :
      v.vox.cuts (t.scannerLab R a.val) :=
    v.vox.leaf (r.x a.val) ((((x i).site (t.side a.val)).offset g).songs
      (t.color a.val) (t.m a.val) none) (t.score a.val)
  let y (i : G × I) (j : T.Entries) : v.vox.cuts L :=
    v.vox.weave.weave rest (fun a => item i a (j a).val)
  let rate (a : t.Rest) := (1-T.δ) * t.fac Q a.val * t.tail a.val
  let p' := ∏ a : t.Rest, t.tail a.val
  have hp : 0 ≤ p' := Finset.prod_nonneg fun _ _ => (Micro.leafTail_pos ..).le
  have fill (i : G × I) : Fills (y i) (p' * ((1-ε) * t.wind Q)) := by
    have full : Fills (y i) (∏ a, rate a) := by
      refine weave_fills v.rep (hv.vocal.length _) rest (fun a (g : T.tray a) => item i a g.val)
        rate ?_ ?_
      · intro a d hd
        rw [sup_attach _ (fun g => genRed d (item i a g))]
        exact (T.flap _ (hx i) a).scanner hd
      · exact fun a => mul_pos (mul_pos (sub_pos.mpr T.lt) (t.fac_pos ..)) (Micro.leafTail_pos ..)
    intro d hd
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hd.le) (full _ hd)
    rw [mul_comm p']
    simp only [rate, Finset.prod_mul_distrib]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right T.trim (t.wind_pos _).le) hp
  have cap i j : rk (y i j) ≤ p' :=
    (hlaw.weave.weave rest _).le.trans
      (Finset.prod_le_prod₀ (fun _ _ => rk_nonneg _) (fun _ _ => hlaw.leaf_le ..))
  let f := clipIso scan t.lead rest v.rep
  have eq w : genRed H (v.vox.weave.weave scan (t.cashScanner v.vox (T.send x w))) =
      ((win H).map f.hom).push
        ((genRed H (y (w.1,w.2.1) w.2.2)).tensor
          (genRed H (t.solo v.vox (x (w.1,w.2.1))))) := by
    let z := t.cashScanner v.vox (T.send x w)
    have e : v.rep.fiber.sub.weave rest (fun a => z a.val) = y (w.1,w.2.1) w.2.2 := by
      refine congrArg (v.vox.weave.weave rest) (funext fun a => ?_)
      unfold z cashScanner send
      rw [joints, offset]
    have e' : z t.lead = t.solo v.vox (x (w.1,w.2.1)) := by
      unfold z cashScanner send
      rw [active]
    have hh := fiber_unclip scan t.lead rest v.rep z
    rw [e,e'] at hh
    have ww : v.vox.weave.weave scan z =
        ((gen C).map f.hom).push
          ((y (w.1,w.2.1) w.2.2).tensor (t.solo v.vox (x (w.1,w.2.1)))) := hh
    rw [ww, genRed_push f.hom_isIso.strictMono, genRed_tensor]
  simp only [eq]
  exact (tr.veil hH y hp (mul_nonneg (sub_nonneg.mpr hε) (t.wind_pos _).le)
    cap fill).map ((win H).iso f).hom_monic


/-- Cash at the port.

* Scanner trial on **lead** badge.
* Worker pricing on **wide** badge (may equal the lead).
* Per-entry worker charges can be split arbitrarily with an outside factor.
* Other workers simply have to be at full rank.
-/
lemma cash_port (T : t.Table v.vox Q n ε cost)
    (hv : v.Valid) (hlaw : v.vox.RankLaw)
    (hε : ε ≤ 1) (hH : 0 < H) (P : Reserve) (wide : A)
    (x : G × I → t.q.Pair) (hx : ∀ i, (x i).Tier n)
    (tr : q.Trial (fun i => genRed H (t.solo v.vox (x i))) (t.tail t.lead) k err)
    {X : C} (extra : G × I × T.Entries → Sb X) (he : 0 ≤ earned)
    (hs : 0 ≤ slip) (ht : 0 ≤ toll)
    (rank : ∀ a, a ≠ wide → ∀ w, rk (t.cashHands v.vox P a (T.send x w)) = t.salary P a.val)
    (pay : ∀ i, ∃ ℓ u e ℓ' u' e',
      Charge H extra earned i ℓ u e ∧
      Billed H (fun w => t.cashHands v.vox P wide (T.send x w)) (t.salary P wide.val)
        i ℓ' u' e' ∧
      (∀ w, q.fee i.1 w.1 ≤ max (ℓ w + ℓ' w) 0) ∧
      u+u' ≤ q.fee i.1 i.1 + slip ∧ e+e' ≤ toll)
    (bal : q.Balanced (I × T.Entries) ((1-ε) * t.wind Q * k) err slip toll δ)
    {h : ℝ} (hd : h ≤ H) (reach : ∀ g, H - h ≤ q.down g) :
    let pack (c : ℝ) := Finset.univ.sup fun w =>
      (extra w).tensor (genTail H c (r.cut v.vox P A t.i (T.send x w)))
    (1-δ) * (1-ε) * (H-h) * (Fintype.card G * k * t.wind Q)
        * (r.lot P A t.i * earned) ≤
      gap (pack H) (pack h) := by
  have := hv.scalar
  obtain ⟨S', ⟨scan⟩⟩ := Parts.exists_parts (t.scannerLab R)
  obtain ⟨W, ⟨work⟩⟩ := Parts.exists_parts (t.handsLab R P)
  let workers (a : A) (w : G × I × T.Entries) := t.cashHands v.vox P a (T.send x w)
  let jobs w := v.vox.weave.weave work (fun a => workers a w)
  let look w := v.vox.weave.weave scan (t.cashScanner v.vox (T.send x w))
  let salary (a : A) := t.salary P a.val
  have wage : q.Stakes H (fun w => (extra w).tensor (genRed H (jobs w)))
      (earned * ∏ a, salary a) slip toll := by
    refine Coupon.stakes (mul_nonneg he (Finset.prod_nonneg fun _ _ =>
      (TrimBits.wages_pos ..).le)) hs ht (fun i => ?_)
    obtain ⟨_,_,_,_,_,_,ch,widePay,lo,hi,e⟩ := pay i
    have b := billed_one v.rep (hv.vocal.length _) work workers salary wide hH widePay rank
    exact (ch.tensor b).mono lo hi e
  let cut w := r.cut v.vox P A t.i (T.send x w)
  let clasp (a : A) := S.chassis.fasten R (r.x a) (t.m a) (P.bits a) rfl
  let g := (work.prod scan).congrGate (r.hooks R P A t.i) clasp
  have eq w : cut w = v.vox.weave.act g (v.vox.weave.mul (jobs w) (look w)) := by
    unfold cut
    rw [Station.cut_chip]
    exact Weaver.weave_halves work scan (r.hooks R P A t.i) clasp v.vox.weave
      (fun a => workers a w) (t.cashScanner v.vox (T.send x w)) _
      (fun _ => v.vox.fasten _ _ _ rfl _)
  refine le_trans ?_ (cash_extra v.rep jobs look cut g eq
    (T.trial hv hlaw scan hε hH x hx tr) bal hd reach extra wage)
  rw [t.split_lot]
  unfold salary
  exact le_of_eq (by ring)

end Table
end OAI.NumberTheory.Langlands.LatticeModifications.Seed.Port
