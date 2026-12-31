module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector.Print
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Price
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimePlaces.PlacesValid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimNeutral
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Marker
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Density
import OAI.NumberTheory.Langlands.PMeter.Joint

/-!
# Tape capture through a passage

Capturing scalar slots and all marker cells. By offers in a generating
algebra on rational boxes, everything is tight. Including events
moving with the index, representing arbitrary sets in the limiting
law on the markers.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector

open ArithmeticIntersections

variable {X I : Type} [MeasurableSpace X] [TopologicalSpace X]
    {u : UFrame I} {σ : I → Measure X} {ν : Measure X}
    {L : ℝ} {R : I → Arith} {S : Arith} {U : Set Nat.Primes}
    {P : ∀ i, PrimePlaces (R i)} {Q : PrimePlaces S}
    {t : ∀ i, SlotTape (R i) L X} {t' : SlotTape S L X}
    {a : Chart u σ ν} {w : ℝ} {B C : Box L}

open scoped Ac symmDiff
open Arith
variable {p : Passage u R S}

/-- All scalar slots and all chart events pass correctly. -/
structure Capture (a : Chart u σ ν) (P : ∀ i, PrimePlaces (R i)) (U : Set Nat.Primes)
    (w : ℝ) (t : ∀ i, SlotTape (R i) L X) (t' : SlotTape S L X)
    (b : Bridge p (fun i => (t i).base) t'.base) :
    Prop extends Album a P U w t where
  width' : t'.width = w
  mult' : t'.mult = 1
  slot' {B : Box L} : B.mass ≤ w → b.Cut (fun i => (t i).slot B) (t'.slot B)
  cell' {B : Box L} {s s'} : B.mass < w → a.Rep s s' →
    b.Cut (fun i => ((t i).mark B).cell (s i)) ((t'.mark B).cell s')

namespace Album

variable (h : Album a P U w t)
include h

theorem small (hb : B.mass < w) (i) : B.mass < (t i).width := (h.width i).symm ▸ hb

theorem rank (i) : (t i).base.rank = w := by
  rw [(h.valid i).rank, h.mult, one_mul, h.width]

theorem offer' (hb : B.mass < w) {s} (hs : s ∈ a.sets) {ε : ℝ} (he : 0 < ε) :
    ∃ M, ∀ᶠ i in u.f, (t i).Offer B s ε M := by
  obtain ⟨C,hcb,hr,hc⟩ := exists_ratBox_le B (sub_lt_self _ (half_pos he))
  obtain ⟨M,hM⟩ := h.bound hr ((mass_mono hcb).trans_lt hb) hs _ (half_pos he)
  refine ⟨M,hM.mono fun i hi => ?_⟩
  exact ((h.valid i).offer_enlarge (h.small hb i) hcb (a.meas hs) hi).mono
    (by rw [h.mult]; linarith) le_rfl

theorem tight (hb : B.mass < w) {s s'} (hs : a.Rep s s') :
    Tight u (fun i => (t i).base) (fun i => ((t i).mark B).cell (s i)) := by
  refine (tight_iff _).mpr fun ε he => ?_
  obtain ⟨v,hv,_,ev⟩ := hs.approx _ (div_pos (half_pos he) B.mass_pos)
  obtain ⟨M,hM⟩ := h.offer' hb hv (half_pos he)
  refine ⟨-M,(u.eventually_exists (P := fun i V =>
    ↑(-M) ≤ (t i).base.d V ∧ dist (((t i).mark B).cell (s i)) V < ε)).mp ?_⟩
  filter_upwards [hM,ev] with i fee err
  obtain ⟨V,_,d,f⟩ := (h.valid i).offer_move (h.small hb i) (a.meas hv) (hs.meas i) fee
  refine ⟨V, by rw [EReal.coe_neg]; exact EReal.neg_le.mp f, ?_⟩
  rw [dist_comm]
  refine d.trans_lt ?_
  rw [h.mult, one_mul]
  linarith [(lt_div_iff₀' B.mass_pos).mp err]


theorem tends_cell_rk (hb : B.mass < w) {s s'} (hs : a.Rep s s') :
    Tendsto (fun i => rk (((t i).mark B).cell (s i))) u.f (𝓝 (B.mass * ν.real s')) := by
  refine (hs.converges.const_mul B.mass).congr fun i => ?_
  rw [(h.valid i).rk_cell (h.small hb i) (hs.meas i), h.mult, one_mul]

theorem ui : UI u (fun i => (t i).base) :=
  UI.of_neutral ⟨w,.of_forall fun i => (h.rank i).le⟩ (.of_forall fun i => (h.valid i).neutral)

variable {A : S.Bundle} (b : Bridge p (fun i => (t i).base) A)

theorem exists_cell [u.CI] (hb : B.mass < w) {s'} (hs' : MeasurableSet s') :
    ∃ Y : A.Cut, ∀ s, a.Rep s s' → b.Cut (fun i => ((t i).mark B).cell (s i)) Y := by
  obtain ⟨s,hs⟩ := a.exists_rep hs'
  obtain ⟨Y,hY⟩ := b.exists_Cut_of_tight (h.tight hb hs)
  refine ⟨Y, fun v hv => hY.congr_dist ?_⟩
  have ht := (hs.symm hv).converges.const_mul B.mass
  rw [symmDiff_self] at ht
  simp only [Set.bot_eq_empty, measureReal_empty, mul_zero] at ht
  refine ht.congr fun i => ?_
  change _ = rdist _ _
  simpa only [h.mult, one_mul] using ((h.valid i).dist_cell (h.small hb i) (hs.meas i) (hv.meas i)).symm

theorem exists_mark [u.CI] (hb : B.mass < w) :
    ∃ m : PMeter A.Cut X, ∀ s s', a.Rep s s' →
      b.Cut (fun i => ((t i).mark B).cell (s i)) (m.cell s') := by
  have := a.target
  choose! c hc using fun s hs => h.exists_cell b hb (s' := s) hs
  refine ⟨PMeter.ofCell c (ENNReal.ofReal B.mass • ν) ?_ ?_ ?_ ?_, fun s s' hs => ?_⟩
  · exact (hc ∅ MeasurableSet.empty _ (a.rep a.algebra.empty_mem)).unique
      (b.Cut_bot.congr (.of_forall fun i => Eq.symm (PMeter.cell_empty _)))
  · intro s v hs hv
    obtain ⟨x,hx⟩ := a.exists_rep hs
    obtain ⟨y,hy⟩ := a.exists_rep hv
    exact (hc _ (hs.inter hv) _ (hx.inter hy)).unique
      (((hc s hs _ hx).inf (hc v hv _ hy)).congr
        (.of_forall fun i => (PMeter.cell_inter _ (hx.meas i) (hy.meas i)).symm))
  · intro s v hs hv
    obtain ⟨x,hx⟩ := a.exists_rep hs
    obtain ⟨y,hy⟩ := a.exists_rep hv
    exact (hc _ (hs.union hv) _ (hx.union hy)).unique
      (((hc s hs _ hx).sup (hc v hv _ hy)).congr
        (.of_forall fun i => (PMeter.cell_union _ (hx.meas i) (hy.meas i)).symm))
  · intro s hs
    obtain ⟨x,hx⟩ := a.exists_rep hs
    rw [Measure.smul_apply, smul_eq_mul, Sb.rk_bot, sub_zero,
      tendsto_nhds_unique (hc s hs _ hx).tendsto_rk (h.tends_cell_rk hb hx),
      ENNReal.ofReal_mul B.mass_pos.le, ofReal_measureReal]
  · rw [PMeter.cell_ofCell hs.target]
    exact hc s' hs.target s hs

theorem fits (hb : B.mass ≤ w) (i) : B.mass ≤ (t i).width := (h.width i).symm ▸ hb

theorem exists_slot (hb : B.mass ≤ w) :
    ∃ V, b.Cut (fun i => (t i).slot B) V := by
  rcases hb.eq_or_lt with he|hh
  · exact ⟨_, b.Cut_top.congr (.of_forall fun i =>
      ((h.valid i).slot_full (he.trans (h.width i).symm)).symm)⟩
  obtain ⟨Y,hY⟩ := b.exists_Cut_of_tight (h.tight hh (a.rep a.algebra.univ_mem))
  exact ⟨Y, hY.congr (.of_forall fun i => (h.valid i).carrier (h.small hh i))⟩

theorem capture [u.CI] (p : Passage u R S) :
    ∃ (t' : SlotTape S L X) (b : Bridge p (fun i => (t i).base) t'.base),
      Capture a P U w t t' b := by
  choose! slot hs using fun B => h.exists_slot (p.bridge h.ui) (B := B)
  choose! mark hm using fun B => h.exists_mark (p.bridge h.ui) (B := B)
  exact ⟨⟨⟨p.lim h.ui,w,1,slot⟩,mark⟩, p.bridge h.ui,
    h, rfl, rfl, fun hb => hs _ hb, fun hb => hm _ hb _ _⟩

end Album
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector

/-!
## Validity of captured tapes, using window compatibility
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector

open ArithmeticIntersections

variable {X I : Type} [MeasurableSpace X] [TopologicalSpace X]
    {u : UFrame I} {σ : I → Measure X} {ν : Measure X}
    {L : ℝ} {R : I → Arith} {S : Arith} {U : Set Nat.Primes}
    {P : ∀ i, PrimePlaces (R i)} {Q : PrimePlaces S}
    {t : ∀ i, SlotTape (R i) L X} {t' : SlotTape S L X}
    {a : Chart u σ ν} {w : ℝ} {B C : Box L}

open scoped Ac symmDiff
open Arith
variable {p : Passage u R S}

/-- Compatibility of specialization through passage. -/
structure Portal (p : Passage u R S) (P : ∀ i, PrimePlaces (R i)) (Q : PrimePlaces S)
    (U : Set Nat.Primes) : Prop where
  source (i) : (P i).ValidOn U
  target : Q.ValidOn U
  exists_win {A A'} (b : Bridge p A A') {l} : l ∈ U → ∀ r,
    ∃ f : RankLimit u (fun i => Sb ((P i).reduce l 0 r (A i).obj)) 1
        (Sb (Q.reduce l 0 r A'.obj)),
      ∀ {V V'}, b.Cut V V' →
        f (fun i => (P i).sp l 0 r (A i) (V i)) = Q.sp l 0 r A' V'

namespace Capture

variable {b : Bridge p (fun i => (t i).base) t'.base}
    {l : Nat.Primes} {j : ℤ} {r : ℝ}
    (h : Capture a P U w t t' b)
include h

theorem width_eq (i) : (t i).width = t'.width := (h.width i).trans h.width'.symm

theorem slot (hb : B.mass ≤ t'.width) :
    b.Cut (fun i => (t i).slot B) (t'.slot B) := h.slot' (hb.trans h.width'.le)

theorem cell (hb : B.mass < t'.width) {s s'} (hs : a.Rep s s') :
    b.Cut (fun i => ((t i).mark B).cell (s i)) ((t'.mark B).cell s') :=
  h.cell' (hb.trans_le h.width'.le) hs

theorem lt (hb : B.mass < t'.width) (i) : B.mass < (t i).width :=
  hb.trans_le (h.width_eq i).ge

theorem le (hb : B.mass ≤ t'.width) (i) : B.mass ≤ (t i).width :=
  hb.trans (h.width_eq i).ge

theorem reads (g : t'.Reads U l j B C r) (i) : (t i).Reads U l j B C r :=
  ⟨g.toLens,g.mem,h.lt g.src i,h.lt g.tgt i⟩

theorem indep {s} (g : Family t'.width s) : s.SupIndep t'.slot := by
  have sup (v : Finset (Box L)) (hv : v ⊆ s) :
      b.Cut (fun i => v.sup (t i).slot) (v.sup t'.slot) := by
    classical
    induction v using Finset.induction_on with
    | empty => simpa using b.Cut_bot
    | @insert C v _ ih =>
      simp only [Finset.sup_insert]
      obtain ⟨hc,hv⟩ := Finset.insert_subset_iff.mp hv
      exact (h.slot (g.fit hc)).sup (ih hv)
  intro v hv C hc cv
  rw [disjoint_iff]
  exact ((h.slot (g.fit hc)).inf (sup v hv)).unique
    (b.Cut_bot.congr (.of_forall fun i => ((h.valid i).indep
      (by rwa [h.width_eq i]) hv hc cv).eq_bot.symm))

variable (z : Portal p P Q U)
include z

theorem rich : t'.Rich Q U := by
  obtain ⟨i⟩ := u.f.nonempty_of_neBot
  exact {
    bw := (h.valid i).bw
    neutral := b.neutral (.of_forall fun i => (h.valid i).neutral)
    width_pos := (h.valid i).width_pos.trans_le (h.width_eq i).le
    mult_pos := by rw [h.mult']; exact zero_lt_one
    rank := tendsto_nhds_unique b.tendsto_rank (tendsto_const_nhds.congr fun i => by
      rw [h.rank i,h.width',h.mult',one_mul])
    mono := fun hk hc => (h.slot ((mass_mono hk).trans hc)).mono (h.slot hc)
      (.of_forall fun i => (h.valid i).mono hk (h.le hc i))
    slot_rank := fun hb => tendsto_nhds_unique (h.slot hb).tendsto_rk
      (tendsto_const_nhds.congr fun i => by rw [(h.valid i).rk_slot (h.le hb i),h.mult,h.mult'])
    indep := fun g => h.indep g
    lens := by
      intro l j B C r hl hj hb hc g
      obtain ⟨f,hf⟩ := z.exists_win b hl r
      rw [← hf (h.slot hb), ← hf (h.slot hc)]
      exact OrderHomClass.monotone f fun i => (h.valid i).lens hl hj (h.le hb i) (h.le hc i) g
    short := (h.valid i).short
    local_pair := by
      intro l B C r hl g off hr
      obtain ⟨f,hf⟩ := z.exists_win b hl r
      rw [← hf (h.slot g.left_lt.le), ← hf (h.slot g.right_lt.le)]
      exact Disjoint.map f (Pi.disjoint_iff.mpr fun i =>
        (h.valid i).local_pair hl (by rwa [h.width_eq i]) off hr)
  }

variable [u.CI]

theorem specializes (hl : l ∈ U) (hb : B.mass < t'.width) (hr : 0 < r) :
    (t'.mark B).Image (Q.sp l 0 r t'.base) := by
  have := z.target.spec hl
  obtain ⟨f,hf⟩ := z.exists_win b hl r
  refine PMeter.image_of_disjoint ((Q.spec l).spMono 0 r t'.base) (fun s' hs' => ?_)
  obtain ⟨s,hs⟩ := a.exists_rep hs'
  change Disjoint (Q.sp _ _ _ _ _) (Q.sp _ _ _ _ _)
  rw [← hf (h.cell hb hs), ← hf (h.cell hb hs.compl)]
  exact Disjoint.map f (Pi.disjoint_iff.mpr fun i =>
    ((h.valid i).specializes hl (h.lt hb i) hr).disjoint (hs.meas i))

variable [BorelSpace X] [PolishSpace X] [Complete S]

theorem fits_lens (g : t'.Reads U l j B C r) :
    (t'.markAt Q l r B).Fits (t'.markAt Q l r C) := by
  obtain ⟨f,hf⟩ := z.exists_win b g.mem r
  refine PMeter.fits_iff.mpr fun s' hs' v' hv' => ?_
  obtain ⟨s,hs⟩ := a.exists_rep hs'
  obtain ⟨v,hv⟩ := a.exists_rep hv'
  have e {B : Box L} (hb : B.mass < t'.width) {s s'} (hs : a.Rep s s') :
      (t'.markAt Q l r B).cell s' = f (fun i => ((t i).markAt (P i) l r B).cell (s i)) := by
    rw [SlotTape.markAt, (h.specializes z g.mem hb g.pos).cell, ← hf (h.cell hb hs)]
    exact congrArg f (funext fun i =>
      ((h.valid i).markAt_cell g.mem (h.lt hb i) g.pos (s i)).symm)
  rw [e g.src hs, e g.tgt hv, e g.tgt hv.compl,
    ← InfHomClass.map_inf, ← InfHomClass.map_inf, ← SupHomClass.map_sup]
  exact congrArg f (funext fun i => ((h.valid i).fits (h.reads g i)).splits_cell _ _ (hv.meas i))

theorem valid' : t'.Valid Q U ν := by
  have := a.target
  have carrier {B : Box L} (hb : B.mass < t'.width) :
      (t'.mark B).carrier = t'.slot B :=
    (h.cell hb (a.rep a.algebra.univ_mem)).unique
      ((h.slot hb.le).congr (.of_forall fun i => ((h.valid i).carrier (h.lt hb i)).symm))
  refine {
    toRich := h.rich z
    prob := a.target
    carrier := carrier
    law := fun {B} hb => ?_
    mark_mono := ?_
    specializes := fun hl hb hr => h.specializes z hl hb hr
    fits := fun g => h.fits_lens z g
  }
  · refine Measure.ext fun s' hs' => ?_
    rw [← ofReal_measureReal, ← ofReal_measureReal]
    obtain ⟨s,hs⟩ := a.exists_rep hs'
    have eq := tendsto_nhds_unique (h.cell hb hs).tendsto_rk
      (h.tends_cell_rk (hb.trans_le h.width'.le) hs)
    have eq' := (t'.mark B).rk_cell hs'
    rw [eq, carrier hb, (h.rich z).rk_slot hb.le, h.mult', one_mul, Sb.rk_bot, sub_zero, sub_zero] at eq'
    rw [mul_left_cancel₀ B.mass_pos.ne' eq']
  · intro B C hle hc s'
    by_cases hs' : MeasurableSet s'
    · obtain ⟨s,hs⟩ := a.exists_rep hs'
      exact (h.cell ((mass_mono hle).trans_lt hc) hs).mono (h.cell hc hs)
        (.of_forall fun i => (h.valid i).mark_mono hle (h.lt hc i) _)
    rw [(t'.mark B).cell_not_meas hs']
    exact bot_le

theorem lens_lower (g : t'.Reads U l j B C r) {s ε} (hs : IsOpen s)
    (he : ∀ᶠ i in u.f, ((t i).lensPair (P i) l r B C).law.real s ≤ ε) :
    (t'.lensPair Q l r B C).law.real s ≤ ε := by
  have := z.target.spec g.mem
  have := fun i => (z.source i).spec g.mem
  have := (h.valid' z).lensPair_prob g
  have := fun i => (h.valid i).lensPair_prob (h.reads g i)
  obtain ⟨f,hf⟩ := z.exists_win b g.mem r
  refine a.lower_rect (fun v hv y hy => ?_) hs he
  have pos : 0 < r * B.mass := mul_pos g.pos B.mass_pos
  suffices ht : Tendsto
      (fun i => (r * B.mass) * ((t i).lensPair (P i) l r B C).law.real (v ×ˢ y))
      u.f (𝓝 ((r * B.mass) * (t'.lensPair Q l r B C).law.real (v ×ˢ y))) by
    simpa only [inv_mul_cancel_left₀ pos.ne'] using ht.const_mul (r * B.mass)⁻¹
  have e := (h.valid' z).lensPair_rk_rect g (a.meas hv) (a.meas hy)
  rw [h.mult',z.target.weight g.mem,one_mul,one_mul] at e
  rw [← e, ← hf (h.cell g.src (a.rep hv)), ← hf (h.cell g.tgt (a.rep hy)),
    ← InfHomClass.map_inf]
  refine (f.tendsto_rk _).congr fun i => ?_
  rw [Pi.one_apply,one_mul,Pi.inf_apply,
    (h.valid i).lensPair_rk_rect (h.reads g i) (a.meas hv) (a.meas hy),
    h.mult, (z.source i).weight g.mem, one_mul, one_mul]

end Capture
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector

/-!
## Projections and prices through tape capture
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector

open ArithmeticIntersections

variable {X I : Type} [MeasurableSpace X] [TopologicalSpace X]
    {u : UFrame I} {σ : I → Measure X} {ν : Measure X}
    {L : ℝ} {R : I → Arith} {S : Arith} {U : Set Nat.Primes}
    {P : ∀ i, PrimePlaces (R i)} {Q : PrimePlaces S}
    {t : ∀ i, SlotTape (R i) L X} {t' : SlotTape S L X}
    {a : Chart u σ ν} {w : ℝ} {B C : Box L}

open scoped Ac symmDiff
open Arith
variable {p : Passage u R S}

namespace Capture

variable {b : Bridge p (fun i => (t i).base) t'.base}
    {l : Nat.Primes} {j : ℤ} {r : ℝ}
    (h : Capture a P U w t t' b)
include h

theorem projection [u.CI]
    {k : ∀ i, SlotTape (R i) L X} {k' : SlotTape S L X}
    {d} {c : Bridge p (fun i => (k i).base) k'.base} (g : Capture a P U d k k' c)
    {f : ∀ i, Mor (t i).base.gen (k i).base.gen}
    (hf : ∀ i, (t i).Projects (k i) (f i)) :
    ∃ f', b.GenMor c f f' ∧ t'.Projects k' f' := by
  choose lift hl using fun i => (hf i).integral
  have hz := (b.GenMor_mor c lift).congr (.of_forall hl)
  obtain ⟨i⟩ := u.f.nonempty_of_neBot
  have wle : k'.width ≤ t'.width :=
    (g.width_eq i).ge.trans ((hf i).width_le.trans (h.width_eq i).le)
  refine ⟨_,hz,{
    width_le := wle
    mult_eq := g.mult'.trans h.mult'.symm
    integral := ⟨_,rfl⟩
    push := fun hb =>
      (hz.push (h.slot (hb.trans wle))).unique ((g.slot hb).congr
        (.of_forall fun i => ((hf i).push (g.le hb i)).symm))
    push_cell := fun {B} hb s' => ?_
  }⟩
  by_cases hs' : MeasurableSet s'
  · obtain ⟨s,hs⟩ := a.exists_rep hs'
    exact (hz.push (h.cell (hb.trans_le wle) hs)).unique ((g.cell hb hs).congr
      (.of_forall fun i => ((hf i).push_cell (g.lt hb i) _).symm))
  rw [(t'.mark B).cell_not_meas hs', (k'.mark B).cell_not_meas hs']
  simp

theorem paid {c : ℝ} (hb : B.mass ≤ t'.width)
    (hc : ∀ᶠ i in u.f, Paid (t i).base ((t i).slot B) c) :
    Paid t'.base (t'.slot B) c :=
  EReal.neg_le.mp ((h.slot hb).le_d (hc.mono fun _ g => EReal.neg_le.mp g))

theorem offer {s s' ε c} (hb : B.mass < t'.width) (hs : a.Rep s s')
    (hc : ∀ᶠ i in u.f, (t i).Offer B (s i) ε c) : t'.Offer B s' ε c := by
  obtain ⟨V,hV⟩ := u.eventually_exists.mp hc
  have lo : ∀ᶠ i in u.f, -↑c ≤ (t i).base.d (V i) := hV.mono fun _ g => EReal.neg_le.mp g.2.2
  obtain ⟨W,hW⟩ := b.exists_Cut_of_tight (tight_of_bdd V (-c)
    (lo.mono fun _ g => by rwa [EReal.coe_neg]))
  refine ⟨W, hW.mono (h.slot hb.le) (hV.mono fun _ g => g.1), ?_, EReal.neg_le.mp (hW.le_d lo)⟩
  exact le_of_tendsto (hW.tendsto_dist (h.cell hb hs)) (hV.mono fun _ g => g.2.1)

theorem print' [u.CI] [BorelSpace X] [PolishSpace X] [Complete S] (z : Portal p P Q U) :
    Print a P Q U t t' where
  paid := h.paid
  offer hb hs := h.offer hb (a.rep hs)
  lens g := h.lens_lower z g

end Capture

theorem print_tower [u.CI] [BorelSpace X] [PolishSpace X] [Complete S] (z : Portal p P Q U)
    {T : ∀ i, ℕ → SlotTape (R i) L X} (v : ∀ i, SlotTower (P i) U (T i) (σ i))
    (h : ∀ n : ℕ, Album a P U (n+1) (fun i => T i n)) :
    ∃ T', SlotTower Q U T' ν ∧ ∀ n : ℕ, ∃ b : Bridge p (fun i => (T i n).base) (T' n).base,
      Capture a P U (n+1) (fun i => T i n) (T' n) b := by
  choose T' b hb using fun n => (h n).capture p
  refine ⟨T',{
    valid n := (hb n).valid' z
    width n := (hb n).width'
    mult n := (hb n).mult'
    projects := ?_
  }, fun n => ⟨_,hb n⟩⟩
  intro n m hnm
  choose f hf using fun i => (v i).projects hnm
  obtain ⟨g,_,hg⟩ := (hb m).projection (hb n) hf
  exact ⟨g,hg⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector
