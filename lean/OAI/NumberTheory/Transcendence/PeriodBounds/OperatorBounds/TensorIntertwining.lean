module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.LatticeEquivalence
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.DefectBounds
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.TensorProduct
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Interchange

/-!
# Tensor intertwining on scrolls

Adapted from Schanuel.Presentation (particularly Accurate,
TensorArrows, Sandwich, UniformMatrixPatching).
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice

attribute [local instance] ValuedInterchange.solve
open Filter Matrix
open scoped Kronecker Topology

variable {ι : Type} {m : ValuedScale ι} {d e : Bulk ι} {X Y Z T : Frame ι}

lemma Scroll.fitting (p : Scroll m d X) :
    ∃ x, Tendsto (fun i => X.dim i / d i) m.U (𝓝 x) := by
  obtain ⟨K,h⟩ := p.dim
  refine ⟨_, OAI.Analysis.tendsto_trim_bounded (a := 0) (b := K) ?_ ?_⟩
  · rw [map_zero]; exact OAI.Analysis.trim_nonneg (.of_forall fun i =>
      div_nonneg (Nat.cast_nonneg _) (d.pos i).le)
  · rw [← OAI.Analysis.trim_const]; exact OAI.Analysis.trim_mono h

namespace Scroll

/-- Good pair, or a generator on the right. -/
def CompatibleFactors (p : Scroll m d X) (q : Scroll m e Y) : Prop :=
  (p.Good ∧ q.Good) ∨ ∃ g : BoundedGenerator m e Y, q = g.scroll

namespace CompatibleFactors
variable {p : Scroll m d X} {q : Scroll m e Y} {r : Scroll m d Z}

lemma briq (p : Scroll m d X) (g : BoundedGenerator m e Y) : p.CompatibleFactors g.scroll := .inr ⟨_,rfl⟩

lemma good (hp : p.Good) (hq : q.Good) : p.CompatibleFactors q := .inl ⟨hp,hq⟩

lemma map_left (h : p.CompatibleFactors q) (f : p.Good → r.Good) : r.CompatibleFactors q :=
  h.imp_left (And.imp_left f)

lemma pair (h : p.CompatibleFactors q) (k : r.CompatibleFactors q) :
    (p.Good ∧ r.Good ∧ q.Good) ∨ ∃ g : BoundedGenerator m e Y, q = g.scroll :=
  h.elim (fun hp => k.imp_left (fun hr => ⟨hp.1,hr⟩)) Or.inr

lemma pull (h : p.CompatibleFactors q) (X' M k l) : (p.pull X' M k l).CompatibleFactors q :=
  h.map_left fun hp => hp.pull ..

lemma push (h : p.CompatibleFactors q) (X' M k l) : (p.push X' M k l).CompatibleFactors q :=
  h.map_left fun hp => hp.push ..

lemma shift (h : p.CompatibleFactors q) (s : ℝ) : (p.shift s).CompatibleFactors q := h.map_left fun hp => hp.shift _

lemma sum (h : p.CompatibleFactors q) (k : r.CompatibleFactors q) : (p.sum r).CompatibleFactors q :=
  (h.pair k).imp_left fun ⟨hp,hr,hq⟩ => ⟨hp.sum hr,hq⟩

lemma merge (h : p.CompatibleFactors q) (k : r.CompatibleFactors q) (M l) : (p.merge r M l).CompatibleFactors q :=
  (h.sum k).push ..

lemma guardAlong (h : p.CompatibleFactors q) (k : r.CompatibleFactors q) (M l) : (p.guardAlong r M l).CompatibleFactors q :=
  (h.sum k).pull ..

end CompatibleFactors

lemma Good.smallArch {b : ChargeScale ι} {p : Scroll b.arch d X}
    (h : p.Good) (s c) : (p.arch s c).Small := h.mild

lemma Good.smallFrost {b : ChargeScale ι} [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.HasFullValueGroup] {k : DenseValueField} {p : Scroll (b.frost k) d X}
    (h : p.Good) (s c) : (p.frost s c).Small := h.mild

@[implicit_reducible]
def Accurate (C : PriceSystem ι) : Scroll C.mood d X → Scroll C.mood e Y → Prop :=
  PriceSystem.split C
    (fun _ s c p q => (p.arch s c).Accurate (q.arch s c))
    (fun _ _ s c p q => (p.frost s c).Accurate (q.frost s c))

section
variable [Hot] (C : PriceSystem ι) {p : Scroll C.mood d X} {q : Scroll C.mood e Y}

lemma accurate_gen_left (g : BoundedGenerator C.mood d X) (q : Scroll C.mood e Y) :
    g.scroll.Accurate C q := by
  cases C using PriceSystem.split
  · exact Rep.accurate_gen_left g.gen _ (hs := g.dim.mild)
  · exact ValuedPresentation.accurate_gen_left g.gen _ (hs := g.dim.mild)

lemma accurate_gen_right (p : Scroll C.mood d X) (g : BoundedGenerator C.mood e Y) :
    p.Accurate C g.scroll := by
  cases C using PriceSystem.split
  · exact Rep.accurate_gen_right _ g.gen (hs := g.dim.mild)
  · exact ValuedPresentation.accurate_gen_right _ g.gen (hs := g.dim.mild)

lemma Good.accurate (h : p.Good) (k : q.Good) : p.Accurate C q := by
  cases C using PriceSystem.split
  · exact (h.smallArch ..).accurate (k.smallArch ..)
  · exact (h.smallFrost ..).accurate (k.smallFrost ..)

lemma CompatibleFactors.accurate (h : p.CompatibleFactors q) : p.Accurate C q := by
  rcases h with ⟨h,k⟩ | ⟨g,rfl⟩
  · exact h.accurate C k
  · exact accurate_gen_right ..

variable {C}

lemma Accurate.arrow {r : Scroll C.mood d Z} {s : Scroll C.mood e T}
    {M : Mats Z X} {N : Mats T Y} (h : p.Accurate C q)
    (hp : (p.lat C).Arrow (r.lat C) M) (hq : (q.lat C).Arrow (s.lat C) N) :
    ((p.prod q).lat C).Arrow ((r.prod s).lat C) (fun i => M i ⊗ₖ N i) := by
  cases C using PriceSystem.split with
  | arch b u c =>
    exact Rep.prod_lat_arrow
      (p := p.arch u c) (q := q.arch u c) (r := r.arch u c) (s := s.arch u c)
      h p.fitting q.fitting hp hq
  | frost b k u c =>
    exact ValuedPresentation.prod_lat_arrow
      (p := p.frost u c) (q := q.frost u c) (r := r.frost u c) (s := s.frost u c)
      h p.fitting q.fitting hp hq

lemma Accurate.mono {r : Scroll C.mood d X} {s : Scroll C.mood e Y}
    (h : p.Accurate C q) (hp : p.lat C ≤ r.lat C) (hq : q.lat C ≤ s.lat C) :
    (p.prod q).lat C ≤ (r.prod s).lat C := by
  rw [← AmbientLattice.arrow_one_iff] at hp hq ⊢
  simpa only [Pi.one_apply, one_kronecker_one] using! h.arrow hp hq

lemma Accurate.congr {r : Scroll C.mood d X} {s : Scroll C.mood e Y}
    (h : p.Accurate C q) (k : r.Accurate C s) (hp : p.lat C = r.lat C) (hq : q.lat C = s.lat C) :
    (p.prod q).lat C = (r.prod s).lat C :=
  le_antisymm (h.mono hp.le hq.le) (k.mono hp.ge hq.ge)

lemma CompatibleFactors.push_prod (h : p.CompatibleFactors q) (Z : Frame ι) (M : Mats Z X) (hm k) :
    ((p.push Z M hm k).prod q).lat C =
      ((p.prod q).lat C).push (Z.prod Y) _ (fun i => (hm i).kron Surj.one) := by
  rcases h with ⟨hp,hq⟩ | ⟨g,rfl⟩
  · cases C using PriceSystem.split with
    | arch b u c =>
      exact (hp.smallArch u c).prod_push (hq.smallArch u c) q.fitting Z M hm
    | frost b _ u c =>
      exact (hp.smallFrost u c).prod_push (hq.smallFrost u c) q.fitting Z M hm
  · obtain ⟨N,hn,r⟩ := split_surj M hm
    cases C using PriceSystem.split with
    | arch b u c =>
      apply Rep.prod_push_aux (p.arch u c) (g.scroll.arch u c)
        g.scroll.fitting Z M hm N hn r
      all_goals exact Rep.accurate_gen_right _ g.gen (hs := g.dim.mild)
    | frost b _ u c =>
      apply ValuedPresentation.prod_push_aux (p.frost u c) (g.scroll.frost u c)
        g.scroll.fitting Z M hm N hn r
      all_goals exact ValuedPresentation.accurate_gen_right _ g.gen (hs := g.dim.mild)

end

variable [Hot] (C : PriceSystem ι)

lemma pull_prod (p : Scroll C.mood d X) (q : Scroll C.mood e Y)
    (Z : Frame ι) (M : Mats X Z) (hm k) :
    ((p.pull Z M hm k).prod q).lat C =
      ((p.prod q).lat C).pull (Z.prod Y) _ (fun i => (hm i).kron Inj.one) := by
  rw [← lat_pull _ _ _ _ _ (fun i => (k i).kron .one)]
  apply lat_eq_track
  refine .of_forall fun i => ⟨.refl _, fun _ _ _ => id, fun v x => ?_⟩
  change (((p.pp i).pullK (M i) (hm i) (k i)).prod (q.pp i)).Sol v x ↔
    (((p.pp i).prod (q.pp i)).pullK (M i ⊗ₖ 1) ((hm i).kron Inj.one) ((k i).kron .one)).Sol v x
  simp only [PP.sol_prod, PP.sol_pullK, PP.toCol_kron]

/-- Swap slots. With rescaling (used for associativity too). -/
lemma swap_prod (p : Scroll C.mood d X) (q : Scroll C.mood e Y)
    {f : Bulk ι} (h : C.Fits (d*e) f) (k : C.Fits (e*d) f) :
    (((p.prod q).lat C).rescale h).reindex (Y.prod X) (fun _ => .prodComm ..) =
      ((q.prod p).lat C).rescale k := by
  rw [← lat_rescale, ← lat_rescale]
  exact reindex_track C (.of_forall fun _ => PP.track_swap ..)

lemma assoc_prod {f u : Bulk ι} (p : Scroll C.mood d X) (q : Scroll C.mood e Y)
    (r : Scroll C.mood f Z) (h : C.Fits ((d*e)*f) u) (k : C.Fits (d*(e*f)) u) :
    ((((p.prod q).prod r).lat C).rescale h).reindex (X.prod (Y.prod Z))
        (fun _ => .prodAssoc ..) =
      ((p.prod (q.prod r)).lat C).rescale k := by
  rw [← lat_rescale, ← lat_rescale]
  exact reindex_track C (.of_forall fun _ => PP.track_assoc ..)

lemma prod_briq (p : BoundedGenerator C.mood d X) (q : BoundedGenerator C.mood e Y) :
    (p.scroll.prod q.scroll).lat C = (p.prod q).scroll.lat C :=
  lat_eq_track C (.of_forall fun _ => PP.track_gens ..)

end Scroll

section
variable {X Y Z T : Type} [DecidableEq X] [DecidableEq Z] [DecidableEq Y]

private lemma kron_rows (A : Matrix X T ℂ) (B : Matrix Z T ℂ) {W : Type} (I : Matrix Y W ℂ)
    [Fintype X] [Fintype Z] [Fintype Y] :
    (Equiv.sumProdDistrib X Z Y).pmat ℂ * ((fromRows A B) ⊗ₖ I) =
      fromRows (A ⊗ₖ I) (B ⊗ₖ I) := by
  rw [Equiv.pmat_mul]
  ext (x|z) <;> rfl

private lemma kron_cols (A : Matrix T X ℂ) (B : Matrix T Z ℂ) {W : Type} (I : Matrix W Y ℂ)
    [Fintype X] [Fintype Z] [Fintype Y] :
    (fromCols A B) ⊗ₖ I =
      fromCols (A ⊗ₖ I) (B ⊗ₖ I) * (Equiv.sumProdDistrib X Z Y).pmat ℂ := by
  rw [Equiv.mul_pmat]
  ext _ ⟨(x|z),_⟩ <;> rfl

end

namespace Scroll
variable [Hot] (C : PriceSystem ι)
  {p : Scroll C.mood d X} {r : Scroll C.mood d Z} {q : Scroll C.mood e Y}

lemma CompatibleFactors.sum_prod (h : p.CompatibleFactors q) (k : r.CompatibleFactors q) :
    (((p.sum r).prod q).lat C).reindex ((X.prod Y).sum (Z.prod Y))
        (fun _ => .sumProdDistrib ..) =
      ((p.prod q).lat C).sum ((r.prod q).lat C) := by
  unfold AmbientLattice.reindex
  have one := (q.lat C).arrow_one
  apply le_antisymm
  · rw [AmbientLattice.le_sum, AmbientLattice.push_arrow, AmbientLattice.push_arrow]
    have a := (h.sum k).accurate C
    obtain ⟨l,g⟩ := AmbientLattice.le_sum.mp (lat_sum C p r).le
    constructor
    · simpa [kron_cols] using a.arrow l one
    · simpa [kron_cols] using a.arrow g one
  · rw [AmbientLattice.sum_le]
    obtain ⟨l,g⟩ := AmbientLattice.sum_le.mp (lat_sum C p r).ge
    have t := (((p.sum r).prod q).lat C).arrow_push ((X.prod Y).sum (Z.prod Y))
      _ (fun i => .pmat (.sumProdDistrib ..))
    constructor
    · simpa [kron_rows] using t.comp ((h.accurate C).arrow l one)
    · simpa [kron_rows] using t.comp ((k.accurate C).arrow g one)

lemma CompatibleFactors.merge_prod (h : p.CompatibleFactors q) (k : r.CompatibleFactors q) (M f) :
    ((p.merge r M f).prod q).lat C =
      ((p.prod q).lat C).merge ((r.prod q).lat C)
        (fun i => M i ⊗ₖ (1 : Matrix (Y i) _ ℂ)) := by
  erw [Scroll.merge, AmbientLattice.merge, (h.sum k).push_prod, ← h.sum_prod C k,
    AmbientLattice.reindex, AmbientLattice.push_push]
  apply AmbientLattice.push_congr
  exact .of_forall fun i => by rw [kron_cols, one_kronecker_one]

lemma CompatibleFactors.guard_prod (h : p.CompatibleFactors q) (k : r.CompatibleFactors q) (M f) :
    ((p.guardAlong r M f).prod q).lat C =
      ((p.prod q).lat C).guardAlong ((r.prod q).lat C)
        (fun i => M i ⊗ₖ (1 : Matrix (Y i) _ ℂ)) := by
  let I i := (1 : Matrix (Y i) (Y i) ℂ)
  let s i := Equiv.sumProdDistrib (X i) (Z i) (Y i)
  erw [Scroll.guardAlong, AmbientLattice.guardAlong, pull_prod, ← h.sum_prod C k,
    AmbientLattice.reindex]
  rw [AmbientLattice.push_eq_pull _ _ _ (fun i => (s i).symm.pmat ℂ) _ (fun i => .pmat _)
    (fun i => Equiv.pmat_mul_symm _) (fun i => Equiv.pmat_symm_mul _), AmbientLattice.pull_pull]
  apply AmbientLattice.pull_congr
  exact .of_forall fun i => by
    have t := kron_rows (1 : Matrix (X i) _ ℂ) (M i) (I i)
    rw [one_kronecker_one] at t
    rw [← t, ← Matrix.mul_assoc, Equiv.pmat_symm_mul, Matrix.one_mul]

lemma CompatibleFactors.shift_prod (h : p.CompatibleFactors q) (s : ℝ) :
    ((p.shift s).prod q).lat C = ShiftedLattice.shift ((p.prod q).lat C) s := by
  erw [Scroll.shift, stoke, h.push_prod, ← AmbientLattice.push_cash _ (p.prod q).dim
    _ (C.mood.cash_ne s) (C.mood.tendsto_cash s)]
  apply AmbientLattice.push_congr
  exact .of_forall fun i => by rw [smul_kronecker, one_kronecker_one]

end Scroll

namespace Scroll
variable {R S : Reg ι} {C : PriceSystem ι}

open OAI.Analysis

/-- Volume times another frame's relative size
(defined termwise, as even the trim of an infinite volume scaled by
a bounded factor can depend on more than the limit of that factor). -/
@[implicit_reducible]
def cross (C : PriceSystem ι) (p : Scroll C.mood d X) (e : Bulk ι) (Y : Frame ι) : OAI.Analysis.RealGerm C.ultra :=
  (PriceSystem.split (motive := fun C => Scroll C.mood d X → OAI.Analysis.RealGerm C.ultra) C
    (fun _ s c r => (r.arch s c).cross e Y)
    (fun _ _ s c r => (r.frost s c).cross e Y)) p

variable [Hot]

lemma cross_reg (p : Scroll C.mood d X) (S : Reg ι) : p.cross C S.bulk S = vol (p.lat C) := by
  cases C using PriceSystem.split with
  | arch b u c => exact ((p.arch u c).cross_reg S).trans (p.arch u c).vol_lat.symm
  | frost b _ u c => exact ((p.frost u c).cross_reg S).trans (p.frost u c).vol_lat.symm

lemma Accurate.vol_prod {p : Scroll C.mood d X} {q : Scroll C.mood e Y}
    (h : p.Accurate C q) :
    vol ((p.prod q).lat C) = p.cross C e Y + q.cross C d X := by
  cases C using PriceSystem.split with
  | arch b u c => exact ((p.arch u c).prod (q.arch u c)).vol_lat.trans h
  | frost b _ u c => exact ((p.frost u c).prod (q.frost u c)).vol_lat.trans h

lemma Accurate.vol_pack {p : Scroll C.mood R.bulk R} {q : Scroll C.mood S.bulk S}
    (h : p.Accurate C q) :
    vol ((p.pack q).lat C) = vol (p.lat C) + vol (q.lat C) := by
  cases C using PriceSystem.split with
  | arch b u c => exact Rep.Accurate.vol_prodR (p := p.arch u c) (q := q.arch u c) h
  | frost b _ u c => exact ValuedPresentation.Accurate.vol_prodR (p := p.frost u c) (q := q.frost u c) h

lemma call_pack_le (p : Scroll C.mood R.bulk R) (q : Scroll C.mood S.bulk S)
    {p' : Scroll C.mood R.bulk R} {q' : Scroll C.mood S.bulk S}
    (h : p'.Accurate C q') (a b : ℝ) :
    call ((p.pack q).lat C) ((p'.pack q').lat C) (a+b) ≤
      call (p.lat C) (p'.lat C) a + call (q.lat C) (q'.lat C) b := by
  cases C using PriceSystem.split with
  | arch k u c =>
    exact (p.arch u c).call_prodR_le (q.arch u c) (p' := p'.arch u c) (q' := q'.arch u c) h a b
  | frost k _ u c =>
    exact (p.frost u c).call_prodR_le (q.frost u c) (p' := p'.frost u c) (q' := q'.frost u c) h a b

variable (C) {p p' : Scroll C.mood d X} {q : Scroll C.mood e Y}

lemma CompatibleFactors.inf_prod (h : p.CompatibleFactors q) (k : p'.CompatibleFactors q) :
    ((p.guardAlong p' 1 .one).prod q).lat C =
      (p.prod q).lat C ⊓ (p'.prod q).lat C := by
  rw [h.guard_prod C k]
  simp only [Pi.one_apply, one_kronecker_one]
  exact AmbientLattice.guardAlong_one ..

lemma CompatibleFactors.sup_prod (h : p.CompatibleFactors q) (k : p'.CompatibleFactors q) :
    ((p.merge p' 1 .one).prod q).lat C =
      (p.prod q).lat C ⊔ (p'.prod q).lat C := by
  rw [h.merge_prod C k]
  simp only [Pi.one_apply, one_kronecker_one]
  exact AmbientLattice.merge_one ..

lemma CompatibleFactors.gap_prod {q : Scroll C.mood S.bulk S} (h : p.CompatibleFactors q) (k : p'.CompatibleFactors q) :
    gap ((p.prod q).lat C) ((p'.prod q).lat C) = gap (p.lat C) (p'.lat C) := by
  rw [gap, ← h.sup_prod C k, ((h.merge k _ _).accurate C).vol_prod,
      (k.accurate C).vol_prod, add_sub_add_right_eq_sub, cross_reg, cross_reg, lat_merge,
      AmbientLattice.merge_one]
  rfl

lemma CompatibleFactors.call_prod {q : Scroll C.mood S.bulk S} (h : p.CompatibleFactors q) (k : p'.CompatibleFactors q) :
    call ((p.prod q).lat C) ((p'.prod q).lat C) = call (p.lat C) (p'.lat C) := by
  ext s
  rw [call, ← h.shift_prod, k.gap_prod C (h.shift _), lat_shift]
  rfl

end Scroll

namespace Scroll
variable {R S : Reg ι} [Hot] {C : PriceSystem ι}
  {p p' : Scroll C.mood R.bulk R} {q q' : Scroll C.mood S.bulk S}

lemma gap_pack_le (a : p.Accurate C q)
    (p' : Scroll C.mood R.bulk R) (q' : Scroll C.mood S.bulk S) :
    gap ((p.pack q).lat C) ((p'.pack q').lat C) ≤
      gap (p.lat C) (p'.lat C) + gap (q.lat C) (q'.lat C) := by
  simpa only [add_zero, call_zero] using call_pack_le p' q' a 0 0

open Set MeasureTheory in
lemma thin_pack (a : p'.Accurate C q') (h : Thin (p.lat C) (p'.lat C))
    (k : Thin (q.lat C) (q'.lat C)) :
    Thin ((p.pack q).lat C) ((p'.pack q').lat C) := by
  cases C using PriceSystem.split with
  | arch b s c =>
    exact Rep.thin_prodR
      (p := p.arch s c) (q := q.arch s c) (p' := p'.arch s c) (q' := q'.arch s c) a h k
  | frost =>
    obtain ⟨f, hf, bf⟩ := h
    obtain ⟨g, hg, bg⟩ := k
    refine ⟨fun s => f (1/2*s) + g (1/2*s), ?_, ?_⟩
    · have sc (f : ℝ → ℝ) (h : IntegrableOn f (Ioi 0)) :
          IntegrableOn (fun s => f (1/2*s)) (Ioi 0) :=
        (integrableOn_Ioi_comp_mul_left_iff f 0 (by norm_num)).mpr (by rwa [mul_zero])
      exact (sc f hf).add (sc g hg)
    · intro s hs
      have h := call_pack_le p q a (1/2*s) (1/2*s)
      rw [show 1/2*s + 1/2*s = s by ring] at h
      rw [map_add]
      exact h.trans (add_le_add (bf _ (by positivity)) (bg _ (by positivity)))

lemma same_pack (a : p.Accurate C q) (a' : p'.Accurate C q')
    (h : Same (p.lat C) (p'.lat C)) (k : Same (q.lat C) (q'.lat C)) :
    Same ((p.pack q).lat C) ((p'.pack q').lat C) :=
  ⟨thin_pack a' h.1 k.1, thin_pack a h.2 k.2⟩

lemma pack_origin (C : PriceSystem ι) (R S : Reg ι) :
    ((origin C.mood R).pack (origin C.mood S)).lat C = zeroPt C (R.prod S) := by
  cases C using PriceSystem.split
  · exact Rep.prodR_origin ..
  · exact lat_eq_track _ (.of_forall fun _ => PP.track_wires 0)

lemma Accurate.same_pack (a : p.Accurate C q)
    (h : Same (zeroPt C R) (p.lat C)) (k : Same (zeroPt C S) (q.lat C)) :
    Same (zeroPt C (R.prod S)) ((p.pack q).lat C) := by
  rw [← pack_origin]
  exact Scroll.same_pack ((good_origin ..).accurate C (good_origin ..)) a h k

lemma pack_briq (p : BoundedGenerator C.mood R.bulk R) (q : BoundedGenerator C.mood S.bulk S) :
    (p.scroll.pack q.scroll).lat C = (p.pack q).scroll.lat C := by
  rw [pack, lat_rescale, prod_briq, ← lat_rescale]
  rfl

end Scroll
end OAI.NumberTheory.Transcendence.PeriodBounds
