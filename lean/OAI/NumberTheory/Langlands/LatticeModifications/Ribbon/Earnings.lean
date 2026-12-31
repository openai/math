module

public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Duplex
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Spectrum.Spectrum
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.DialLamp
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pocket
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fuse.FusingFuse
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Optic
import OAI.NumberTheory.Langlands.AFSq

/-!
# Real inequalities for measuring a lower payment
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

open Filter
open scoped Topology

variable {I : Type*} {U : Filter I}

/-- Asymptotic lower bound, in a form suitable for variable finite sums. -/
def Lower (U : Filter I) (f : I → ℝ) (a : ℝ) : Prop :=
  ∀ b < a, ∀ᶠ i in U, b ≤ f i

namespace Lower

variable {f g : I → ℝ} {a b : ℝ}

lemma lower (h : Tendsto f U (𝓝 a)) : Lower U f a :=
  fun _ hb => h.eventually (eventually_ge_nhds hb)

lemma le [NeBot U] (lo : Lower U f a) (hi : Tendsto f U (𝓝 b)) : a ≤ b := by
  by_contra! h
  obtain ⟨x,bx,xa⟩ := exists_between h
  obtain ⟨_,h₁,h₂⟩ := ((lo x xa).and (hi.eventually (eventually_lt_nhds bx))).exists
  exact h₂.not_ge h₁

lemma mono (h : Lower U f a) (k : ∀ᶠ i in U, f i ≤ g i) : Lower U g a :=
  fun b hb => (h b hb).mp (k.mono fun _ h => fun j => j.trans h)

lemma congr (h : Lower U f a) (k : f =ᶠ[U] g) : Lower U g a :=
  h.mono (k.mono fun _ h => h.le)

private theorem less {z : ℝ} (h : z < a * b) :
    ∃ t < b, z < a * t := by
  have lim : Tendsto (fun t : ℝ => a * t) (𝓝[<] b) (𝓝 (a*b)) :=
    (tendsto_const_nhds.mul tendsto_id).mono_left nhdsWithin_le_nhds
  have e : ∀ᶠ t in 𝓝[<] b, t < b := self_mem_nhdsWithin
  exact (e.and (lim.eventually (eventually_gt_nhds h))).exists

lemma scale (h : Tendsto f U (𝓝 a)) (hf : ∀ᶠ i in U, 0 ≤ f i)
    (k : Lower U g b) : Lower U (fun i => f i * g i) (a*b) := by
  intro x hx
  obtain ⟨t,tb,xt⟩ := less hx
  filter_upwards [hf,k t tb,lower (h.mul (tendsto_const_nhds (x := t))) _ xt] with i hi h₁ h₂
  exact h₂.trans (mul_le_mul_of_nonneg_left h₁ hi)

section

variable {M : I → Type*} [∀ i, Finite (M i)]
    {f g : ∀ i, M i → ℝ}

lemma aggregate
    (h : Tendsto (fun i => ∑' j, f i j) U (𝓝 a))
    (hf : ∀ᶠ i in U, ∀ j, 0 ≤ f i j)
    (k : ∀ t < b, ∀ᶠ i in U, ∀ j, t ≤ g i j) :
    Lower U (fun i => ∑' j, f i j * g i j) (a*b) := by
  intro x hx
  obtain ⟨t,tb,xt⟩ := less hx
  filter_upwards [hf,k t tb,lower (h.mul (tendsto_const_nhds (x := t))) _ xt] with i hi h₁ h₂
  apply h₂.trans
  let := Fintype.ofFinite (M i)
  rw [tsum_fintype, tsum_fintype, Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h₁ j) (hi j)

end

end Lower

end OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

end
end

/-!
# Earnings along an identity tape

General PIT tool: calculate the rank of a spectral passage of an
identity by cell price lower estimates, with the right to substitute
any valid slips for the cells. This extends the length formula.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

open PIT Supply Filter
open scoped Ac Topology

section Square

variable {C D : Ac.{0}} [Abel C] [Abel D] {F : AF D C}
variable {X : C} {Y Z : D}

private lemma defect_sup (s t : Sb X) : (s ⊔ t).defect t = s.defect t := by
  have e := t.proj.push_ker
  rw [Sb.ker_proj] at e
  rw [Sb.defect,Mor.push_sup,e,sup_bot_eq,Sb.defect]

private lemma pay_range (e : F.Exact) {f : Mor Y Z}
    {y : Sq X (F Y)} {z : Sq X (F Z)}
    (h : y.Square z (aid _) (F.map f)) :
    Nonempty (IsoA (F f.range.obj) (y.hi.defect z.lo)) := by
  have p := h.pull_push ⊤
  rw [Mor.push_top,Sq.pull_top,Mor.aid_push] at p
  have a := iso_defect (z.seq (e.sq (Sq.mono f.range.incl f.range.incl_monic)))
  rwa [Sq.seq_lo,e.sq_lo,Sq.mono_lo,AF.sub_bot,Sq.pull_bot,Sq.seq_hi,e.sq_hi,
    Sq.mono_hi,Sb.range_incl,e.sub_range,p,defect_sup] at a

end Square

variable {I D : Type} [Serre.Available.{0}]

section Cost

variable {p : I → Film} {U : UFrame I}
variable {X : ∀ i, (p i).C} {s t : ∀ i, Sb (X i)}

private lemma cost_tendsto {d : ℝ} (hd : 0 ≤ d)
    (h : (haze U p).ν (((haze U p).fuse.cut s).defect ((haze U p).fuse.cut t)) =
      ENNReal.ofReal d) :
    Tendsto (fun i => (p i).ν ((s i).defect (t i))) U.f (𝓝 d) := by
  rw [Fog.ν_cut_defect] at h
  have k := haze.tendsto U p (fun i => (s i).defect (t i))
  rw [h] at k
  have l := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp k
  simpa [Function.comp_def,ENNReal.toReal_ofReal hd,
    ENNReal.toReal_ofReal (Film.nonneg _ _)] using l

private lemma price_limit {Y : (amber U p).C} (y : Sq ((haze U p).fuse.obj X) (light U p Y))
    (hs : y.hi = (haze U p).fuse.cut s) (ht : y.lo = (haze U p).fuse.cut t) :
    Tendsto (fun i => (p i).ν ((s i).defect (t i))) U.f (𝓝 (len _ Y)) := by
  refine cost_tendsto ((len _).nonneg _) ?_
  rw [← hs,← ht,← (haze U p).ν_iso (iso_defect y).some,ν_light]

private lemma rank_limit {Y Z : (amber U p).C} {f : Mor Y Z}
    {y : Sq ((haze U p).fuse.obj X) (light U p Y)}
    {z : Sq ((haze U p).fuse.obj X) (light U p Z)}
    (h : y.Square z (aid _) ((light U p).map f))
    (hs : y.hi = (haze U p).fuse.cut s) (ht : z.lo = (haze U p).fuse.cut t) :
    Tendsto (fun i => (p i).ν ((s i).defect (t i))) U.f (𝓝 ((len _).rk f)) := by
  refine cost_tendsto ((len _).rk_nonneg _) ?_
  rw [← hs,← ht,← (haze U p).ν_iso
    (pay_range (light_sat ..).exact h).some,ν_light]
  rfl

end Cost

variable {M : Machine I} {o : Office M D} {s : Station I}
variable {q : Batch M.N} {e d : Entry I D}

def earnings (R : Reader M D) (q : Batch M.N) (e d : Entry I D) : ℝ :=
  (len _).rk (R.map ⟨q,e⟩ ⟨q,d⟩ (MX.id M q))

def slips (p : Lamps M) (r : Receipts M q) (P Q : Plate p) (i : I) : ℝ :=
  (p i).ν ((P.claim r i).defect (Q.claim r i))

abbrev royalty (o : Office M D) (r : Receipts M q) (e d : Entry I D) :=
  slips o.lamp r (o.rate ⟨q,e⟩ false) (o.rate ⟨q,d⟩ true)

lemma len_royalty (he : o.Rules s ⟨q,e⟩)
    {r : Receipts M q} (hr : Receipts.Valid s.U r) :
    Tendsto (royalty o r e e) s.U.f (𝓝 (len _ ((o.reader s.U).obj ⟨q,e⟩))) :=
  price_limit he.good.sq
    (he.good.sq_hi.trans (he.airClaim_eq false hr).symm)
    (he.good.sq_lo.trans (he.airClaim_eq true hr).symm)

lemma rk_royalty (he : o.Rules s ⟨q,e⟩) (hd : o.Rules s ⟨q,d⟩)
    {r : Receipts M q} (hr : Receipts.Valid s.U r)
    (h : (o.lease s).pass false ⟨q,e⟩ ⟨q,d⟩ (MX.id _ _)) :
    Tendsto (royalty o r e d) s.U.f (𝓝 (earnings (o.reader s.U) q e d)) := by
  have sq := he.square hd h
  rw [Viewer.airMap_id] at sq
  exact rank_limit sq
    (he.good.sq_hi.trans (he.airClaim_eq false hr).symm)
    (hd.good.sq_lo.trans (hd.airClaim_eq true hr).symm)

lemma royalty_pass (he : o.Rules s ⟨q,e⟩) (hd : o.Rules s ⟨q,d⟩)
    {r : Receipts M q} (hr : Receipts.Valid s.U r)
    (h : ∀ k, Tendsto
      (slips o.lamp r (o.rate ⟨q,e⟩ k) (o.rate ⟨q,d⟩ k)) s.U.f (𝓝 0)) :
    (o.lease s).pass false ⟨q,e⟩ ⟨q,d⟩ (MX.id _ _) := by
  rw [he.pass_false_iff hd,Viewer.airMap_id]
  intro k
  rw [Mor.aid_push,← he.airClaim_eq _ hr,← hd.airClaim_eq _ hr]
  exact (subtle_iff_air ..).mp (h k)

variable {K : Type} {p : K → M.Pick} {b : Spectrum M D}

private abbrev cell (b : Spectrum M D) (q : Batch M.N) (e d : Entry I D) (i j) :=
  (b.cell ⟨q,e⟩ false i j).defect (b.cell ⟨q,d⟩ true i j)

private abbrev wage (b : Spectrum M D) (q : Batch M.N) (e d : Entry I D) (i : I) : ℝ :=
  (b.lamp i).ν ((b.room ⟨q,e⟩ false i).defect (b.room ⟨q,d⟩ true i))

omit [Serre.Available] in
private lemma wage_eq (i) :
    wage b q e d i =
      ∑' j, b.weight i j * ((b.lamp i).ν (cell b q e d i j) / b.weight i j) := by
  let := Fintype.ofFinite (M.Mask i)
  have k : Nonempty (IsoA (bipro (cell b q e d i))
      ((b.room ⟨q,e⟩ false i).defect (b.room ⟨q,d⟩ true i))) :=
    (b.cut_cell ⟨q,e⟩ false i).defect_iso (b.cut_cell ⟨q,d⟩ true i)
  rw [wage,← Lamp.ν_iso _ k.some,Lamp.ν_bp,tsum_fintype]
  exact Finset.sum_congr rfl fun j _ => (mul_div_cancel₀ _ (b.pos i j).ne').symm

theorem earnings_lower (he : b.Rules p s ⟨q,e⟩) (hd : b.Rules p s ⟨q,d⟩)
    (pass : (b.lease p s).pass false ⟨q,e⟩ ⟨q,d⟩ (MX.id _ _))
    {m g} (h : ∀ k, g ≤ earnings ((b.pick (p k)).reader s.U) q e d)
    (t : Tendsto b.totalWeight s.U.f (𝓝 m)) :
    m * g ≤ earnings (b.reader s.U) q e d := by
  have sq := he.square hd pass
  rw [show b.airMap s (MX.id M q) = aid _ from (b.screen s).id ..] at sq
  have hi : Tendsto (wage b q e d) s.U.f (𝓝 (earnings (b.reader s.U) q e d)) :=
    rank_limit sq he.good.sq_hi hd.good.sq_lo
  refine Lower.le ?_ hi
  rw [funext wage_eq]
  refine Lower.aggregate t (.of_forall fun i j => (b.pos i j).le) ?_
  intro x hx
  refine he.split fun k => ?_
  simp only [← b.pick_cost (p k)]
  exact (rk_royalty (he.individual k) (hd.individual k)
    (he.individual k).auth (pass k)).eventually (eventually_ge_nhds (hx.trans_le (h k)))

end OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

/-!
# Singleton revenue at an ordinary post
-/
namespace OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

open PIT Supply Filter
open scoped Ac Topology

variable {I D : Type} {M : Machine I} {s : Station I} {x : Qty}
variable {A : I → Tokens} {m : I → Marker} {E : Battery M}

structure Post (s : Station I) (x : Qty) (A : I → Tokens) (m : I → Marker)
    (E : Battery M) (t : ℝ) : Prop where
  mark : OrdMark s x A m
  tendsto : Tendsto (fun i => (M.bench i).rank (E i) * s.unit m i) s.U.f (𝓝 t)

variable {t : ℝ}

private def coins (A : I → Tokens) (E : Battery M) :
    Receipts M (.word A E) := fun i _ => Slip.penny M i (A i)

private lemma valid (h : Post s x A m E t) :
    Receipts.Valid s.U (coins A E) :=
  h.mark.plain.mono fun i hp _ => by
    rw [Batch.word_term]
    exact Slip.penny_valid hp

variable {p : Lamps M}

private lemma pay_coin (P Q : Plate p) (i)
    (full : (p i).Full) :
    (M.bench i).rank (E i) * s.unit m i * plateQuote s P Q A m i =
      slips p (coins A E) P Q i := by
  obtain ⟨w⟩ := full.runs
  let l : Dial M i (Batch.word A E i) (fun _ : Unit => A i) (fun _ => E i) :=
    ⟨Equiv.refl _, fun _ => ⟨rfl, .refl _⟩⟩
  have cut (P : Plate p) :
      (l.seam w).Cut (fun _ => P.cut i (A i)) (P.claim (coins A E) i) := by
    have k := l.seam_cut w full.toGood.bright P (coins A E i)
    unfold coins at k
    rw [show P.signed i (A i) (.penny M i (A i)) = P.cut i (A i) by
      erw [Plate.signed, Slip.penny_map, Bench.Eye.map_aid, Mor.aid_push]; rfl] at k
    exact k
  rw [slips,← Lamp.ν_iso _ ((cut P).defect_iso (cut Q)).some,full.mix_ν,plateQuote,
    mul_assoc,mul_div_cancel₀ _ (s.unit_pos m i).ne']
  simp [mul_comm]

private lemma tends (h : Post s x A m E t)
    {P Q : Plate p} {b} (full : ∀ i, (p i).Full)
    (tq : Tendsto (plateQuote s P Q A m) s.U.f (𝓝 b)) :
    Tendsto (slips p (coins A E) P Q) s.U.f (𝓝 (t*b)) :=
  (h.tendsto.mul tq).congr' (.of_forall fun i => pay_coin _ _ _ (full i))

variable [Serre.Available.{0}] {o : Office M D} {e d : Entry I D}

abbrev coinPlate (o : Office M D) (e : Entry I D) := o.duo.cut e.yaw

lemma len_post (h : Post s x A m E t) (he : o.Rules s ⟨.word A E,e⟩)
    {b} (full : ∀ i, (o.lamp i).Full)
    (tq : Tendsto (plateQuote s (coinPlate o e false) (coinPlate o e true) A m) s.U.f (𝓝 b)) :
    len _ ((o.reader s.U).obj ⟨.word A E,e⟩) = t*b :=
  tendsto_nhds_unique (len_royalty he (valid h)) (tends h full tq)

lemma pass_post (h : Post s x A m E t)
    (he : o.Rules s ⟨.word A E,e⟩) (hd : o.Rules s ⟨.word A E,d⟩)
    {b} (full : ∀ i, (o.lamp i).Full)
    (tq : ∀ k, Tendsto (plateQuote s (coinPlate o e k) (coinPlate o d k) A m) s.U.f (𝓝 0))
    (lo : Lower s.U.f (plateQuote s (coinPlate o e false) (coinPlate o d true) A m) b) :
    (o.lease s).pass false ⟨.word A E,e⟩ ⟨.word A E,d⟩ (MX.id _ _) ∧
      t*b ≤ earnings (o.reader s.U) (.word A E) e d := by
  have pass := royalty_pass he hd (valid h) fun k => by
    simpa only [mul_zero] using tends h full (tq k)
  refine ⟨pass, Lower.le ?_ (rk_royalty he hd (valid h) pass)⟩
  have low := Lower.scale h.tendsto (.of_forall fun _ => mul_nonneg
    (Bench.rank_nonneg ..) (Station.unit_pos ..).le) lo
  exact low.congr (.of_forall fun i => pay_coin _ _ _ (full i))

end OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

end
end
