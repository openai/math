module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.FarFace
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Stand.Counterstand
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.SparseGrade

import OAI.CategoryTheory.Langlands.ReductionTail
import OAI.Combinatorics.Langlands.GapSup
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Pricing via sparse and radial probes, bank by bank

The two kinds of low price share one denominator (the saturated
forest). In radial pricing this relies on clearance of a single
detector, in sparse pricing on sparsity after adjoining a ray to
the forest. The latter is an analytic input here as SparseGrade.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands Combinatorics.Langlands

open scoped Ac
open EN Real

variable {K : LabelKit} {A : Lab K} {m : Micro} {B E : ℝ} {a : Arcade m B}

lemma Arcade.unit_dust (a : Arcade m B) :
    (a.u + 4 * a.H) * a.tiny ≤ a.dust := by
  exact mul_le_mul_of_nonneg_right (by growth [a.scope]) (by positivity)

lemma Arcade.ticket_dust (a : Arcade m B) :
    a.u * a.tiny ≤ a.dust :=
  (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)).trans
    a.unit_dust

variable [GenericKit.{0}] [VelocityKit.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] {F : RateAtlas K} {p : Nat.Primes}
  {q : Vocalist F p C}
  {n : Net q.geo A} {D : FB C}

/-- Winning morphism for a bank test. -/
structure Teller (q : Vocalist F p C) (E : ℝ) (a : Arcade m B)
    (b : BankTest q.geo A) (f : Mor (q.rep.wire A) D) : Prop where
  fen : Rates.fen q E b.net ≤ ((gen C).map f).ker
  low {x : Echo q.geo A} : x.energy m = E → ∀ {l}, b.Low m B a.u x l →
    Sealed (((win a.H).map f).push (genRed a.H (slip q B E x))) (l - a.tick)
      (a.dust * quota m (tag B E))
  high {x : Echo q.geo A} : x.energy m = E → ∀ {u}, b.High m B a.u E x u →
    Exhibit a.H (((win a.H).map f).push (genRed a.H (slip q B E x)))
      (rk (slip q B E x)) (u + a.bend)
      (a.dust * quota m (tag B E))

variable {x : Echo q.geo A}

private lemma fen_rk (n : Net q.geo A) (H E : ℝ) :
    rk (genRed H (fen q E n)) ≤
      ∑ i, rk (genRed H (pruning q.vox (n.ray i) E (n.loss i))) := by
  simp_rw [rk_genRed, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (le_max_right ..)
  simpa [fen,gap_eq,Sb.rk_bot] using gap_sup_left Finset.univ
    (fun i => pruning q.vox (n.ray i) E (n.loss i)) ⊥

omit [VelocityKit] in
private lemma sparse_num (hn : n.Fits m E) (a : Arcade m B) :
    a.H * (((Fintype.card n.Idx + 1 : ℝ)^2) *
      exp (-workerClock m * (E/2+1/B^10))) ≤ a.dust * quota m (tag B E) := by
  rw [← quota,show E/2 + 1/B^10 = (1/B^10 + extra B) + tag B E by unfold tag; ring,
    quota_add, ← mul_assoc (_ ^ 2), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  growth unfold [extra,Arcade.dust,Arcade.tiny,Arcade.tip,pot,quota] [a.data,a.scope,hn.count]

private lemma sparse_gap (grade : SparseGrade q.vox) (hn : n.Fits m E) (hx : x.energy m = E)
    (hs : (n.add x 0).Sparse m E (1/B^10)) (a : Arcade m B) :
    rk (genRed a.H (slip q B E x)) - gap (genRed a.H (slip q B E x))
      (genRed a.H (fen q E n)) ≤ a.dust * quota m (tag B E) := by
  have h : (n.add x (extra B)).Sparse m E (1/B^10) := by
    obtain ⟨d,g,v,k⟩ := hs
    refine ⟨d,g,?_,k⟩
    rintro (_|i)
    · exact a.extra_le.trans g
    exact v (some i)
  have z := grade m _ a.Hpos.le (by growth [a.riches])
    (by rintro (_|i); exact hx; exact hn.energy _) h
  have inc : forest q.vox a.H E (n.add x (extra B)) ≤
      genRed a.H (slip q B E x) ⊔ genRed a.H (fen q E n) := by
    refine Finset.sup_le ?_
    rintro (_|i) -
    · exact le_sup_left
    exact (genRed_mono _ (fen_ge n E i)).trans le_sup_right
  rw [gap_eq]
  refine le_trans ?_ (le_trans z ?_)
  · erw [Fintype.sum_option]
    change _ ≤ (rk (genRed _ (slip q B E x)) +
      ∑ i, rk (genRed a.H (pruning q.vox (n.ray i) E (n.loss i)))) - _
    linarith only [rk_mono inc, fen_rk n a.H E]
  rw [show Fintype.card (n.add x (extra B)).Idx = Fintype.card n.Idx + 1 from Fintype.card_option,
    Nat.cast_add,Nat.cast_one]
  exact sparse_num hn a

variable [BT.AptAPI.{0}] [TangentAPI.{0,0}] [ResidueKit.{0}]

theorem teller_sparse (hq : q.Valid) (grade : SparseGrade q.vox)
    (hn : n.Fits m E) (hs : E ≤ B^2) (a : Arcade m B) :
    ∃ D : FB C, ∃ f : Mor (q.rep.wire A) D, Teller q E a ⟨n,none⟩ f := by
  obtain ⟨D,f,hf,e⟩ := exists_strict (fen q E n)
  refine ⟨D,f,e.ge,?_,?_⟩
  · rintro x hx l (h|⟨r,hr,_⟩)
    · exact (h.seal hq hn hx hs e.ge).weaken le_rfl
        (mul_le_mul_of_nonneg_right a.ticket_dust (by positivity))
    cases hr
  rintro x hx u ⟨h,hu⟩
  refine Exhibit.weaken ?_ (add_nonneg hu a.bend_pos.le) le_rfl
  refine ⟨le_rfl,(thick_push_le ..).trans (thick_genRed ..),?_⟩
  have z := sparse_gap grade hn hx h a
  rw [← e,genRed_ker hf, ← Mor.pull_bot, ← Mor.gap_gc,rk_genRed,mul_comm] at z
  rw [sub_zero,through,spend_killed (killed_win ..)]
  exact z

variable [Subsingleton (Eval C)]

theorem teller_radial {r : Radial q.geo A} (hq : q.Valid) (ret : Returns C)
    (hn : n.Fits m E) (hr : r.Fits n m B a.u E) (hs : E ≤ B^2) :
    ∃ D : FB C, ∃ f : Mor (q.rep.wire A) D, Teller q E a ⟨n,some r⟩ f := by
  obtain ⟨_,⟨d⟩⟩ := hq.studio.portray r.here
  let w : Stand (hq.till A) d (r.rebate - a.bend/2) := Classical.ofNonempty
  let k : w.After (fen q E n) := Classical.ofNonempty
  have ker : fen q E n ≤ ((gen C).map (w.left ≫ₐ k.out)).ker := by
    rw [k.ker_left]
    change _ ≤ (aid _).pull _
    rw [Mor.aid_pull]
  have bill := a.bill_div (L := tag B E) a.streets dist_nonneg
    (d := dist 0 r.here) (by rw [dist_comm,r.backward]; exact hr.reach)
  refine ⟨_,_,ker,?_,?_⟩
  · intro x hx l test
    refine Sealed.weaken ?_ le_rfl (mul_le_mul_of_nonneg_right a.ticket_dust (by positivity))
    rcases test with h | ⟨_,⟨⟩,h⟩
    · exact h.seal hq hn hx hs ker
    rcases le_total (l-a.tick) 0 with hl|hl
    · exact .free hl (by positivity)
    rw [← hq.till_patch, AF.map_seq,Mor.seq_push]
    refine Sealed.push ?_ _
    refine (gap_anti_right (spend_mono _ le_top) _).trans
      ((w.pitch_low hq.studio ((slip_bond B hx).cut hq) a.Hpos.le hl
        (a.tilt_pos a.streets) (m:=a.tick) ?_).trans ?_)
    · rw [x.stake_fee]; rw [r.price_one] at h
      linarith only [h,a.bend_pos]
    · rw [x.tax]; exact bill
  rintro x hx u ⟨live,price⟩
  have hu := live.floor.trans (add_le_add_left price _)
  refine Exhibit.weaken (ret.exhibit d (w.right ≫ₐ k.out) (slip q B E x) _ a.Hpos.le hu
    (d := 4 * (a.tiny * quota m (tag B E))) (by positivity)
    ((thick_push_le ..).trans (thick_genRed ..))
    (ε := a.u * a.tiny * quota m (tag B E)) ?_
    ((k.reserve _).trans (add_le_add le_rfl (live.escape hq hr hn hx d)))) le_rfl ?_
  · rw [← hq.till_patch,AF.map_seq,AF.map_seq,Mor.seq_push,Mor.seq_push, ← push_spend]
    refine (Mor.gap_push ..).trans
      ((w.pitch_high hq.studio ((slip_bond B hx).cut hq) a.Hpos.le hu
        (a.tilt_pos a.streets) (m:=a.tick) ?_).trans ?_)
    · rw [x.stake_fee]; rw [r.price_one] at price
      linarith only [price,a.bend_slack,a.bend_pos,
        div_pos a.pos (pow_pos a.cash.pos 4)]
    rw [x.tax]; exact bill
  linear_combination quota m (tag B E) * a.unit_dust

theorem teller_exists (hq : q.Valid) (ret : Returns C) (grade : SparseGrade q.vox)
    {b : BankTest q.geo A} (fit : b.Fits m B a.u E) (hs : E ≤ B^2) :
    ∃ D : FB C, ∃ f : Mor (q.rep.wire A) D, Teller q E a b f := by
  obtain ⟨n,_|r⟩ := b
  · exact teller_sparse hq grade fit.net hs a
  exact teller_radial hq ret fit.net (fit.probe _ rfl) hs

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
