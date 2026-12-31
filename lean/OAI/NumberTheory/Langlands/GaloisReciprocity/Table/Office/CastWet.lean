module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Peer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.HeightExcess
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide

/-!
# Specializing backed readings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open ArithmeticIntersections Fwd.Delivery
open scoped Ac
variable {A : Arith} [A.Full] {P : PrimePlaces A} {t : Terrain} {L : ℝ} {T : ETape P L}

namespace Office

open Combinatorics.Langlands

omit [A.Full] in
lemma sp_disjoint {M : A.Bundle} (g : M.Neutral) {x y : M.Cut}
    (hx : M.Clear x) (hy : M.Clear y) (hd : Disjoint x y) (v : P.Valid)
    (p a b) : Disjoint (P.sp p a b M x) (P.sp p a b M y) := by
  let : ∀ q, (P.spec q).Good := fun _ => v.spec (Set.mem_univ _)
  have k := g.height_pays (v := P.place)
    (fun _ _ => v.coprime (Set.mem_univ _) (Set.mem_univ _)) P.spec
    {p} (fun _ => a) (fun _ => b) x y
  rw [g.height_eq_zero_iff.mpr hx,g.height_eq_zero_iff.mpr hy,add_zero,
    Finset.sum_singleton, v.weight (Set.mem_univ _), one_mul] at k
  have j := ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp (le_add_self.trans k))
  rw [Arith.Specialization.excess, Arith.Place.len, v.weight (Set.mem_univ _),
    div_one, hd.eq_bot] at j
  apply disjoint_iff.mpr
  symm
  refine eq_of_le_of_rk_ge bot_le ?_
  change rk (P.sp p a b M x ⊓ P.sp p a b M y) - _ * rk (⊥ : M.Cut) ≤ 0 at j
  rw [Arith.rk_sb_bot]
  rwa [Sb.rk_bot,mul_zero,sub_zero] at j

variable (h : Office T) {x y : Letter t T} (n : x.Noble) (m : y.Noble) (c : x.Dry y)
include h n m c

lemma base_disjoint {w} (hw : 0 ≤ w) (p a b) :
    Disjoint (P.sp p a b (T.T w) (x.base w)) (P.sp p a b (T.T w) (y.base w)) :=
  sp_disjoint (h.v.neutral hw) (n.back.clear hw) (m.back.clear hw)
    (h.base_pair n m c hw).1 h.v.places p a b

lemma paired : x.Wet y := by
  intro i s j
  have e : x.l i s j ⊓ y.l i s j = ⊥ := RankUnit.ext
    (((h.base_disjoint n m c i.pos.le ..).mono (n.back.window ..) (m.back.window ..)).eq_bot)
  refine ⟨disjoint_iff.mpr e, codisjoint_iff.mpr (eq_of_le_of_rk_ge le_top ?_)⟩
  have k := rk_sup_add_rk_inf (x.l i s j) (y.l i s j)
  rw [e,rk_bot,add_zero,n.size.wet,m.size.wet,h.rate_pair n m c] at k
  rw [h.wet_rank,k]

omit m c

lemma base_l (i : Page t L) (s : Glass t) (j) :
    (x.l i s j).val = P.sp s.p s.a s.b (T.T i.w) (x.base i.w) ⊓ aperture T i s.p s.a s.b := by
  obtain ⟨y,m,c⟩ := n.peer
  have k := sup_inf_assoc_of_le (y.l i s j).val (n.back.window i s j)
  rw [← RankUnit.val_sup, (h.paired n m c ..).sup_eq_top,
    ((h.base_disjoint n m c i.pos.le ..).symm.mono_left (m.back.window ..)).eq_bot, sup_bot_eq] at k
  exact k.symm.trans (inf_comm ..)

omit n in
lemma wet_size {ρ} (sz : x.Size ρ) (i : Page t L) (s : Glass t) (j) :
    rk (x.l i s j).val = rk (P.sp s.p s.a s.b (T.T i.w) (x.g i).val) := by
  rw [RankUnit.rk_val,h.v.places.rk_sp (Set.mem_univ _),
    h.v.places.rk_sp (Set.mem_univ _),RankUnit.rk_val, sz.dry, sz.wet, mul_assoc]

lemma strict (i : Page t L) (s : Glass t) (j) :
    (x.l i s j).val = P.sp s.p s.a s.b (T.T i.w) (x.g i).val := by
  symm
  refine eq_of_le_of_rk_ge ?_ (h.wet_size n.size i s j).le
  rw [h.base_l n]
  exact le_inf (h.v.places.sp_mono (Set.mem_univ _) _ _ _ (n.back.slot i))
    (h.v.places.sp_mono (Set.mem_univ _) _ _ _ (x.g i).le)

lemma currents : x.Currents where
  larger s j {_ _ _} hb hc le := by
    rw [h.strict n,h.strict n]
    exact h.v.places.sp_mono (Set.mem_univ _) _ _ _ ((h.travels n).larger hb hc le)
  cross s j {_ w B C} hb hc cr := by
    rw [h.base_l n,h.base_l n]
    refine inf_le_inf le_rfl ?_
    unfold aperture
    rw [← h.wet_range, ← h.wet_range, ETape.evR,
      ← h.v.cross_ev cr (B.val.mass_pos.trans hb).le]
    exact Mor.range_seq_le ..
  away s j {q _ _ _} hu hw _ le := by
    rw [h.strict n,h.strict n]
    exact h.v.places.push_sp_le (Set.mem_univ _) _ _ _ ((h.travels n).rad q hu hw le)
  slide i p j {_ _ _ _} _ _ hac hbd := by
    rw [h.strict n,h.strict n]
    have := h.v.places.spec (Set.mem_univ p.val)
    exact ((P.spec p).slide_push_sp hac hbd _ _).trans_le inf_le_left

omit n

lemma pair_ink (c : x.Wet y) (i : Page t L) (p : t.good) (j a b) :
    IsCompl (x.ink p j i.box i.w a b) (y.ink p j i.box i.w a b) := by
  rcases le_or_gt b a with e|e
  · exact ⟨disjoint_iff.mpr (h.win_eq e (T.S ..) ..), codisjoint_iff.mpr (h.win_eq e (T.S ..) ..)⟩
  · exact h.wet c i p j e

lemma slide_local (u : x.Currents) (i : Page t L) (p : t.good) (j)
    {a b c d} (hac : a ≤ c) (hbd : b ≤ d) :
    ((P.place p).slide a b c d (T.T i.w).obj).push (x.localCut i p j a b)
      ≤ x.localCut i p j c d := by
  rcases le_or_gt d c with e|e
  · exact (h.win_eq e (T.T ..) ..).le
  rw [Letter.localCut,Letter.localCut,dite_eq_left e]
  split
  · exact u.slide _ _ _ _ _ hac hbd
  · rw [Mor.push_bot]; exact bot_le

lemma slide_ink (u : x.Currents) (i : Page t L) (p : t.good) (j)
    {a b c d} (hac : a ≤ c) (hbd : b ≤ d) :
    ((P.place p).slide a b c d (T.S i.box i.w).obj).push (x.ink p j i.box i.w a b)
      ≤ x.ink p j i.box i.w c d := by
  have e : T.evR p i.box i.w a b ≫ₐ _ = _ ≫ₐ T.evR p i.box i.w c d :=
    (P.place p).slide_nat a b c d (T.ev i.box i.w)
  apply reflect (h.wet_mono i p c d)
  rw [← Mor.seq_push, ← e,Mor.seq_push,x.wet_push h,x.wet_push h]
  exact h.slide_local u i p j hac hbd

lemma pure_ink (c : x.Wet y) (u : x.Currents) (v : y.Currents) (p : t.good) :
    (x.ink p).Pure .broad where
  away j {_ _ _ _ _ _} e hr hw le _ := h.wet_away c u v p j e hr hw le
  restrict j {B _ _ _ _} hb hc le _ := h.wet_pull c u v hb hc p j j _
    (h.v.res_evR _ le (B.val.mass_pos.trans hb).le ..)
    (fun k _ => k.larger _ j hb hc le)
  cross j {B _ _ _ _ _} hb hc cr := h.wet_pull c u v hb hc p j _ _
    (h.v.cross_ev cr (B.val.mass_pos.trans hb).le)
    (fun k _ => k.cross _ j hb hc cr)
  pre j {_ _ _ _ _} hb r s := pull_comp ((P.place p).slide_prefix_monic r s _)
    (h.pair_ink c ⟨_,_,hb⟩ ..) (h.pair_ink c ⟨_,_,hb⟩ ..)
    (h.slide_ink u ⟨_,_,hb⟩ p j le_rfl s) (h.slide_ink v ⟨_,_,hb⟩ p j le_rfl s)
  suf j {_ _ _ _ _} hb r _ := push_comp ((P.place p).slide_suffix_epic r _ _)
    (h.pair_ink c ⟨_,_,hb⟩ ..) (h.pair_ink c ⟨_,_,hb⟩ ..)
    (h.slide_ink u ⟨_,_,hb⟩ p j r le_rfl) (h.slide_ink v ⟨_,_,hb⟩ p j r le_rfl)

lemma for_ink (c : x.Wet y) (u : x.Currents) (v : y.Currents)
    (z : ∀ i s, (x.l i s 0).val = P.sp s.p s.a s.b (T.T i.w) (x.g i).val)
    (r : ∀ i s j, x.l i s (j+t.N) = x.l i s j) (p) :
    (x.ink p).For .broad x.glyph where
  toPure := h.pure_ink c u v p
  zero {B w a b} e _ := by
    rcases le_or_gt b a with l|l
    · exact h.win_eq l (T.S ..) ..
    apply (h.wet_mono ⟨B,w,e⟩ p a b).push_injective
    rw [h.push_sp,x.push,x.wet_push h, Letter.localCut,dite_eq_left l]
    exact z _ _
  periodic j {B w a b} e _ := by
    apply (h.wet_mono ⟨B,w,e⟩ p a b).push_injective
    rw [x.wet_push h,x.wet_push h,Letter.localCut, Letter.localCut]
    split
    · rw [r]
    · rfl

include n

lemma noble_ink (p) : (x.ink p).For .broad x.glyph := by
  obtain ⟨y,m,c⟩ := n.peer
  exact h.for_ink (h.paired n m c) (h.currents n) (h.currents m) (fun i s => h.strict n i s _)
    (fun i s j => RankUnit.ext (by rw [h.strict n,h.strict n])) p

lemma flat (p) : (x.ink p).Flat .broad := by
  intro j B w a b e _
  apply (h.wet_mono ⟨B,w,e⟩ p a b).push_injective
  rw [x.wet_push h,x.wet_push h,Letter.localCut,Letter.localCut]
  split
  · rw [h.strict n,h.strict n]
  · rfl

end Office

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
