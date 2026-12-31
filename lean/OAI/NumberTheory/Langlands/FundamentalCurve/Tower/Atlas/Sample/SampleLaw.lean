module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Removal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TangentAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI

import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ChamberShort
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.TangentBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.RawPP.Length.LengthVal
import OAI.NumberTheory.Langlands.RankPP.Transport
import OAI.NumberTheory.Langlands.ObsBasic
import OAI.NumberTheory.Langlands.BaseAmbient

/-! The three readings. After residue we have a meet-rank bound
valid in all three. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.Sample

open WinRead ArithmeticIntersections Arith Filter
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

structure Trial (χ : L.CompactPt) (s : Sample L) : Prop where
  nonneg : 0 ≤ s.d
  bot {X} : s.sp (⊥ : L.unary.pred X) = ⊥
  top {X} : s.sp (⊤ : L.unary.pred X) = ⊤
  inc {X Y} (f : Mor X Y) {p q} :
    L.unary.map f p ≤ q → s.map f (s.sp p) ≤ s.sp q
  rank {X} (x : L.unary.pred X) : rk (s.sp x) = s.d * rk x
  cyl {X} (x : L.unary.pred X) (Y) :
    s.sp (L.unary.ten.cyl Y x) = s.ten.cyl Y (s.sp x)
  rk_cyl {X} (x : s.pred X) (Y) : rk (s.ten.cyl Y x) = rk x * L.unary.mass Y
  tight {X} (x y : L.unary.pred X) :
    s.d * dist (χ.residue x) (χ.residue y) ≤ dist (s.sp x) (s.sp y)

variable {X Y : B.R.N}

namespace Trial
variable {χ : L.CompactPt} {s : Sample L} (h : Trial χ s)
include h

def obs : Obs L.unary.toRankPP s.toRankPP where
  sp := s.sp
  sp_bot := h.bot
  sp_top := h.top
  inc := h.inc
  scale := s.d
  nonneg := h.nonneg
  len := h.rank

lemma mono : Monotone (s.sp (X := X)) := h.obs.mono

lemma iso (e : IsoA X Y) (x) :
    s.sp (L.unary.map e.hom x) = s.map e.hom (s.sp x) :=
  h.obs.sp_map_iso _ _

lemma lcyl (x : L.unary.pred X) (Y) :
    s.sp (L.unary.ten.lcyl Y x) = s.ten.lcyl Y (s.sp x) := by
  rw [TensorPP.lcyl, h.iso, h.cyl]; rfl

lemma rk_lcyl (x : s.pred X) (Y) :
    rk (s.ten.lcyl Y x) = rk x * L.unary.mass Y := by
  rw [TensorPP.lcyl,s.rk_map_hom,h.rk_cyl]

end Trial

variable [B.Valid] [T.Valid] [SecondCountableTopology T.K] [HaveCompactRead]

lemma trial_before (χ : L.CompactPt) : Trial χ (.before L) where
  nonneg := zero_le_one
  bot := rfl
  top := rfl
  inc _ := id
  rank _ := (one_mul _).symm
  cyl _ _ := rfl
  rk_cyl x y := L.unary.rk_cyl y x
  tight x y := (one_mul _).le.trans ((L.compactCalendar.tangent χ).dist_le x y)

lemma trial_residue (χ : L.CompactPt) : Trial χ (.residue χ) where
  nonneg := zero_le_one
  bot := (L.compactCalendar.tangent χ).obs.sp_bot
  top := (L.compactCalendar.tangent χ).obs.sp_top
  inc := (L.compactCalendar.tangent χ).obs.inc
  rank := (L.compactCalendar.tangent χ).obs.len
  cyl x y := (L.compactCalendar.tangent χ).cyl y x
  rk_cyl x y := L.unary.rk_cyl y x
  tight _ _ := (one_mul _).le

section
variable [TangentAPI] [HaveCanSpec]

lemma eval_tight (v : Option Nat.Primes) (e : (B.compact v).Eval)
    (x y : L.unary.pred X) {d : ℝ} (hd : 0 ≤ d) :
    let r := L.compactPt v e
    d * dist (r.residue x) (r.residue y) ≤
      dist ((L.evalRead v e d).sp x) ((L.evalRead v e d).sp y) := by
  dsimp only
  rcases eq_or_lt_of_le hd with h|h
  · rw [← h,zero_mul]; exact dist_nonneg
  let sum : PPTerm L.unary.pred X := .sup (.var x) (.var y)
  let meet : PPTerm L.unary.pred X := .inf (.var x) (.var y)
  have t := @Level.evalRead_tangent B (by infer_instance) T _ L _ _ v e
  rw [← le_div_iff₀' h,dist_eq_rdist, rdist_eq]
  refine le_of_tendsto ((t.term_rk sum id).sub (t.term_rk meet id)) ?_
  filter_upwards [Ioc_mem_nhdsGT h] with a ha
  rw [← sub_div]
  refine le_trans ?_ (chamber_dist_mono _ _ _ x y ha.2)
  rw [dist_eq_rdist,rdist_eq]
  exact le_rfl

lemma At.trial {χ : L.CompactPt} {s : Sample L} (h : s.At χ) : Trial χ s := by
  rcases h with rfl|rfl|⟨v,e,d,hχ,hd,rfl⟩
  · exact trial_before χ
  · exact trial_residue χ
  · rw [← hχ]
    have g := (@Level.evalRead_tangent B (by infer_instance) T _ L _ _ v e).good d
    exact ⟨hd,g.sp_bot,g.sp_top,g.inc,
      fun x => (g.rk_sp x).trans (congrArg (· * _) (max_eq_left hd)),
      fun x y => g.sp_cyl y x, fun x y => g.rk_cyl y x, fun x y => eval_tight v e x y hd⟩

end

namespace Trial

variable {χ : L.CompactPt} {s : Sample L} (h : Trial χ s)
include h

lemma meet (x y : L.unary.pred X) :
    rk (s.sp x ⊓ s.sp y) ≤ s.d * rk (χ.residue x ⊓ χ.residue y) := by
  have l := h.tight x y
  rw [dist_eq_rdist,rdist_eq,dist_eq_rdist,rdist_eq] at l
  have e := rk_sup_add_rk_inf (s.sp x) (s.sp y)
  rw [h.rank,h.rank] at e
  have e' := rk_sup_add_rk_inf (χ.residue x) (χ.residue y)
  rw [(L.compactCalendar.tangent χ).rank, (L.compactCalendar.tangent χ).rank] at e'
  linarith only [l,e,congrArg (s.d * ·) e']

lemma ker (r : L.unary.pred (bip X Y)) :
    rk (s.ker (s.sp r)) ≤ s.d * rk (L.unary.ker (χ.residue r)) := by
  let x := L.unary.map (bip.inl : Mor X (bip X Y)) ⊤
  have e : s.sp x = s.map bip.inl ⊤ :=
    (h.obs.sp_map_of_split _ _ (bip.inl_fst X Y) _).trans (congrArg _ h.top)
  have t := L.compactCalendar.tangent χ
  have e' : χ.residue x = L.unary.map bip.inl ⊤ :=
    (t.obs.sp_map_of_split _ _ (bip.inl_fst X Y) _).trans (congrArg _ t.obs.sp_top)
  have m := h.meet x r
  rw [e,e',← s.map_pre,← L.unary.map_pre] at m
  simp only [RankPP.rk_eq,RawPP.Length.map_inl] at m
  exact m

lemma mulVal (r : L.unary.pred (bip X Y)) :
    rk (s.mulVal (s.sp r)) ≤ s.d * rk (L.unary.mulVal (χ.residue r)) := by
  let x := L.unary.map (bip.inr : Mor Y (bip X Y)) ⊤
  have e : s.sp x = s.map bip.inr ⊤ :=
    (h.obs.sp_map_of_split _ _ (bip.inr_snd X Y) _).trans (congrArg _ h.top)
  have t := L.compactCalendar.tangent χ
  have e' : χ.residue x = L.unary.map bip.inr ⊤ :=
    (t.obs.sp_map_of_split _ _ (bip.inr_snd X Y) _).trans (congrArg _ t.obs.sp_top)
  have m := h.meet x r
  rw [e,e',← s.map_pre,← L.unary.map_pre] at m
  simp only [RankPP.rk_eq,RawPP.Length.map_inr] at m
  exact m

lemma rectangle0 (x : L.unary.pred X) (y : L.unary.pred Y) :
    s.sp (L.unary.ten.cyl Y x ⊓ L.unary.ten.lcyl X y) =
      s.ten.cyl Y (s.sp x) ⊓ s.ten.lcyl X (s.sp y) := by
  rw [← h.cyl,← h.lcyl]
  apply eq_of_le_of_rk_ge
  · exact h.obs.sp_inf_le ..
  rw [h.rank]
  apply (h.meet _ _).trans
  have t := trial_residue χ
  have e : χ.residue (L.unary.ten.cyl Y x) = L.unary.ten.cyl Y (χ.residue x) := t.cyl x Y
  have e' : χ.residue (L.unary.ten.lcyl X y) = L.unary.ten.lcyl X (χ.residue y) := t.lcyl y X
  rw [e,e']
  have k := L.compactCalendar.tangent χ
  rw [← TensorPP.rect,← TensorPP.rect,L.unary.rk_rect,L.unary.rk_rect,k.rank,k.rank]

lemma rectangle (x : L.unary.pred X) {a b : L.unary.pred Y} (le : a ≤ b) :
    s.sp ((L.unary.ten.cyl Y x ⊓ L.unary.ten.lcyl X b) ⊔ L.unary.ten.lcyl X a) =
      (s.ten.cyl Y (s.sp x) ⊓ s.ten.lcyl X (s.sp b)) ⊔ s.ten.lcyl X (s.sp a) := by
  rw [← h.rectangle0,← h.lcyl]
  symm
  apply eq_of_le_of_rk_ge (h.obs.le_sp_sup ..)
  let u := L.unary.ten.cyl Y x ⊓ L.unary.ten.lcyl X b
  let v := L.unary.ten.lcyl X a
  change rk (s.sp (u ⊔ v)) ≤ rk (s.sp u ⊔ s.sp v)
  have e : s.sp u ⊓ s.sp v = s.sp (u ⊓ v) := by
    dsimp [u,v]
    rw [h.rectangle0,h.lcyl,inf_assoc,
      inf_eq_right.mpr (s.ten.lcyl_mono X (h.mono le)),inf_assoc,
      inf_eq_right.mpr (L.unary.ten.lcyl_mono X le),h.rectangle0]
  have k := rk_sup_add_rk_inf (s.sp u) (s.sp v)
  rw [e,h.rank,h.rank,h.rank] at k
  rw [h.rank]
  linarith only [k,congrArg (s.d * ·) (rk_sup_add_rk_inf u v)]

end Trial
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.Sample
