module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Deck.Deal
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Trim
public import OAI.NumberTheory.Langlands.FundamentalCurve.StrongMask

/-!
# Building a deck from mask data
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Ctx Emb

variable {R : Arith} {x y : Ctx R.Bundle}

open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable {D : Deck t} {ι : Type}

structure Reservoir (t : VTape R G) where
  v : t.Valid
  δ : ℝ
  pos : 0 < δ
  z : Ctx R.Bundle
  zn : z.Neutral
  zm : mass z = t.k.mult⁻¹
  m (w) : Mask t w
  ok {w} : 0 < w → (m w).StrongLaws (δ/4)

namespace Reservoir
variable (p : Reservoir t)

abbrev aux (w : ℝ) := Ctx.leaf (p.m w).aux
abbrev base (w : ℝ) := (p.aux w).pair (t.leaf w)
abbrev cell (w : ℝ) := (p.base w).pair p.z

open Trim

def plain (w : ℝ) : Band → (p.base w).space.Cut
  | none => ⊥
  | some (a,b) =>
    if b - p.δ/2 ≤ w then (p.m w).keep a (stop p.δ a b) else ⊥

@[instance_reducible]
def deck : Deck t where
  cell := p.cell
  leg w := (inr ..).trans (inl ..)
  space {w} hw := by
    have hr : mass (p.aux w) = 1 := (p.ok hw).rank
    rw [cell, base, mass_pair, mass_pair, hr, Scatter.mass_leaf p.v hw.le, p.zm, one_mul,
      mul_comm _ w, mul_assoc, mul_inv_cancel₀ p.v.mult_pos.ne', mul_one]
  ker w b := cyl[inl (p.base w) p.z] (p.plain w b)
  void _ := insertA_bot _ _

lemma neutral_base {w} (hw : 0 < w) : (p.base w).Neutral :=
  Neutral.pair (fun _ ↦ (p.ok hw).neutral) (p.v.neutral_leaf hw.le)

lemma clear : p.deck.Clear where
  neutral hw := (p.neutral_base hw).pair p.zn
  clear {w} hw b := by
    have hn := p.neutral_base hw
    apply p.v.clear_insert _ (hn.pair p.zn)
    have bot : (p.base w).space.Clear ⊥ :=
      (R.exists_sub_nGen_iff hn.space.inN _).mp ⟨⊥, R.nGen.sub_bot⟩
    rcases b with _|⟨a,b⟩
    · exact bot
    · rw [plain]
      split
      · exact (p.ok hw).clear ..
      · exact bot

variable {w a b : ℝ}

lemma nest (hw : 0 < w) {s t : ℝ} (l : a ≤ s) (_g : s ≤ t) (u : t ≤ b) :
    p.deck.ker w (some (a,b)) ≤ p.deck.ker w (some (s,t)) := by
  apply insertA_mono
  rw [plain, plain]
  by_cases hi : b - p.δ/2 ≤ w
  · rw [ite_eq_left hi, ite_eq_left ((sub_le_sub_right u _).trans hi)]
    rcases le_total s (t-p.δ/2) with h|h
    · rw [show stop p.δ s t = _ from max_eq_right h]
      have k : t-p.δ/2 ≤ stop p.δ a b := (sub_le_sub_right u _).trans (le_max_right a _)
      rw [← (p.ok hw).keep_split l (h.trans k), ← (p.ok hw).keep_split h k]
      exact inf_le_right.trans inf_le_left
    · rw [show stop p.δ s t = _ from max_eq_left h, (p.ok hw).keep_self]
      exact le_top
  · rw [ite_eq_right hi]
    exact bot_le

lemma kernel (h : b - p.δ/2 ≤ w) :
    p.deck.ker w (some (a,b)) =
      cyl[inl (p.base w) p.z] ((p.m w).keep a (stop p.δ a b)) := by
  change cyl[_] (p.plain _ _) = _
  rw [plain, ite_eq_left h]

variable (B : R.Bundle)

private def place (w) :=
  (Iso.assoc (.leaf B) (p.aux w) (t.leaf w)).emb.trans
    ((Emb.refl _).pair (inl (p.base w) p.z))

private lemma box (q : MaskJob B) (h : q.hi - p.δ/2 ≤ w) :
    cyl[p.place B w] ((p.m w).rule B q.target q.lo (stop p.δ q.lo q.hi)) =
      q.target.boxPlus (p.deck.ker w (some (q.lo,q.hi))) := by
  rw [place, insertA_trans, insertA_iso, Iso.cohGen_assoc, Mask.rule,
    (IsoA.hom_epic _).push_pull, p.kernel h]
  have plus (y : Ctx R.Bundle) (Y : y.space.Cut) :
      q.target.boxPlus Y = cyl[inl (.leaf B) y] q.target ⊔ cyl[inr (.leaf B) y] Y := by
    rw [insertA_inl, insertA_inr]; rfl
  rw [plus (p.base w), plus, insertA_sup, ← insertA_trans, ← insertA_trans, ← insertA_trans]
  rfl

private lemma cons (X : B.Cut) (q : MaskJob B) (J : List (MaskJob B)) :
    (p.m w).locus B X (q::J) =
      (p.m w).locus B X J ⊓ (p.m w).rule B q.target q.lo q.hi := by
  apply eq_of_forall_le_iff
  intro Y
  simp [Mask.locus]; tauto

private lemma locus (X : B.Cut) (J : List (MaskJob B))
    (h : ∀ q ∈ J, q.hi - p.δ/2 ≤ w) :
    cyl[p.place B w] ((p.m w).locus B X (J.map (job p.δ))) =
      p.deck.den w B X J := by
  induction J with
  | nil =>
    simp only [List.map_nil, Mask.locus, List.not_mem_nil, iInf_false, iInf_top,
      inf_top_eq, Mask.sample, ← insertA_trans]
    have e : ((inl (.leaf B) (p.aux w)).pair (Emb.refl (t.leaf w))).trans (p.place B w) =
        (Emb.refl _).pair (p.deck.leg w) :=
      Emb.ext (by rintro (_|_) <;> rfl)
    rw [e]; rfl
  | cons q J ih =>
    rw [List.forall_mem_cons] at h
    rw [List.map_cons, p.cons, insertA_inf, ih h.2, job]
    dsimp only
    rw [p.box _ _ h.1]
    rfl

lemma den (X : B.Cut) (J : List (MaskJob B))
    (h : ∀ q ∈ J, q.hi - p.δ/2 ≤ w) :
    rk (p.deck.den w B X J) =
      rk ((p.m w).locus B X (J.map (job p.δ))) / t.k.mult := by
  have e : (Emb.refl (.leaf B)).pair (inl (p.base w) p.z) =
      (inl ..).trans (Iso.assoc ..).emb := Emb.ext (by rintro (_|_) <;> rfl)
  rw [← p.locus _ _ _ h, place, insertA_trans, e, insertA_trans,
    rk_insert_iso, insertA_inl, Sb.rk_tRight_sub, rk_insert_iso,
    show len R.G _ = _ from p.zm, div_eq_mul_inv]

end Reservoir
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
