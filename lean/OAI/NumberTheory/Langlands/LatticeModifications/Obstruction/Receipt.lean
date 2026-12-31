module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Block.Fare
public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Grade
public import OAI.NumberTheory.Langlands.WidthTransport

/-!
# Grading a displacement payment
-/

@[expose] public section

noncomputable section

open OAI.CategoryTheory.Langlands

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Block

open scoped Ac
variable {C D M : Ac.{0}} [Tensor C] [Tensor D]
    [Abel C] [Abel D] [Abel M] [Measured D] [LengthComplete D]
    {W : Backstage C M} {f : TFun C D}
variable {I : Type} [Fintype I] [TensorExact C]
    {R : ℝ} {d d' : I → M → ℝ}
variable {X Y : Block W f I}

/-- Pay displacement by revealing. Here F is the current reference,
G the revealed one, Q an oriented width probe. -/
def Receipt (X : Block W f I) (d d' : I → M → ℝ) (R : ℝ)
    (F Q G : Score (Sb X.out)) (a err : ℝ) : Prop :=
  ∀ T : Score (Sb X.out), T.L2 →
    earn (X.price d' R) F T - a * T.npair Q - best (X.price d R) G ≤ err

lemma receipt_wire (e : X.Wire Y (.refl I))
    (h : X.Fair d R) (h' : X.Fair d' R)
    {F Q G} (hg : G.Bounded) {a err}
    (k : Y.Receipt d d' R (e.out.score F) (e.out.score Q) (e.out.score G) a err) :
    X.Receipt d d' R F Q G a err := by
  intro T ht
  rw [h.best_eq e (g := d) (fun _ => rfl) hg rfl, ← e.out.rankHom.npair_mapScore (by simp) T Q]
  exact le_trans (sub_le_sub (sub_le_sub
    ((h'.raw_wire e (g := d') (fun _ => rfl)).earn_le (by simp) ht.l1 F) le_rfl) le_rfl)
    (k _ (ht.mapScore _))

variable {H : Type} [Fintype H]
open Finset

lemma receipt_grade {Z : H → Block W f I}
    (h : (sum Z).Fair d R) (hz : ∀ j, (Z j).Fair d R)
    (h' : (sum Z).Fair d' R) (hz' : ∀ j, (Z j).Fair d' R)
    {F : Score (Sb (bipro fun j => (Z j).out))} (hf : F.Bounded)
    (o : LinearOrder H) {x} (hx : Antitone x)
    {a : ℝ} {err : H → ℝ}
    (k : ∀ j, (Z j).Fare d d' R (F.head o j) (a * x j) (err j)) :
    (sum Z).Receipt d d' R F (Score.charge _ x) (Score.direct (F.head o)) a
      (∑ j, bipro.share (fun j => (Z j).out) j * err j) := by
  intro (T : Score (Sb (bipro _))) ht
  have mov := (h'.price_splits hz').grade h'.priceReg
    (fun j => (hz' j).priceReg) hf.l2 ht o
  obtain ⟨c,_,hc⟩ := hf.exists_inRange
  have stay := (h.price_splits hz).best_direct h.priceReg
    (fun j => (hz j).priceReg) (fun j => hc.head o j)
  refine (sub_le_sub (sub_le_sub mov le_rfl) stay).trans ?_
  erw [Score.npair_charge_eq ht o hx,mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_le_sum (fun j _ => ?_)
  apply le_trans _ (mul_le_mul_of_nonneg_left (k j _ (ht.head o j)) (bipro.share_nonneg _ _))
  rw [← Score.share_mul_headMean T o, Score.headMean]
  exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Block

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction
open scoped Ac
variable {C D M : Ac.{0}} [Tensor C] [Tensor D]
    [Abel C] [Abel D] [Abel M] [Measured D] [LengthComplete D]
    {W : Backstage C M} {f : TFun C D}
variable {I : Type} [Fintype I] [TensorExact C]
    {R : ℝ} {d d' : I → M → ℝ}
variable [TensorMeasured D]

abbrev Cell.send (c : Cell f) {X : D} (F : Score (Sb X)) :=
  (pre c.stage.out X).mapScore F

namespace Block

variable {H : Type} [Fintype H]

abbrev feed (X : Block W f I) (c : Cell f) := X.pad c.stage

abbrev shares (X : H → Block W f I) :=
  bipro.share fun j => (X j).out

omit [Abel C] [Abel M] [LengthComplete D] [Fintype I] [TensorExact C] in
lemma shares_feed (X : H → Block W f I) (c : Cell f) :
    shares (fun j => (X j).feed c) = shares X := by
  funext j
  unfold shares bipro.share
  rw [(len D).apply_bipro,(len D).apply_bipro]
  have w (j) : len D ((X j).feed c).out = len D c.stage.out * len D (X j).out :=
    len_tObj ..
  simp only [w, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ c.pos.ne'

/-- Receipt after padding. -/
abbrev Note (X : Block W f I) (c : Cell f) (d d' : I → M → ℝ) (R : ℝ)
    (F Q G : Score (Sb X.out)) (a err : ℝ) :=
  (X.feed c).Receipt d d' R (c.send F) (c.send Q) (c.send G) a err

lemma note_wire {X Y : Block W f I} {c : Cell f}
    (e : X.Wire Y (.refl I)) (h : X.Fair d R) (h' : X.Fair d' R)
    {F Q G} (hg : G.Bounded) {a err}
    (k : Y.Note c d d' R (e.out.score F) (e.out.score Q) (e.out.score G) a err) :
    X.Note c d d' R F Q G a err := by
  apply receipt_wire (e.pad h.good (.refl _)) (h.pad _) (h'.pad _) (hg.mapScore _)
  erw [pre_nat (.refl _) e.out F, pre_nat (.refl _) e.out Q, pre_nat (.refl _) e.out G]
  exact k

lemma note_grade {Z : H → Block W f I}
    (h : (sum Z).Fair d R) (hz : ∀ j, (Z j).Fair d R)
    (h' : (sum Z).Fair d' R) (hz' : ∀ j, (Z j).Fair d' R)
    {F : Score (Sb (bipro fun j => (Z j).out))} (hf : F.Bounded)
    (o : LinearOrder H) {x} (hx : Antitone x)
    {a : ℝ} {err : H → ℝ} (c : Cell f)
    (k : ∀ j, ((Z j).feed c).Fare d d' R (c.send (F.head o j)) (a * x j) (err j)) :
    (sum Z).Note c d d' R F (Score.charge _ x) (Score.direct (F.head o)) a
      (∑ j, shares Z j * err j) := by
  let e := distrib Z h.good c.stage
  let t := tLeft_scales c.stage.out

  have b : (Score.direct (F.head o)).Bounded := by
    obtain ⟨_,_,r⟩ := hf.exists_inRange
    exact ((Score.inRange_direct _).mpr (r.head o)).bounded
  apply receipt_wire e (h.pad _) (h'.pad _) (b.mapScore _)
  have move (G) : e.out.score (c.send G) = t.biproScore G :=
    (t.biproScore_eq G).symm
  have step : t.biproScore (Score.direct (F.head o)) =
      Score.direct ((t.biproScore F).head o) := by
    rw [t.biproScore_direct]
    rw [funext (t.head_biproScore F o)]
  erw [move,move,move,t.biproScore_charge,step,← shares_feed Z c]
  apply receipt_grade ((h.pad _).move e (fun _ => rfl)) (fun j => (hz j).pad _)
    ((h'.pad _).move e (fun _ => rfl)) (fun j => (hz' j).pad _)
    (hf.mapScore (t.biproRankHom _)) o hx
  intro j
  erw [t.head_biproScore F o j]
  exact k j

end Block
end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction
