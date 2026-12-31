module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Texture
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sort
import OAI.NumberTheory.Langlands.GaloisReciprocity.Split.SplitOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Drawing coupled panes

Select a coupled tuple of frame inputs witnessing a lower bound on
the pressure payoff, and simultaneously witnessing near conservation
of all tests in a menu. Finite calculation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

variable {J : Type} {L : Mill} {A B : Alphabet} {D : Drum A} {s : Side}
  (T : Texture L D s J) (C : Climate L.S) (r : Roster)
  (P : Palette D s J)

/-- Choice of row, pane in each mode, and color. -/
structure Draw where
  row : r.row
  pane : J → (T.pix (r.band row)).pane
  color : P.colors

instance : Nonempty (Draw T r P) :=
  ⟨⟨Classical.ofNonempty, Classical.ofNonempty, Classical.ofNonempty⟩⟩

namespace Draw

variable {T r P} (d : Draw T r P)

abbrev shape (j : J) := (T.pix (r.band d.row)).shape (d.pane j)

abbrev slot (j : J) := L.F.slot (d.shape j)

abbrev whereAt (j : J) := L.F.reduce (d.shape j)

abbrev port (j : J) := T.read (r.band d.row) j (d.pane j)

structure Good : Prop where
  rank (j : J) : (d.slot j).rank = 1
  code (j : J) : D.Code P.panel s j (P.recode d.color) (d.port j) P.error

def tag (j : J) : L.S.Flag A := T.tag C (r.band d.row) j (d.pane j)

def value [Fintype J] (z : L.F.board.Flag A) : ℝ :=
  ∑ j : J, pairing ((d.whereAt j).flag z) ((d.slot j).play (d.tag C j))

end Draw

namespace Probe

def spread (p : Probe L.S B) (v : L.F.board.Flag B) (X : Shape L.K) : ℝ :=
  |p.score ((L.F.reduce X).flag v) - (L.F.slot X).rank * p.score v|

lemma spread_nonneg (p : Probe L.S B) (v : L.F.board.Flag B) (X : Shape L.K) :
    0 ≤ p.spread v X := abs_nonneg _

end Probe

namespace Texture

open Finset
open scoped BigOperators

abbrev pane (i : r.row) := (T.pix (r.band i)).pane

abbrev paneWt (i : r.row) : T.pane r i → ℝ := (T.pix (r.band i)).wt

abbrev paneShape (i : r.row) : T.pane r i → Shape L.K := (T.pix (r.band i)).shape

variable [Fintype J] [Nonempty J]

/-- Payoff in one pane. -/
def prize (p : Port A B) (v : L.F.board.Flag B) (i : r.row) (j : J) (a : T.pane r i) : ℝ :=
  let X := T.paneShape r i a
  pairing ((L.F.reduce X).flag v)
    ((L.F.slot X).play (L.S.run p (T.tag C (r.band i) j a)))

lemma board_eq (h : L.F.SlotLaw) (p : Port A B) (v : L.F.board.Flag B) :
    (T.recipe C r).board p v =
      𝔼 i, ∑ j, ∑ a, T.paneWt r i a * T.prize C r p v i j a := by
  change (𝔼 u : r.row × J,
    pairing ((L.slot s (r.band u.1)).run p (T.flag C (r.band u.1) u.2))
      ((L.F.reduce ((r.band u.1).shape L.D s)).flag v)) = _
  rw [← univ_product_univ, expect_product]
  refine expect_congr rfl fun i _ => ?_
  rw [← Fintype.card_mul_expect, mul_expect]
  refine expect_congr rfl fun j _ => ?_
  rw [flag,Rack.run_scale,← Score2.dilate_eq,pairing_dilate _ _ (Nat.cast_nonneg _),
    Nat.card_eq_fintype_card,pairing_comm,Score2.pairing_eq,((T.pix _).split h).pair_eq]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [Pixel.proj_reduce _ h, Beam.flag_run, Pixel.proj_paint _ h]
  simp only [prize, Screen.play_run, Score2.pairing_eq]

private lemma part_apart {K : Sky} {X : Shape K} (p : Pixel X)
    {a b : p.pane} (h : a ≠ b) : (p.shape a).Apart (p.shape b) := by
  filter_upwards [p.partition.mask a, p.partition.ae] with z ha he
  by_cases hz : (p.shape a).thick z = 0
  · exact .inl hz
  right
  rw [← ha hz] at he
  classical
  have hp := sum_le_sum_of_subset_of_nonneg (subset_univ {a,b})
    (f := fun i => (p.shape i).thick z) (fun i _ _ => (p.shape i).thick.nonneg_apply z)
  rw [← he,sum_pair h] at hp
  exact le_antisymm (by linarith) ((p.shape b).thick.nonneg_apply z)

variable {T r C P}
  (h : L.Works) (g : (T.recipe C r).Good) (hb : ∀ i, (r.band i).Good)

include g in
private lemma pane_apart : Pairwise fun a b : Σ i, T.pane r i =>
    (T.paneShape r a.1 a.2).Apart (T.paneShape r b.1 b.2) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ hab
  by_cases e : i = j
  · subst j; exact part_apart _ (by rintro rfl; exact hab rfl)
  have hij : Disjoint (r.band i).times (r.band j).times := g.disj e
  filter_upwards [(T.pix _).partition.mask a,(T.pix _).partition.mask b,
    Band.apart hij L.D s s] with z ha hb ht
  by_contra! h
  exact ht.elim (fun t => h.1 ((ha h.1).trans t)) (fun t => h.2 ((hb h.2).trans t))

include h g hb

private lemma pane_sort [SortInput] (p : Probe L.S B) {k : ℝ} (hk : 0 ≤ k)
    (ht : p.test.InRange (-k) k)
    {v : L.F.board.Flag B} (hv : v.Bounded) {δ : ℝ}
    (hc : (L.F.cost s).pay v ≤ ↑(δ * (T.recipe C r).mass : ℝ)) :
    𝔼 i, ∑ a, T.paneWt r i a * p.spread v (T.paneShape r i a) ≤ k * δ := by
  have f := h.sound.toSlotLaw
  have hm (i : r.row) : (r.band i).m = r.m := g.mass i
  have mp : 0 < r.m := (hm (Classical.ofNonempty)).symm ▸ (hb Classical.ofNonempty).mp
  apply le_of_mul_le_mul_left _ (mul_pos (Nat.cast_pos.mpr (Fintype.card_pos (α := r.row))) mp)
  let X := fun a : Σ i, T.pane r i => T.paneShape r a.1 a.2
  have main : ∑ a, (X a).mass * p.spread v (X a) ≤ 2*k*(δ * (T.recipe C r).mass) :=
    p.sorted (f.charges_reduce s X (fun a => (T.pix _).partition.side _) (pane_apart g))
      (f.cost_total _) (fun i => f.rk_reduce _) hk
      (fun i => (X i).mass_nonneg) (fun i => f.mod_reduce _) ht hv hc
  refine le_trans ?_ (main.trans ?_)
  · rw [mul_comm _ r.m, mul_assoc,Fintype.card_mul_expect,mul_sum,Fintype.sum_sigma]
    refine le_of_eq (sum_congr rfl fun i _ => ?_)
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [← mul_assoc,paneWt,Pixel.wt,Shape.weights,h.law.mass (hb i),hm i,
      mul_div_cancel₀ _ mp.ne']
  · change 2*k*(δ * (Fintype.card r.groups * r.m)) ≤ _
    rw [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
    exact le_of_eq (by ring)

theorem draw [SortInput] (cal : ∀ i, P.Calibrates T (r.band i))
    (q : Port A B) {I : Type} [Fintype I] (p : I → Probe L.S B)
    {k : ℝ} (hk : 0 ≤ k) (ht : ∀ t, (p t).test.InRange (-k) k)
    {z : L.F.board.Flag A} (hz : z.Bounded) {δ : ℝ}
    (hc : (L.F.cost s).pay z ≤ ↑(δ * (T.recipe C r).mass : ℝ)) :
    let v := L.F.board.run q z
    let floor := (T.recipe C r).board (.refl A) z - Nat.card J * (Nat.card I * (k * (k * δ)))
    ∃ d : Draw T r P, d.Good ∧ floor ≤ d.value C z ∧
      ∀ j t, k * (p t).spread v (d.shape j) ≤ d.value C z - floor := by
  intro v floor
  let loss i a := ∑ t, k * (p t).spread v (T.paneShape r i a)
  have loss0 i a : 0 ≤ loss i a :=
    sum_nonneg fun _ _ => mul_nonneg hk (Probe.spread_nonneg ..)
  let score i j a := T.prize C r (.refl A) z i j a - loss i a
  have hav : floor ≤ 𝔼 i, ∑ j, ∑ a, T.paneWt r i a * score i j a := by
    have e (i) : ∑ a, T.paneWt r i a * loss i a =
        ∑ t, k * ∑ a, T.paneWt r i a * (p t).spread v (T.paneShape r i a) := by
      simp only [loss,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun t _ => sum_congr rfl fun a _ => mul_left_comm _ _ _
    unfold floor
    simp only [score,mul_sub,sum_sub_distrib,expect_sub_distrib]
    rw [board_eq _ _ _ h.sound.toSlotLaw]
    refine sub_le_sub le_rfl ?_
    simp only [e,sum_const,card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
    rw [← mul_expect,expect_sum_comm]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
    refine sum_le_sum fun t _ => ?_
    rw [← mul_expect]
    apply mul_le_mul_of_nonneg_left _ hk
    exact pane_sort h g hb (p t) hk (ht t) (L.F.board.run_bounded q hz)
      ((L.F.cost s).pay_run q z ▸ hc)
  obtain ⟨i,_,hi⟩ := exists_le_of_le_expect univ_nonempty hav
  obtain ⟨_,σ,hσ,call⟩ := cal i
  obtain ⟨y,a,hy,ha,hs⟩ := h.law.coupled (hb i) s _
    (T.pix _).partition σ (score i) hσ
  obtain ⟨c,cc⟩ := call y a hy (fun j => (ha j).2)
  let d : Draw T r P := ⟨i,a,c⟩
  have hd : ∑ j, loss i (a j) ≤ d.value C z - floor := by
    rw [le_sub_comm]
    exact hi.trans (by simpa only [score,sum_sub_distrib,prize,Rack.run_refl] using! hs)
  refine ⟨d, ⟨fun j => (h.sound.slot_rank _).mpr (ha j).1, cc⟩,
    sub_nonneg.mp ((sum_nonneg fun _ _ => loss0 _ _).trans hd), fun j t => ?_⟩
  refine le_trans ?_ ((single_le_sum (fun _ _ => loss0 _ _) (mem_univ j)).trans hd)
  exact single_le_sum (fun _ _ => mul_nonneg hk (Probe.spread_nonneg ..)) (mem_univ t)

end Texture
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
