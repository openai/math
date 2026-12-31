module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo.Hall
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo.Fill
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts

/-! # Hall ticket without context -/

set_option backward.isDefEq.lazyProjDelta false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo

open CategoryTheory.Langlands
open Palet Gadget
open scoped Ac

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
variable [TauDepth C] [SemTensor C] [ProfileTensor C]
variable (G : Gadget N C) {X Y Z : N}

private theorem cast_unit (A : G.c.Cut (tUnit N ⊗ₒ X)) (S : G.c.Cut Y) :
    batch G (tLUnit Y).hom A S = G.rect S (G.c.map (tLUnit X).hom A) := by
  have e : castAlong (tLUnit Y).hom X =
      (tBraid ..).hom ≫ₐ Y ◁ₐ (tLUnit X).hom := by
    unfold castAlong plug
    strings
  rw [batch,e, Palet.map_seq,(G.braid A S).eq,map_rect,map_aid]

private theorem unit_gap (A : G.c.Cut (tUnit N ⊗ₒ X)) :
    gap ⊤ A = gap ⊤ (G.c.map (tLUnit X).hom A) := by
  simp only [gap,top_inf_eq]
  change G.c.size _ - G.c.size A = G.c.size _ - G.c.size _
  rw [map_size_iso _ (tLUnit X).hom_isIso, size_top,size_top,G.c.isRank.tensor,
    G.c.unit_rank,one_mul]


private theorem unit_trap {D H} (q : Mor D (Y ⊗ₒ H)) (B : G.c.Cut Y) :
    gap ⊤ (blocked G B (tLUnit Y).hom q) =
      gap ⊤ (G.c.comap q (G.c.wr B H)) := by
  have e : plug q (tLUnit Y).hom = (tLUnit D).hom ≫ₐ q := by unfold plug; strings
  rw [blocked, e, ← G.gap_gc, Palet.map_seq,map_top _ (tLUnit D).hom_isIso, G.gap_gc]

variable {I : Type} {d : Desk I}
open Filter

private def one (d : Desk I) : Cord d := ⟨fun _ => tUnit _,fun _ => 1⟩

variable {P : Cord d} {q : GatePulse P} {S : P.Cut} {s : ℝ}

private theorem unit_price (D : Cord d) (p) :
    price (one d * D) p = price D p :=
  Bud.lot_congr (.of_forall fun i => show _ / (_ * (1 * D.unit i)) = _ by rw [one_mul])

theorem Single.solo (h : Single q S s) (B : P.Cut) :
    ∃ E : Cord d, Tariff.Battery E ∧ ∃ A,
      E.loss ⊤ A + s⁻¹ • (P*E).loss (P.rect E S A) (P.frame E B) ≤
        q.D.loss ⊤ (q.D.pre _ q.val (P.frame q.E B)) := by
  let f : (one d * P).Arr P := fun _ => (tLUnit _).hom
  obtain ⟨E,hE,U,-,hU⟩ := h.ticket (one d) P (.of_forall fun _ => zero_lt_one)
    (.of_forall fun _ => (one_mul _).symm) f ⊤ B

  let A : E.Cut := fun i => (d.c i).map (tLUnit _).hom (U i)
  have e : castBox _ _ _ _ f U S = P.rect E S A := funext fun i => cast_unit (d.g i) ..
  have t (D) : (one d).frame D ⊤ = ⊤ := funext fun i => (d.g i).rect_top_top
  rw [e,t,t] at hU
  have a : (one d * E).loss ⊤ U = E.loss ⊤ A :=
    (unit_price E _).trans (same_price _ (.of_forall fun i => unit_gap (d.g i) _))
  rw [a] at hU
  exact ⟨E,hE,A,hU.trans_eq ((unit_price q.D _).trans
    (same_price _ (.of_forall fun i => unit_trap (d.g i) ..)))⟩


variable [Rich P] {b : ℝ}

private theorem matchday {M : P.Cut} (hb : 0 < b) (hs : 0 < s)
    (h : d.bill (s*b) <
      P.loss S (M ⊔ P.delay (b+b) S) - P.loss S (M ⊔ P.delay b S))
    (E : Cord d) (hE : Tariff.Battery E) (A : E.Cut) :
    d.bill b ≤ E.loss ⊤ A +
      s⁻¹ • (P*E).loss (P.rect E S A) (P.frame E (M ⊔ P.delay b S)) := by
  have h' : d.bill (s*b) < price P (fun i =>
      gap (S i) (M i ⊔ (d.g i).postpone (d.scale i * (b+b)) (S i)) -
      gap (S i) (M i ⊔ (d.g i).postpone (d.scale i * b) (S i))) :=
    h.trans_eq (price_sub P ..)
  unfold Cord.loss Desk.price
  rw [←Bud.lot_smul,←Bud.lot_add]
  apply Bud.lot_mono
  filter_upwards [Bud.tiny_lt h', (clear P).pos, up P, (clear P).deep b, hE.one,hE.rank]
    with i hi sc pu deep eu er
  change s*b < _ at hi
  rw [mul_add,lt_div_iff₀ (mul_pos sc pu),
    show s*b*(d.scale i * P.unit i) = s*P.unit i * (d.scale i * b) by ring] at hi
  have paid := filled (d.g i) (S i) (M i) (mul_pos sc hb) deep
    (mul_pos hs pu).le hi.le (A i)
  rw [er,mul_one] at paid
  change b ≤ gap ⊤ (A i) / _ + _ * (_ / (_ * (P.unit i * E.unit i)))
  rw [eu,mul_one,mul_one]
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right paid (mul_pos sc pu).le) (inv_pos.mpr hs).le))
  exact le_of_eq (by field_simp; ring)

theorem Single.ripens [Rich q.D] [Rich q.E] (good : Single q S s)
    (hb : 0 < b) (hs : 0 < s) (m : Patch P)
    (h : let u := post P S
         d.bill (s*b) < toll u (m ⊔ lag (b+b) u) - toll u (m ⊔ lag b u)) :
    (reach q.D _ q.val hs (base good.toPowered (up P) hs)).pre (wall q.E m) ≤ lag b ⊤ := by
  let q' := reach q.D _ q.val hs (base good.toPowered (up P) hs)
  let j := m ⊔ lag b (post P S)
  have bound : d.bill b ≤ toll ⊤ (q'.pre (wall q.E j)) := by
    obtain ⟨M,rfl⟩ := present P m
    obtain ⟨E,hE,A,t⟩ := good.solo (M ⊔ P.delay b S)
    exact (matchday hb hs h E hE A).trans t
  have low : lag b ⊤ ≤ q'.pre (wall q.E j) := by
    have e : q'.push ⊤ ≤ wall q.E (post P S) := post_mono _ good.fits
    apply (q'.gc ..).mp
    rw [Reach.comm]
    refine (lag_le e).trans ?_
    rw [←wall_lag]
    exact wall_le _ le_sup_right
  apply (q'.pre_le (wall_le _ (show m ≤ j from le_sup_left))).trans
  rw [←zero_toll]
  refine (positive ..).antisymm' ?_
  rw [step low,band (pure_weighs (up _) (battery good.battery)) hb.le, mul_one,sub_nonpos]
  exact bound


/-- Layer interlacing; a single layer suffices because we can budget
the spectator from the zero layer with no derivative loss. -/
theorem layer (hb : 0 ≤ b) (m u : Patch P) :
    (toll ⊤ (m ⊔ lag (b+b) ⊤) - toll ⊤ (m ⊔ lag b ⊤)) -
      toll ⊤ (u ⊔ lag b ⊤) ≤
      toll u (m ⊔ lag (b+b) u) - toll u (m ⊔ lag b u) := by
  have e (a : Patch P) :
      toll a (m ⊔ lag (b+b) a) - toll a (m ⊔ lag b a) =
        toll (lag b a) (m ⊔ lag (b+b) a) := by
    have k := split_sup a (lag b a) (m ⊔ lag (b+b) a)
    rw [sup_eq_left.mpr (swallow ..),sup_left_comm,
      sup_eq_left.mpr (lag_anti hb (by simpa) a)] at k
    rw [k,add_sub_cancel_left]
  rw [e,e,sub_le_iff_le_add', lag_add hb hb,lag_add hb hb]
  let v : Patch P := lag b ⊤
  calc
    toll v (m ⊔ lag b v) ≤ _ := tri v (lag b (u ⊔ v)) _
    _ ≤ _ := add_le_add (by
      rw [show v = lag b ⊤ from rfl, cutback]
      exact upper_toll (lag_gc.le_u_l _) _) (by
      rw [lag_gc.l_sup]
      calc
        _ ≤ toll (lag b u ⊔ (m ⊔ lag b v)) (m ⊔ lag b v) :=
          lower_toll (sup_le_sup le_rfl le_sup_right) _
        _ ≤ _ := by
          rw [via_sup]
          exact upper_toll (sup_le_sup le_rfl (lag_le (lag_le le_top))) _)

end OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo
