module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Sheen
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Calendar.Heat
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holders.Samples

/-!
# Detecting from a toll

Compare at two levels (fees differing by an additive constant).
The inverse image V of the high-priced product coupon is sought
to lie in the context high-priced coupon X. After a large scalar,
V goes into X and into the inverse image W of the low coupon.
A horizontal cost lower bound means X∩W lies in the context low coupon Y;
and V entering Y after the scalar exactly says it lies in X.
Every containment reports a gap; everything takes place after wrapping.

Here "high" means high cut, i.e., the lower fee.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open scoped Ac

namespace TestGap
variable {g : Mirror.Gear}
variable {X Y Z : g.N}

abbrev wrdefect (E : g.N) (A : g.c.Cut X) (D : g.c.Cut Z)
    (k : Mor (X ⊗ₒ E) (Z ⊗ₒ E)) : ℝ :=
  gap (g.c.comap k (g.c.wr D E)) (g.c.wr A E)

private lemma cross (U V W : g.c.Cut X) :
    gap (U ⊓ W) V ≤ gap U V - gap U W + gap V W := by
  have le := gap_mono_left (inf_le_right (a := U) (b := V)) W
  rw [g.c.gap_def, inf_assoc] at le
  rw [g.c.gap_def, g.c.gap_def U V, g.c.gap_def U W, inf_assoc, inf_comm W V]
  linarith only [le]

private lemma chase (U V W S : g.c.Cut X) (t : ℝ) :
    gap S U ≤ (gap U V - gap U W) +
      (gap V W + gap ⊤ ((tau t _).pull U) +
        gap S ((tau t _).pull W) + gap ((tau t _).pull V) U) := by
  let p := (tau t (g.c.ev.obj X)).pull
  have cost : gap S (p (U ⊓ W)) ≤ gap ⊤ (p U) + gap S (p W) := by
    have eq : p (U ⊓ W) = p U ⊓ p W := Mor.pull_inf ..
    rw [eq]
    nth_rw 1 [← top_inf_eq S]
    exact g.c.gap_inf ..
  have meet : gap (p (U ⊓ W)) (p V) ≤ _ :=
    (Mor.gap_pull ..).trans (cross U V W)
  apply (gap_triangle S (p V) U).trans
  have lo : gap S (p V) ≤ _ :=
    (gap_triangle ..).trans (add_le_add cost meet)
  change _ ≤ _ + (_ + gap (p V) U)
  linarith only [lo]

lemma chase_wr (E : g.N) (he : g.c.rank E = 1) (t : ℝ)
    (A B : g.c.Cut X) (D F : g.c.Cut Z)
    (k : Mor (X ⊗ₒ E) (Z ⊗ₒ E))
    (u : (tau t _).pull (g.c.wr A E) = g.c.wr ((tau t _).pull A) E)
    (v : (tau t _).pull (g.c.wr B E) = g.c.wr ((tau t _).pull B) E)
    (w : (tau t _).pull (g.c.wr F E) = g.c.wr ((tau t _).pull F) E) :
    wrdefect E A D k ≤
      (gap A B - g.c.cost (g.c.wr A E) k (g.c.wr F E)) +
      (g.c.cost (g.c.wr B E) k (g.c.wr F E) +
        gap ((tau t _).push ⊤) A + gap ((tau t _).push D) F + gap ((tau t _).pull B) A) := by
  apply (chase (g := g) (g.c.wr A E) (g.c.wr B E)
    (g.c.comap k (g.c.wr F E)) _ t).trans
  have commute : (tau t _).pull (g.c.comap k (g.c.wr F E)) =
      g.c.comap k (g.c.wr ((tau t _).pull F) E) := by
    unfold Palet.comap
    rw [← Mor.seq_pull, tau_nat, Mor.seq_pull, w]
  rw [u, v, commute, ← g.c.wr_top]
  rw [Palet.cost_gap_comap, Palet.cost_gap_comap,
    g.c.gap_wr, g.c.gap_wr, g.c.gap_wr, he, mul_one, mul_one, mul_one, Mor.gap_gc, Mor.gap_gc]
  apply add_le_add le_rfl
  apply add_le_add _ le_rfl
  apply add_le_add le_rfl
  apply (g.c.gap_comap ..).trans
  rw [Palet.gap_wr, he, mul_one]

lemma shortage (E : g.N) (he : g.c.rank E = 1)
    (A : g.c.Cut X) (D : g.c.Cut Z)
    (k : Mor (X ⊗ₒ E) (Z ⊗ₒ E)) :
    gap ⊤ A - g.c.cost (g.c.wr ⊤ E) k (g.c.wr D E) ≤ wrdefect E A D k := by
  rw [Palet.cost_gap_comap, sub_le_iff_le_add', wrdefect]
  apply le_trans _ (gap_triangle ..)
  rw [Palet.gap_wr, he, mul_one]

end TestGap

open Filter PIT Supply
open scoped Ac Topology
open Pillar (Orchard Annual Cash addC Button)

variable {I : Type} {M : Machine I} {p : Lamps M} {σ : Type}

namespace Period
variable {s : Station I} {h : Holders p} {O : Orchard σ} {q : Period s h O}
variable {A B C : I → Tokens} {x : Qty} {m : I → Marker}

abbrev hole (q : Period s h O) (A B C : I → Tokens) (a c : O.Fee)
    (x : Button M B) (i : I) : ℝ :=
  TestGap.wrdefect (g := h.gears i) (x i).carrier (q.price A a i) (q.price C c i)
    (Palet.plug (x i).val (Calendar.link M A B C i))

private lemma dmax {c : Cash s.U} {a b : I → ℝ} {x r : ℝ}
    (h : c.pays a x) (k : c.min (x-r) b) : c.max r (fun i => a i - b i) := by
  rw [c.max_iff, c.exch_sub, c.pays_iff.mp h, sub_le_comm, ← s.U.std_sub]
  exact c.min_iff.mp k


namespace Palette
variable (P : Palette q)
include P

open Budget

variable {a b : O.Fee} {x : Button M B}

lemma horizon (ha : O.Valid a) :
    ∃ w : ℝ, 0 < w ∧ a ≤ addC (0 : O.Fee) w := by
  obtain ⟨w, _, le⟩ := P.loose.sound.bounded ha.mem
  exact ⟨max 1 w, one_pos.trans_le (le_max_left ..), fun i =>
    (le i).trans ((le_max_right ..).trans (le_add_of_nonneg_left le_rfl))⟩

lemma strip (st : Steady s A) (ha : O.Valid a) {w} (hw : 0 ≤ w) :
    (q.coin A).pays (q.calendar.delta 0 A a (addC a w)) (w * O.gross (q.z A)) := by
  have d := P.bid st.toPlainPage
  exact d.pays_limit P.setup (P.charge st ha hw)
    (d.reads_delta ha (ha.shift P.loose.sound hw) (fun _ => le_add_of_nonneg_right hw))

lemma exposure (j : q.Joint A B C) (st : Steady s A) (ha : O.Valid a) (hb : O.Valid b)
    {w ε} (hw : 0 < w) (le : a ≤ addC (0 : O.Fee) w)
    (rk : q.calendar.Rank x)
    (ca : q.calendar.Carried 0 A 0 B C b x)
    (min : (q.coin A).min (w * O.gross (q.z A) - ε)
      (q.calendar.toll 0 A 0 B C x a (addC (a+b) w))) :
    (q.coin A).max ε (q.hole A B C a (a+b) x) := by
  have hi := ca _ (ha.shift P.loose.sound hw.le)
  rw [show addC a w + b = addC (a+b) w from funext fun _ => add_right_comm ..] at hi
  have lo := P.kill j.left .zero ha hw.le le
  simp only [price_zero] at lo
  apply maxTick (dmax (P.strip st ha hw.le) min)
    (tinyAdd (tinyAdd (tinyAdd hi lo) ((P.par j).pays <| P.kill j.product (ha.add hb)
      ((ha.add hb).shift P.loose.sound hw.le) hw.le le_rfl)) (P.pull j.left ha hw.le))
  filter_upwards [rk] with i r
  let E : Battery M := fun i => (x i).carrier
  exact TestGap.chase_wr (g := h.gears i) (E i) r (q.shift w i)
    (q.price A a i) (q.price A (addC a w) i)
    (q.price C (a+b) i) (q.price C (addC (a+b) w) i)
    (Palet.plug (x i).val (Calendar.link M A B C i))
    (congrFun (Holders.pull_wr (q.price A a) (w/q.W) E) i)
    (congrFun (Holders.pull_wr (q.price A (addC a w)) (w/q.W) E) i)
    (congrFun (Holders.pull_wr (q.price C (addC (a+b) w)) (w/q.W) E) i)

lemma no_loss (j : q.Joint A B C) (st : Steady s A) (ha : O.Valid a) (hb : O.Valid b)
    (rk : q.calendar.Rank x)
    (ca : q.calendar.Carried 0 A 0 B C b x)
    (fo : q.calendar.Fortune 0 A 0 B C a b x) :
    (q.coin A).pays (q.hole A B C a (a+b) x) 0 := by
  obtain ⟨w, hw, le⟩ := P.horizon ha
  exact both (minNonneg (.of_forall fun _ => gap_nonneg ..))
    (P.exposure j st ha hb hw le rk ca (by rw [sub_zero]; exact fo _ hw))

lemma repayment (page : PlainPage s B) (hb : O.Valid b) (rk : q.calendar.Rank x)
    (k : ∀ A C, q.Joint A B C → Steady s A →
      q.calendar.Carried 0 A 0 B C b x ∧
      ∀ a, O.Valid a → q.calendar.Fortune 0 A 0 B C a b x) :
    q.Repaid B b x := by
  constructor
  · refine ⟨P.setup.button rk, ?_⟩
    intro l A C m v u r
    cases l
    have j := P.joint v page u r
    obtain ⟨ca, fo⟩ := k A C j (post_steady v)
    exact (P.pledged v).clears P.setup (P.bid j.left) (P.bid j.product)
      ca (fun _ ha => fo _ ha.valid)
  · intro l A C m v u r a ha hc
    cases l
    have j := P.joint v page u r
    obtain ⟨ca, fo⟩ := k A C j (post_steady v)
    let E : Battery M := fun i => (x i).carrier
    exact (P.pledged v).bridge P.setup (((P.display u hc).wr E).comap
      (fun i => Palet.plug (x i).val (Calendar.link M A B C i)))
      ((P.display v ha).wr E)
      (P.no_loss j (post_steady v) ha hb rk ca (fo a ha))

end Palette
end Period

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
