module
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Instruments
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts

/-!
# Revealing a cost

Cut operations in a gear display exactly in a live lamp year.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open Filter PIT
open scoped Ac

namespace Live

variable {B : Bench} {p : Lamp B} {s : Holder p}
  (k : Live s) {X Y Z : B.N}
include k

lemma finmeet {J : Type*} (a : Finset J) (f : J → s.c.Cut X) :
    s.showCut (a.inf f) = a.inf (fun j => s.showCut (f j)) := by
  classical
  induction a using Finset.induction_on with
  | empty => rw [Finset.inf_empty, Finset.inf_empty, k.top]
  | @insert i a hi ih =>
    rw [Finset.inf_insert, Finset.inf_insert, k.inf (k.sal _) (k.sal _), ih]

lemma cost (P Q : s.c.Cut X) :
    p.factor * gap (s.showCut P) (s.showCut Q) = gap P Q / s.width := by
  rw [gap, ← k.inf (k.sal _) (k.sal _), mul_sub, gap, sub_div]
  exact congrArg₂ (· - ·) (k.length (k.sal P)) (k.length (k.sal (P ⊓ Q)))

lemma score (P : s.c.Cut X) :
    p.factor * len p.C (s.showCut P).quot = gap ⊤ P / s.width := by
  rw [← k.cost, k.top, gap, top_inf_eq]
  congr 1
  apply eq_sub_of_add_eq'
  exact ((len p.C).sb_add_quot _).trans ((len p.C).sb_top _).symm

lemma pull_framed (P : s.c.Cut Y) (f : Mor X Y) (E : B.N) (a : Mor Z (X ⊗ₒ E)) :
    s.showCut (s.c.comap a (s.c.wr (s.c.comap f P) E)) =
      (p.eval.map (a ≫ₐ f ▷ₐ E)).pull (p.wr (s.showCut P) E) := by
  rw [Palet.comap_wr, k.comap _ (k.sal _), k.comap _ (k.sal _),
    k.wr _ (k.sal _), AF.map_seq, Mor.seq_pull]

end Live

variable {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L}
  {U : UFrame I} {W : ℝ} {X : Cord (desk U h W)}

lemma show_slice (X : Cord (desk U h W)) (w : 0 < W) {i} (k : Live (h i)) :
    (h i).showCut (X.slice W i) = (L i).deep _ := by
  have e : (desk U h W).scale i * W = (h i).width :=
    div_mul_cancel₀ _ w.ne'
  rw [Cord.slice, Cord.delay, e, k.push _ (k.sal _), k.alpha]
  change (Mor.push _ ((h i).showCut ⊤)) = _
  rw [k.top, Mor.push_top]
  rfl

lemma scale_price {x u W r : ℝ} :
    x / ((r / W) * u) = W * ((x / r) / u) := by
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

lemma Instruments.loss (j : Instruments U h W) (P Q : X.Cut) :
    X.loss P Q =
      W • Bud.lot U (fun i => ((L i).factor *
        gap ((h i).showCut (P i)) ((h i).showCut (Q i))) / X.unit i) := by
  rw [← Bud.lot_smul]
  apply Bud.lot_congr
  filter_upwards [j.live] with i k
  rw [k.cost]
  exact scale_price

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
