module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Box
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.EchoTensor

/-!
# Grafting riding sleeves realizes tree-products
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]

section
variable {ι κ : Type}

def zip (p : Matrix ι (Fin 2) ℝ) (q : Matrix κ (Fin 2) ℝ) :
    Matrix (ι ⊕ κ) (Fin 2) ℝ :=
  Matrix.of (Sum.elim p q)

variable (p : Matrix ι (Fin 2) ℝ) (q : Matrix κ (Fin 2) ℝ)

lemma zip_wave (u : unitary M.Mat) (r x) :
    wave (zip p q) u r x = Sum.elim (wave p u r x) (wave q u r x) := by
  funext i; cases i <;> rfl

end

variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]
variable {a : Album S} {b : Calorimeter S} {X Y : C}
variable {l : Sleeve S X} {t : Sheet S Y} {g : Splice l t}
variable {p : l.Band} {q : Matrix t.slot (Fin 2) ℝ}

namespace Splice.Valid

set_option backward.isDefEq.respectTransparency.types false in
lemma error (h : g.Valid) (p : l.Band) (q) (x y) :
    g.trunk.error (zip p q) x y = l.error p x y +
      ∑ i, l.prob i * (g.branch i).error q x y := by
  simp only [Sleeve.error_echo]; exact h.echo ..

lemma labels (h : g.Valid) {s} {d : ∀ i, Fin (g.branch i).n → Triple} {e} (hs : l.Labels p s)
    (hd : ∀ i, (g.branch i).Labels q (d i))
    (he : ∀ i j, e (g.key i j) = s i + d i j) :
    g.trunk.Labels (zip p q) e := by
  intro k hk x
  obtain ⟨⟨i,j⟩,rfl⟩ := g.e.surjective k
  have mz := hk
  change g.trunk.F.mass (g.key i j) ≠ 0 at mz hk
  rw [mass, mul_ne_zero_iff] at mz
  change diag (e (g.key i j)) x = _
  rw [he, ← Stamp.read_eq, map_add, Stamp.read_eq, Stamp.read_eq, hs i mz.1, hd i j mz.2]
  simp only [M.sub_eval, LinearMap.sub_apply]
  let Z : M.Sq (l.s.slot ⊕ t.slot) := slotSq M (zip p q) x
  change _ = M.eval (g.trunk.slope (g.key i j)) Z - M.eval g.trunk.mean Z
  rw [h.slope hk, h.mean i]
  exact (add_sub_add_comm ..).symm

end Splice.Valid

variable {c : Card} {d : c.Ω → Card} {f : Fin l.n ≃ c.Ω}
variable {tok : a.Token l.s} {tok' : a.Token t}

def Splice.treeEquiv (g : Splice l t) (d : c.Ω → Card) (f : Fin l.n ≃ c.Ω)
    (k : ∀ i, Fin (g.branch i).n ≃ (d (f i)).Ω) :
    Fin g.trunk.n ≃ (c.tree d).Ω :=
  (g.e.symm.trans (Equiv.sigmaCongr f k)).trans toLex

variable {k : ∀ i, Fin (g.branch i).n ≃ (d (f i)).Ω}

set_option backward.isDefEq.respectTransparency.types false in
omit [Measured C] [LengthComplete C] [Abel N] [Measured N] [TensorMeasured C] [Booth S] in
lemma Splice.tree_apply (g : Splice l t) (d : c.Ω → Card) (f : Fin l.n ≃ c.Ω)
    (k : ∀ i, Fin (g.branch i).n ≃ (d (f i)).Ω) (i j) :
    g.treeEquiv d f k (g.key i j) = toLex ⟨f i, k i j⟩ := by
  rw [treeEquiv, Equiv.trans_apply, Equiv.trans_apply, key, Equiv.symm_apply_apply]
  rfl

lemma Draw.tree (hb : b.Valid) (h : Draw a b l p tok c f)
    (r : ∀ i, Draw a b (g.branch i) q tok' (d (f i)) (k i)) {u : a.Token g.trunk.s}
    (ride : a.rides u g.F ((c.tree d).t ∘ g.treeEquiv d f k) (c.tree d).w) :
    Draw a b g.trunk (zip p q) u (c.tree d) (g.treeEquiv d f k) := by
  have hg : g.Valid := ⟨h.valid, fun i => (r i).valid⟩
  obtain ⟨valid,heat⟩ := hb.splice hg
  refine ⟨valid,ride,?_,?_,?_,?_⟩
  · intro z
    obtain ⟨⟨i,j⟩,rfl⟩ := g.e.surjective z
    change g.trunk.prob (g.key i j) = (c.tree d).r (g.treeEquiv d f k (g.key i j))
    rw [g.prob, g.tree_apply, h.prob, (r i).prob]
    rfl
  · refine hg.labels h.labels (fun i => (r i).labels) ?_
    intro i j; rw [Function.comp_apply, g.tree_apply]; rfl
  · funext x y
    rw [hg.error, h.error]
    change _ = c.e x y + c.avg (fun i => (d i).e x y)
    rw [h.avg]
    congr 1; exact Finset.sum_congr rfl fun i _ => by rw [(r i).error]; rfl
  · intro v s x
    erw [zip_wave, heat]
    change _ ≤ s^4 * (c.v x + c.avg (fun i => (d i).v x))
    rw [h.avg, mul_add, Sleeve.expect, Finset.mul_sum]
    refine add_le_add (h.quota v s x) (Finset.sum_le_sum fun i _ => ?_)
    rw [mul_left_comm (s^4)]
    exact mul_le_mul_of_nonneg_left ((r i).quota v s x) (h.valid.prob_nn _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
