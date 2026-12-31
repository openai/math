module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Balance
import Mathlib.Tactic.LinearCombination

/-!
# Shift coupling

Compare states on two scales, each moving with its own fence.
They agree after translating by the same vector, i.e., each by a
fixed multiple of its respective p (these p points agree up to Near).
This weaker coupling, rather than sameness of states, can be
initialized directly on the low erasures and passed through
grading and the second large bias.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

variable {T S : Tube} {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]

theorem Near.pair {x y x' y' : Pt T} (h : Near x x') (k : Near y y') (hx : Bd x) (hy : Bd y) :
    x ⬝ y = x' ⬝ y' :=
  (h.pr hy).trans (k.pr' (h.symm.bd hx))

structure Shift (F : Fence T I) (G : Fence T J) (d : ℕ) (x y : Pt T) : Prop where
  left : F.Sat x
  right : G.Sat y
  eqn : Near (x + d • F.p) (y + d • G.p)

namespace Shift

variable {F : Fence T I} {G : Fence T J} {d : ℕ} {x y r q : Pt T}

theorem add (h : Shift F G d x y) (hr : F.Sat r) (hq : G.Sat q) (he : Near r q) :
    Shift F G d (x+r) (y+q) where
  left := h.left.add hr
  right := h.right.add hq
  eqn := (h.left.translate_add hr d).trans
    ((h.eqn.add he).trans (h.right.translate_add hq d).symm)

theorem aggregate {u v : L → Pt T} (h : ∀ i, Shift F G 1 (u i) (v i))
    (hp : F.Sat F.p) (hp' : G.Sat G.p) :
    Shift F G (Fintype.card L) (bary u) (bary v) where
  left := Fence.sat_bary (fun i => (h i).left)
  right := Fence.sat_bary (fun i => (h i).right)
  eqn := by
    rw [← mul_one (Fintype.card L)]
    exact (Fence.translate_bary (fun i => (h i).left) hp 1).symm.trans
      ((near_bary (fun i => (h i).eqn)).trans (Fence.translate_bary (fun i => (h i).right) hp' 1))

variable {F' : Fence S I} {G' : Fence S J} {g : Beam T S}

theorem map (h : Shift F G d x y) (hf : F.Copy g F') (hg : G.Copy g G') :
    Shift F' G' d (g x) (g y) where
  left := h.left.map hf
  right := h.right.map hg
  eqn := (h.left.translate_map hf d).symm.trans ((h.eqn.map g).trans (h.right.translate_map hg d))

theorem pair (h : Shift F G d x y) (hr : F.Sat r) (hq : G.Sat q)
    (hp : Near F.p G.p) (he : Near r q) :
    x ⬝ r = y ⬝ q := by
  have k := h.eqn.pair he (h.left.bd.add (F.bd.smul d)) hr.bd
  rw [h.left.translated_pr hr, h.right.translated_pr hq, smul_pr, smul_pr,
    hp.pair he F.bd hr.bd] at k
  exact add_right_cancel k

private theorem preserve (h : Shift F G d x y) (hr : F.Sat r)
    (he : Near r q) (hf : F.Copy g F')
    (pres : g x ⬝ g r = x ⬝ r)
    {q' : Pt S} (he' : Near (g r) q') :
    g (y + d • G.p) ⬝ q' = (y + d • G.p) ⬝ q := by
  have out := h.eqn.pair he (h.left.bd.add (F.bd.smul d)) hr.bd
  have step := (h.left.translate_map hf d).symm.trans (h.eqn.map g)
  rw [← out, ← step.pair he' ((h.left.bd.map g).add (F'.bd.smul d)) (hr.bd.map g),
    (h.left.map hf).translated_pr (hr.map hf), h.left.translated_pr hr, pres,
    smul_pr, smul_pr, pr_comm F'.p, hr.map_eq hf, pr_comm r]

/-- Dominance on left-fence tests after the second bias.

* Initial shift couples left and right, with near biases r and q.
* The beam copies the left fence; the right side need only have
  a loss inequality at destination, as used in `Beam.conserve`.
* Pairing preservation is known on the left between initial
  state and bias.

Conclusion compares pairings on any saturated test on the left
at destination. -/
theorem dominates (h : Shift F G d x y) (hr : F.Sat r) (hq : G.Sat q)
    (hp : Near F.p G.p) (he : Near r q) (hf : F.Copy g F')
    (pres : g x ⬝ g r = x ⬝ r)
    {p' back' q' : Pt S} (pg : Near (g G.p) p') (bg : Near (g G.back) back') (qg : Near (g q) q')
    {a k : ℕ} (bias : d * k < a)
    (loss : let z := y + a • q; g z ⬝ p' + g z ⬝ back' ≤ k * (g z ⬝ q' - z ⬝ q))
    {w : Pt S} (hw : F'.Sat w) :
    g (y + a • q) ⬝ w ≤ (g x + a • g r) ⬝ w := by
  have hp' := hf.p.symm.trans ((hp.map g).trans pg)
  have he' := (he.map g).trans qg
  obtain ⟨_, _, cons⟩ := g.conserve h.right hq pg bg qg a d k bias rfl
    (h.preserve hr he hf pres he') loss
  have u := h.left.map hf
  have v := (hr.map hf).smul a
  have step := (h.left.translate_map hf d).symm.trans (h.eqn.map g)
  have eql : Near (g (y + a • q) + d • F'.p) ((g x + a • g r) + d • F'.p) :=
    ((Near.rfl.add (hp'.smul d)).trans cons).trans
      ((u.translate_add v d).trans (step.add (he'.smul a))).symm
  have hi := add_pr (g (y + a • q)) (d • F'.p) w
  rwa [eql.pr hw.bd, (u.add v).translated_pr hw, add_le_add_iff_right] at hi

end Shift

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
