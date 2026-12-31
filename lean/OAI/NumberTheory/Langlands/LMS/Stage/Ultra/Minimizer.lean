module

public import OAI.NumberTheory.Langlands.LMS.Stage.Ultra.Site
public import OAI.NumberTheory.Langlands.LMS.Stage.StageCost
import OAI.NumberTheory.Langlands.BT.Limit

/-!
# Stage minimizers transfer if they have strong limits
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Stage.Ultra
open EN Filter Topology

variable {I : Type} {u : Ultrafilter I}
  {C : I → Ac.{0}} [∀ i, Tensor (C i)] [∀ i, Rows (C i)]
  {D : Ac.{0}} [Tensor D] [Rows D] {V : Type} {n : V → ℝ}
  {R : Row.Limit u C D} {Ss : ∀ i, Stage (C i) n} {T : Stage D n}
  (L : Ultra R Ss T) {A : Row D} {a} {ha : R.Rep a A}

private lemma add_finite {xs : I → EReal} {x} {ys : I → ℝ} {y}
    (hx : Tendsto xs u (𝓝 x)) (hy : Tendsto ys u (𝓝 y)) :
    Tendsto (fun i => xs i + ↑(ys i)) u (𝓝 (x + ↑y)) :=
  (EReal.continuousAt_add (p := (x, ↑y))
    (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))).tendsto.comp
    (hx.prodMk_nhds (EReal.tendsto_coe.mpr hy))

variable [JTheory.{0}] {r : RefSpec V} {zs : ∀ i, (Ss i).Refs r (a i)} {z : T.Refs r A}
    (hz : ∀ j, ((L.site (r.site j)).row ha).Rep (fun i => zs i j) (z j))
include hz

private lemma obj_limit {xs x} (hx : (L.gen.row ha).Strong xs x) {b}
    (hb : Tendsto (fun i => (Ss i).ht.h (xs i)) u (𝓝 b)) :
    Tendsto (fun i => obj ((Ss i).cost r (zs i)) (xs i)) u
      (𝓝 (b - ↑(∑ j, r.w j * T.J _ x (z j)) + ↑(dist x 0 ^ 2 / 2 : ℝ))) := by
  simp_rw [obj, cost_eq, sub_eq_add_neg, ← EReal.coe_neg]
  refine add_finite (add_finite hb (tendsto_finsetSum _ ?_).neg)
    (((hx.rep.strong_iff.mp hx).pow 2).div_const _)
  exact fun j _ => (L.tendsto_J _ hx (hz j)).const_mul _


lemma minimizer_of_strong [HaveHeight.{0,0}] (hr : r.Valid n) {x}
    (hx : (L.gen.row ha).Strong (fun i => (Ss i).minimizer r (zs i)) x) :
    x = T.minimizer r z := by
  obtain ⟨b, hb, hle⟩ := L.h_support hx.rep
  obtain ⟨ys, hy, hd⟩ := L.get_d ha (T.minimizer r z)
  apply (T.isHN hr z).unique
  have e := le_of_tendsto_of_tendsto' (obj_limit L hz hx hb)
    (obj_limit L hz hy hd.neg) (fun i => ((Ss i).isHN hr _).min _)
  rw [obj, cost_eq]
  exact (add_le_add (add_le_add hle le_rfl) le_rfl).trans e

end OAI.NumberTheory.Langlands.LMS.Stage.Ultra
