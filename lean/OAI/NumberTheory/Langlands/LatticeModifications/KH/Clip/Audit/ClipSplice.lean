module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Clip.Audit.ClipRay

/-!
# Ray splice
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH.Clip

open scoped Ac
open Filter
open scoped Topology

namespace Audit

open Supply PIT Pillar

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}
  {h : Holders p} {σ : Type} {O : Orchard σ}
variable (z : Audit s h O)

set_option backward.isDefEq.respectTransparency.types false in
theorem shelf_pair {a b c : O.Fee} (ha : O.Valid a) (hb : O.Valid b) (hc : O.Valid c)
    (le : c ≤ a ⊔ b) :
    z.purse.Light (z.V a ⊓ z.V b) (z.V c) := by
  let pair : Fin 2 → O.Fee := fun i => if i = 0 then a else b
  have t := (z.ready.valid.stock _ _ _ z.post).shelf.cover
    (by decide : 0 < 2) pair c (fun i => by
      dsimp only [pair]; split
      · exact z.tick ha
      · exact z.tick hb) (z.tick hc) (fun x => by
      rcases le_max_iff.mp (show c x ≤ max (a x) (b x) from le x) with h | h
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩)
  rw [show Finset.univ = insert (0 : Fin 2) {(1 : Fin 2)} by decide] at t
  simp only [Finset.inf_insert, Finset.inf_singleton] at t
  exact z.fromDrop t

private lemma bound {L : Type} [Lattice L] [Ranked L] [OrderTop L] (a b c : L) :
    gap ⊤ (a ⊔ b) ≤ gap ⊤ a + gap ⊤ b - gap ⊤ c + gap (a ⊓ b) c := by
  have h : rk ((a ⊓ b) ⊓ c) ≤ rk c := rk_mono inf_le_right
  simp only [gap, top_inf_eq]
  linarith [rk_sup_add_rk_inf a b]

theorem shelf_cover {a b c : O.Fee}
    (ha : O.Live (z.q.z z.A) a)
    (hb : O.Live (z.q.z z.A) b)
    (hc : O.Live (z.q.z z.A) c)
    (le : c ≤ a ⊔ b)
    (add : O.pay (z.q.z z.A) a + O.pay (z.q.z z.A) b = O.pay (z.q.z z.A) c) :
    z.purse.Light ⊤ (z.V a ⊔ z.V b) := by
  have f := z.shelf_pair ha.valid hb.valid hc.valid le
  have t := ((Tendsto.add (z.ready.pay z.post ha) (z.ready.pay z.post hb)).sub
    (z.ready.pay z.post hc)).add f
  rw [add, sub_self, add_zero] at t
  -- Two defeq purses.
  let mass (s) (i) := gap ⊤ (z.V s i) / z.purse.unit i
  change Tendsto (fun i => mass a i + mass b i - mass c i + _ / z.purse.unit i) _ _ at t
  simp only [mass, ← add_div, ← sub_div] at t
  exact Cash.light_of_bound t (.of_forall fun _ => bound ..)

variable {z} {g₁ g₂ g₃ : Paycheck.Award M} {f₁ f₂ f₃ : ℚ →+ O.Fee}
  {a : ℚ} {x : Qty} {d : ℝ} {R₁ R₂ R₃ : ℝ → ℝ}

theorem splice
    (c₁ : z.Ray g₁ f₁ a x d R₁)
    (c₂ : z.Ray g₂ f₂ a x d R₂)
    (c₃ : z.Ray g₃ f₃ a x d R₃)
    (add : R₁ + R₂ = R₃)
    {y w} (hy : XP.Live s.F a x y) (hw : XP.Live s.F a x w) (e : y < w)
    (fee : f₃ w ≤ f₁ w ⊔ f₂ w) :
    z.purse.Light ⊤ (z.wall g₁ y ((w - (y : ℝ))*d) ⊔ z.wall g₂ y ((w - (y : ℝ))*d)) := by
  have f := z.shelf_cover (c₁.live hw) (c₂.live hw) (c₃.live hw) fee (by
    rw [c₁.pay hw,c₂.pay hw,c₃.pay hw,← add, ← mul_add]
    simp only [Pi.add_apply, intervalIntegral.integral_add
      (c₁.cont.intervalIntegrable _ _) (c₂.cont.intervalIntegrable _ _)])
  exact f.trans ((c₁.cuts hy hw e).1.sup (c₂.cuts hy hw e).1)

end Audit
end OAI.NumberTheory.Langlands.LatticeModifications.KH.Clip
