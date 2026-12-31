module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Duty.Royal.Spray
import OAI.NumberTheory.Langlands.LatticeModifications.Pane.Ray

/-! # Glow generation -/

@[expose] public section

noncomputable section
open Filter Topology
open OAI.NumberTheory.Langlands.LatticeModifications.Pane
open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold.Duty

variable {C : Ac} [Abel C] [Tau C] [Measured C]
  {B : FB C} {X : C}
  {S A : Type*} [GeneralizedBooleanAlgebra A]

private lemma carve {H : Type*} [AddCommMonoid H] {f : A → H}
    (add : Mask.Add f) {c d : A} (le : d ≤ c) : f (c \ d) + f d = f c := by
  rw [← add.add disjoint_sdiff_self_right.symm, sdiff_sup_cancel le]

private lemma deficit {μ : A → ℝ} (add : Mask.Add μ) {Ω c u v : A}
    (hc : c ≤ Ω) (hu : u ≤ c) (hv : v ≤ Ω \ c) :
    μ (c \ u) + μ ((Ω \ c) \ v) = μ (Ω \ (u ⊔ v)) := by
  have full := carve add (sup_le (hu.trans hc) (hv.trans sdiff_le))
  rw [add.add (disjoint_sdiff_self_right.mono hu hv)] at full
  linarith [carve add hc, carve add hu, carve add hv]

omit [Tau C] in
private lemma gap_add (G H : Sb X) : gap (G ⊔ H) G ≤ rk H := by
  rw [gap_eq, sup_assoc, sup_comm H, ← sup_assoc, sup_idem]
  have pos := rk_mono (bot_le (a := G ⊓ H))
  rw [Sb.rk_bot] at pos
  linarith [rk_sup_add_rk_inf G H]

private lemma two {M P : BL B} {w : ℝ} {β : A → Mor (win w M.model) X}
    (add : Mask.Add β) {Ω c u v : A}
    (hc : c ≤ Ω) (hu : u ≤ c) (hv : v ≤ Ω \ c)
    {H : Sb X} (all : splash (β Ω) P ≤ H)
    (left : splash (β (c \ u)) P ≤ H) (right : splash (β ((Ω \ c) \ v)) P ≤ H)
    (paid : splash (β u) P ≤ H ∨ splash (β v) P ≤ H) :
    splash (β c) P ≤ H := by
  rcases paid with l|r
  · rw [← carve add hu]
    exact add_image_le left l
  · have first : splash (β (Ω \ c)) P ≤ H := by
      rw [← carve add hv]
      exact add_image_le right r
    rw [show β c = β Ω - β (Ω \ c) from by rw [← carve add hc]; abel]
    exact sub_image_le all first

variable [LengthComplete C] {D : Duty S A (BL B)} {g : S → ℝ} {p : Film A B}
  {μ : A → ℝ} {b : Pane.Law} {R Ω : A} {a w : ℝ} {β : A → Mor (win w p.M.model) X} {G : Sb X}
  (law : D.Law) (h : D.Royal 0 p.M p.L μ b) (ha : b.ok a) (hw : 0 ≤ w)
  (co : Contrib R (p.cut a w) β)

include h law ha hw co

lemma Royal.glow (ap : 0 < a) (step : D.Glow Ω a μ b g)
    (diag : (β Ω).range ≤ G)
    (paid : ∀ c ≤ Ω, splash (β c) (D.pay g) ≤ G) :
    ∀ c ≤ Ω, (β c).range ≤ G := by
  intro c hc
  let t := w * b.B a
  suffices ∀ ε > 0, gap (β c).range G ≤ ε * t by
    rw [← gap_eq_zero]
    have lim : Tendsto (fun ε ↦ ε*t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa using (show Tendsto (fun ε ↦ ε) (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).mul
        (tendsto_const_nhds (x := t))
    exact le_antisymm (ge_of_tendsto lim (eventually_mem_nhdsWithin.mono this)) (gap_nonneg ..)
  intro ε he
  obtain ⟨u,hu,v,hv,small,grows⟩ := step.grows c hc ε he
  let l := c \ u
  let r := (Ω \ c) \ v
  let H := G ⊔ (β l).range ⊔ (β r).range
  have gh : G ≤ H := le_sup_of_le_left le_sup_left
  have grown : p.M ≤ Duty.basin (β c) H := by
    refine h.root.ge.trans (grows _ ?_)
    intro f hf nf fund
    have pm := h.paid law hf nf
    have hit (z) (hz : z ≤ Ω) (fin : Funds D g f a z) : splash (β z) (D.pay f) ≤ H :=
      (h.spray law ha hw co ap step.eligible step.nonneg hf nf fin
        (fun _ j ↦ paid _ (j.trans hz))).trans gh
    refine (splash_le_iff pm).mp (two co.add hc hu hv
      ((splash_le_range _).trans (diag.trans gh))
      ((splash_le_range _).trans (le_sup_of_le_left le_sup_right))
      ((splash_le_range _).trans le_sup_right) ?_)
    exact fund.imp (hit u (hu.trans hc)) (hit v (hv.trans sdiff_le))
  have le := (splash_le_iff (le_refl p.M)).mpr grown
  rw [splash_M] at le
  refine (gap_mono_left le G).trans ?_
  refine (gap_triangle H (G ⊔ (β l).range) G).trans ?_
  rw [add_comm]
  refine (add_le_add ((gap_add ..).trans (h.range ha hw co l))
    ((gap_add ..).trans (h.range ha hw co r))).trans ?_
  rw [← add_mul, deficit h.view.mass hc hu hv]
  exact mul_le_mul_of_nonneg_right small (mul_nonneg hw (b.nonneg ha))

omit co

/-- Direct generation result for any assembly over Ω. The `β`
contribution (`diag`) on the whole mask together with all paid
pieces (`splash`) of contributions on submasks generate. -/
theorem Royal.generate {ν : A → ℝ} (asm : Assembly Ω (p.cut a w) ν β)
    (ap : 0 < a) (step : D.Glow Ω a μ b g)
    (diag : (β Ω).range ≤ G)
    (paid : ∀ c ≤ Ω, splash (β c) (D.pay g) ≤ G) :
    G = ⊤ := by
  apply asm.generates
  intro c
  rw [← asm.supp c]
  exact h.glow law ha hw asm.toContrib ap step diag paid _ inf_le_left

end OAI.NumberTheory.Langlands.LatticeModifications.Gold.Duty
