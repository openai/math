module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Ahead
public import OAI.ArithmeticGeometry.Langlands.AinfBrackets
import OAI.NumberTheory.Langlands.Witt.BracketTheory

/-!
# Peg for a pin

The local hypothesis on one axis excursion, used for reading a bill
on an active clock band. At rational depth the off-axis coefficient
splits exactly as a bracket times a coefficient plus a multiple of the tag.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake

open ArithmeticGeometry.Langlands

set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {q : l.Quake} {r : S.Reading}

def Loupe.Peg (X : q.Loupe r) (i : S.clock.Osc) (depth : ℝ)
    (y : q.Pair) (d : ℝ) (exact : Prop) : Prop :=
  ∃ a, ∃ w : ℚ, ∃ u, X.Writes y i.1 depth a ∧ 0 ≤ w ∧ d = Real.log p * w ∧
    (q.tag i.1).α ∣ a (q.shape.markCoord r i.1 i.2) - boxBracket p w * u ∧
    (exact → IsUnit u)

open _root_.OAI.NumberTheory.Langlands.Witt

lemma Ahead.peg (ha : q.Ahead) {X : q.Loupe r} {c g} (hc : q.Toll c) (hg : 0 ≤ g)
    {z} (hz : q.shape.Clear r p ((p:ℝ)*c + g) z)
    {y} (hy : y ∈ X.shell z)
    {i d} (hd : 0 < d) (hle : d < z i + g)
    (hp : ∃ w : ℚ, d = Real.log p * w)
    (hit : X.Hits y i d) {exact : Prop} (he : exact → ∀ h, X.Hits y i h → h ≤ d) :
    X.Peg i (z i + g) y d exact := by

  obtain ⟨a,ha⟩ := ha.ahead hc hg hz hy i
  obtain ⟨w,rfl⟩ := hp
  have hl := Real.log_pos (Nat.one_lt_cast.mpr p.property.one_lt)
  have hw : 0 ≤ w := Rat.cast_nonneg.mp (pos_of_mul_pos_right hd hl.le).le
  have e : ‖(boxTilt p w).val‖ = pRad p w := by rw [boxTilt_val p hw, Tilt.norm_scale]
  by_cases hx : exact
  · obtain ⟨u,hu⟩ := ha.unit i.2 hd hle (fun t => ⟨he hx t, hit.mono⟩)
      (boxTilt p w) (by
        refine e.trans ?_
        rw [← Real.exp_log (pRad_pos ..), log_pRad]
        congr 1
        ring)
    rw [← boxBracket_eq] at hu
    exact ⟨_,_,_,ha,hw,rfl,hu,fun _ => u.isUnit⟩
  obtain ⟨x,hx',b,hb,eq⟩ := Submodule.mem_sup.mp ((ha.hits i.2 hd hle.le).mp hit)
  have div : boxBracket p w ∣ b := by
    have hn : (boxTilt p w).val ≠ 0 := norm_pos_iff.mp (by rw [e]; exact pRad_pos _ _)
    rw [boxBracket_eq, ← mem_bracket_iff_dvd_of_scaled (boxTilt p w) e]
    · rwa [Tags.integralDepth, mul_div_cancel_left₀ _ hl.ne'] at hb
    exact ⟨_, mul_inv_cancel₀ hn, by rw [Depth, norm_inv, e, pRad_neg]⟩
  obtain ⟨u,rfl⟩ := div
  refine ⟨_,_,u,ha,hw,rfl,?_,fun h => False.elim (hx h)⟩
  rw [← eq, add_sub_cancel_right]
  exact Ideal.mem_span_singleton.mp hx'

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake

