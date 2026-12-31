module

public import OAI.NumberTheory.Langlands.Price.Highland.Touch.Contact
public import OAI.NumberTheory.Langlands.Price.HoloOn.HoloDef
public import OAI.NumberTheory.Langlands.Price.PolyDef
import OAI.NumberTheory.Langlands.Price.Highland.Reflection
import OAI.NumberTheory.Langlands.Price.CompareBasic
import OAI.NumberTheory.Langlands.Price.HoloFinite
import Mathlib.Analysis.Complex.Convex

/-!
# Rigidity for bounded mass in half-plane
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price.Highland

open Filter Set Topology

variable {C : TriCat.{0}}

structure Basin (P : ℂ → Price C) : Prop where
  holo : HoloOn P uhp
  regular : ∀ z ∈ uhp, (P z).Regular
  compare : ∀ z ∈ uhp, ∀ w ∈ uhp, ∃ c, (P z).Close (P w) c
  up (X) {z w : ℂ} : z ∈ uhp → z.re = w.re → z.im ≤ w.im → (P z).mass X ≤ (P w).mass X

def Quiet (P : ℂ → Price C) (X : C) : Prop := ∃ M, ∀ z ∈ uhp, (P z).mass X ≤ M

namespace Basin

variable {P : ℂ → Price C} (h : Basin P) {X : C} (q : Quiet P X) {z w : ℂ}

private lemma op : IsOpen uhp := isOpen_lt continuous_const Complex.continuous_im
private lemma conn : IsPreconnected uhp := (convex_halfSpace_im_gt 0).isPreconnected

include h

private lemma bd (a : z ∈ uhp) (b : w ∈ uhp) : (P z).BddCharge (P w).Z := by
  obtain ⟨_,c⟩ := h.compare z a w b
  exact BddCharge.of_bound (P w).isCharge fun Y =>
    ((P w).norm_Z_le_mass Y).trans (c.mass Y)

private lemma diff (a : z ∈ uhp) (X : C) :
    DifferentiableOn ℂ (fun w => (P z).tangent (P w).Z X) uhp :=
  h.holo.differentiableOn_tangent (fun _ => h.bd a) X

private lemma cont (a : z ∈ uhp) : ContinuousAt P z :=
  h.holo.continuousOn.continuousAt (op.mem_nhds a)

private lemma supports (a : z ∈ uhp) (X : C) :
    ∀ᶠ w in 𝓝 z, ((P z).tangent (P w).Z X).re ≤ (P w).mass X := by
  filter_upwards [op.mem_nhds a,
      (h.cont a).eventually ((P z).eventually_close zero_lt_one)]
    with w b c
  exact c.disp.tangent_le le_rfl (h.bd a b) X

private lemma minor (X : C) (z : ℂ) (a : z ∈ uhp) :
    Minor (fun w => (P w).mass X) z := by
  refine ⟨fun w => (P z).tangent (P w).Z X, ?_, ?_⟩
  · simp [tangent_Z]
  filter_upwards [h.supports a X, op.mem_nhds a] with w k b
  exact ⟨(h.diff a X).differentiableAt (op.mem_nhds b),k⟩

include q

theorem mass_eq (a : z ∈ uhp) (b : w ∈ uhp) : (P z).mass X = (P w).mass X := by
  obtain ⟨M,m⟩ := q
  have l {z w} := reflected
    (fun _ e => (continuous_mass X).continuousAt.comp (h.cont (show _ ∈ uhp from e)))
    (h.minor X) m (fun _ _ => h.up X) (a := z) (d := w)
  exact le_antisymm (l b a) (l a b)

lemma tangent_eq (a : z ∈ uhp) (b : w ∈ uhp) :
    ((P z).tangent (P w).Z X).re = (P w).mass X := by
  let f (w : ℂ) := Complex.exp ((P z).tangent (P w).Z X)
  have diff : DifferentiableOn ℂ f uhp := (h.diff a X).cexp
  have mx : IsLocalMax (norm ∘ f) z := by
    filter_upwards [h.supports a X,op.mem_nhds a] with y k c
    simpa [f, Complex.norm_exp, tangent_Z] using k.trans_eq (h.mass_eq q c a)
  have eq := Complex.eventually_eq_of_isLocalMax_norm
    (Eventually.mono (op.mem_nhds a) (fun _ c => diff.differentiableAt (op.mem_nhds c))) mx
  have r : f w = f z :=
    (diff.analyticOnNhd op).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const conn a eq b
  rw [h.mass_eq q b a]
  simpa [f, Complex.norm_exp, tangent_Z] using congrArg norm r

theorem cut {p A B} (a : z ∈ uhp) (b : w ∈ uhp) (t : (P z).IsCut p A X B) :
    (P w).IsCut p A X B := by
  classical
  let f (z : ℂ) : Bool := decide ((P z).IsCut p A X B)
  have fc : ContinuousOn f uhp := by
    intro y u
    suffices f =ᶠ[𝓝 y] (fun _ => f y) from
      (continuousAt_const.congr this.symm).continuousWithinAt
    filter_upwards [op.mem_nhds u,
      (h.cont u).eventually ((P y).eventually_close (by norm_num : (0 : ℝ) < 1/2))]
      with x v c
    have s : Touch (P y) (P x) X := ⟨c.disp,h.bd u v,h.tangent_eq q u v,h.regular _ u⟩
    have t : Touch (P x) (P y) X := ⟨c.disp.symm,h.bd v u,h.tangent_eq q v u,h.regular _ v⟩
    simp only [f, decide_eq_decide]
    exact ⟨t.cut s,s.cut t⟩
  simpa [f,t] using conn.constant fc b a

lemma quiet_parts {p A B} (a : z ∈ uhp) (t : (P z).IsCut p A X B) :
    Quiet P A ∧ Quiet P B := by
  obtain ⟨M,m⟩ := q
  have k (w) (b : w ∈ uhp) : (P w).mass A + (P w).mass B ≤ M := by
    rw [← (P w).mass_split (h.cut (X := X) ⟨M,m⟩ a b t)]
    exact m w b
  exact ⟨⟨M, fun w b => (le_add_of_nonneg_right ((P w).mass_nonneg B)).trans (k w b)⟩,
    ⟨M, fun w b => (le_add_of_nonneg_left ((P w).mass_nonneg A)).trans (k w b)⟩⟩

end Basin

end OAI.NumberTheory.Langlands.Price.Highland
