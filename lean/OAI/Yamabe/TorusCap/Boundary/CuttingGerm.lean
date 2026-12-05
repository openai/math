module
public import OAI.Yamabe.Boundary.JetComposition
public import OAI.Yamabe.NormedInstances.Basic
import OAI.Yamabe.Manifolds.Smooth.LinearMaps

namespace OAI

/-!
# Triangular jump identities

Germ calculations for Sobolev maps on two sides of a cylinder. We use matching
of jets through a variable order; this way, even for the nonlinear terms at high
derivative orders we never have to take products of low-regularity sections.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Yamabe.TorusCap.Boundary.Cutting

open Yamabe.Manifolds Yamabe.Sobolev Yamabe.Boundary Jet Filter
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

variable
  {E F H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  {m k : ℕ} [HighOrder m] {s t : Side} {f f' : TorusCylinder → E} {g g' : TorusCylinder → F}

theorem bilinear (B : E →L[ℝ] F →L[ℝ] H)
    (hf : Jet.MatchingJets m k s f t f') (hg : Jet.MatchingJets m k s g t g') :
    Jet.MatchingJets m k s (fun z => B (f z) (g z)) t (fun z => B (f' z) (g' z)) :=
  (hf.prodMk hg).comp_smooth (φ := fun x => B x.1 x.2) ((smooth_fst.clm B).clm_apply smooth_snd)

private theorem upgrade
    (hf : SobolevGerm (m+1) s f) (hf' : SobolevGerm (m+1) t f')
    (eq : coeff s f 0 = coeff t f' 0)
    (h : ∀ k, Jet.MatchingJets m k s f t f' →
      Jet.MatchingJets m k s (dn s f) t (dn t f')) :
    Jet.MatchingJets (m+1) (m+1) s f t f' := by
  suffices ∀ i, i ≤ m+1 → Jet.MatchingJets (m+1) i s f t f' from this _ le_rfl
  intro i hi
  induction i with
  | zero => exact ⟨hf, hf', hi, fun i h => (Nat.not_lt_zero i h).elim⟩
  | succ i ih =>
    have hi' : i ≤ m := Nat.le_of_succ_le_succ hi
    have hd := h i ((ih (by omega)).lower hi' (by omega))
    apply Jet.match_of_dn hf hf' _ hd
    intro y
    rw [← hf.synthesize_coeff_zero, ← hf'.synthesize_coeff_zero, eq]

theorem of_injective (L : E →L[ℝ] F) (inj : Function.Injective L)
    (hf : SobolevGerm m s f) (hf' : SobolevGerm m t f')
    (h : Jet.MatchingJets m k s (fun z => L (f z)) t (fun z => L (f' z))) :
    Jet.MatchingJets m k s f t f' := by
  refine ⟨hf, hf', h.le, fun i hi => ?_⟩
  have hh := h.agrees i hi
  have hm := hi.trans_le h.le
  rw [hf.coeff_clm L hm, hf'.coeff_clm L hm] at hh
  exact funext (fun k => inj (congrFun hh k))

section Evolution

variable (p : E →L[ℝ] F) (J : Fin 3 → E →L[ℝ] F)
  (v : Fin 3 → Fin 3 → ℝ) (B : E →L[ℝ] E →L[ℝ] F)

/-- Evolution form of a residual g with normal symbol p. -/
def Evolution (s : Side) (f : TorusCylinder → E) (g : TorusCylinder → F) : Prop :=
  g =ᶠ[nb s] fun z =>
    p (dn s f z) + (∑ i, J i (dt s f (v i) z)) + B (f z) (f z)

private def remTerm (s : Side) (f : TorusCylinder → E) (z : TorusCylinder) : F :=
  (∑ i, J i (dt s f (v i) z)) + B (f z) (f z)

variable {p J v B}

private theorem value
    (h : Evolution p J v B s f g)
    (hf : SobolevGerm (m+1) s f)
    (hr : SobolevGerm m s (remTerm J v B s f))
    (hi : k < m) (u) :
    coeff s g k u = p (coeff s f (k+1) u) + coeff s (remTerm J v B s f) k u := by
  have e : g =ᶠ[nb s] fun z => p (dn s f z) + remTerm J v B s f z :=
    h.mono fun z hz => hz.trans (add_assoc _ _ _)
  rw [Jet.coeff_congr e, (hf.dn.clm p).coeff_add hr hi, hf.dn.coeff_clm p hi, hf.coeff_dn hi]
  rfl

/-- Given matching through k, residual jump at k reads the jump of the field
at k+1 via the normal symbol. -/
theorem Evolution.jump
    (h : Evolution p J v B s f g)
    (h' : Evolution p J v B t f' g')
    (hi : k < m) (hf : Jet.MatchingJets (m+1) (k+1) s f t f') (u) :
    coeff s g k u - coeff t g' k u =
      p (coeff s f (k+1) u) - p (coeff t f' (k+1) u) := by
  have low : Jet.MatchingJets m (k+1) s f t f' := hf.lower hi (by omega)
  have hr : Jet.MatchingJets m (k+1) s (remTerm J v B s f) t (remTerm J v B t f') :=
    (Jet.match_sum hi (f := fun i z => J i (dt s f (v i) z))
      (g := fun i z => J i (dt t f' (v i) z))
      (fun i _ => (hf.dt hi (v i)).clm (J i))).add (bilinear B low low)
  rw [value h hf.left hr.left hi, value h' hf.right hr.right hi,
    hr.agrees k (by omega), add_sub_add_right_eq_sub]

end Evolution

section Velocity

variable (B : E →L[ℝ] E →L[ℝ] E)

/-- Normal part of the linearized gauge equation with bracket B. -/
def Velocity (s : Side) (u a w : TorusCylinder → E) : Prop :=
  w =ᶠ[nb s] fun z => -dn s u z + B (u z) (a z)

variable {B} {u a w u' a' w' : TorusCylinder → E}

omit [FiniteDimensional ℝ E] in
private theorem derivative (h : Velocity B s u a w) :
    dn s u =ᶠ[nb s] fun z => B (u z) (a z) - w z :=
  h.mono fun z hz => by dsimp only at hz ⊢; rw [hz]; abel

theorem Velocity.lift
    (h : Velocity B s u a w) (h' : Velocity B t u' a' w')
    (hu : SobolevGerm (m+1) s u) (hu' : SobolevGerm (m+1) t u')
    (eq : coeff s u 0 = coeff t u' 0)
    (ha : Jet.MatchingJets m m s a t a') (hw : Jet.MatchingJets m m s w t w') :
    Jet.MatchingJets (m+1) (m+1) s u t u' := by
  refine upgrade hu hu' eq fun i ih => ?_
  exact ((bilinear B ih (ha.mono ih.le)).sub (hw.mono ih.le)).congr
    (derivative h) (derivative h')

theorem Velocity.leading
    (h : Velocity B s u a w)
    (hu : SobolevGerm (m+1) s u) (ha : SobolevGerm m s a)
    (hk : k < m) (zero : ∀ i ≤ k, coeff s u i = 0) :
    coeff s w k = - coeff s u (k+1) := by
  have vanish : Jet.MatchingJets m (k+1) s u s 0 :=
    ⟨hu.lower (by omega), sobolevGerm_zero m s, hk, fun i hi => by
      rw [zero i (by omega), coeff_zero]⟩
  have eq := bilinear B vanish (ha.match_self hk)
  have no : (fun z => B ((0 : TorusCylinder → E) z) (a z)) = (0 : TorusCylinder → E) := by
    funext z
    simp
  rw [no] at eq
  rw [Jet.coeff_congr h k, hu.dn.neg.coeff_add eq.left hk, hu.dn.coeff_neg hk,
    hu.coeff_dn hk, eq.agrees k (by omega), coeff_zero, add_zero]

end Velocity

section Transport

variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
    (σ : E →L[ℝ] A)

/-- Normal gauge equation in a faithful matrix representation. -/
def Transport (s : Side) (u : TorusCylinder → A) (a b : TorusCylinder → E) : Prop :=
  dn s u =ᶠ[nb s] fun z => u z * σ (a z) - σ (b z) * u z

variable {σ} {u v u' v' : TorusCylinder → A} {a b a' b' : TorusCylinder → E}

private theorem product (hu : Jet.MatchingJets m k s u t u') (hv : Jet.MatchingJets m k s v t v') :
    Jet.MatchingJets m k s (fun z => u z * v z) t (fun z => u' z * v' z) :=
  bilinear (ContinuousLinearMap.mul ℝ A) hu hv

theorem Transport.lift
    (h : Transport σ s u a b) (h' : Transport σ t u' a' b')
    (hu : SobolevGerm (m+1) s u) (hu' : SobolevGerm (m+1) t u')
    (eq : coeff s u 0 = coeff t u' 0)
    (ha : Jet.MatchingJets m m s a t a') (hb : Jet.MatchingJets m m s b t b') :
    Jet.MatchingJets (m+1) (m+1) s u t u' :=
  upgrade hu hu' eq fun _ ih =>
    ((product ih ((ha.clm σ).mono ih.le)).sub
      (product ((hb.clm σ).mono ih.le) ih)).congr h h'

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ A] in
private theorem solve
    (h : Transport σ s u a b) (inv : ∀ᶠ z in nb s, u z * v z = 1) :
    (fun z => σ (b z)) =ᶠ[nb s] fun z => (u z * σ (a z) - dn s u z) * v z := by
  filter_upwards [show _ =ᶠ[_] _ from h, inv] with z hz hi
  rw [hz, sub_sub_cancel, mul_assoc, hi, mul_one]

theorem Transport.preserves
    (h : Transport σ s u a b) (h' : Transport σ t u' a' b')
    (inv : ∀ᶠ z in nb s, u z * v z = 1) (inv' : ∀ᶠ z in nb t, u' z * v' z = 1)
    (inj : Function.Injective σ)
    (hu : Jet.MatchingJets (m+1) (m+1) s u t u') (hv : Jet.MatchingJets (m+1) (m+1) s v t v')
    (ha : Jet.MatchingJets m m s a t a') (hb : SobolevGerm m s b) (hb' : SobolevGerm m t b') :
    Jet.MatchingJets m m s b t b' := by
  have hm : m ≤ m+1 := Nat.le_succ _
  exact of_injective σ inj hb hb'
    ((product ((product ((hu.mono hm).lower le_rfl hm) (ha.clm σ)).sub hu.dn)
      ((hv.mono hm).lower le_rfl hm)).congr (solve h inv) (solve h' inv'))

end Transport
end Yamabe.TorusCap.Boundary.Cutting

end

end

end OAI
