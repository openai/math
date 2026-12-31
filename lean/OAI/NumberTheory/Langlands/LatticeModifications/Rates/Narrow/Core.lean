module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Narrow.Regime.Scene
public import OAI.NumberTheory.Langlands.LatticeModifications.RayBeam.BeamDir
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.PadAPI
import OAI.NumberTheory.Langlands.EN.EntropyHeat
import OAI.NumberTheory.Langlands.LatticeModifications.WaveShadow
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Slim shadow and pricing laws
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Narrow
open Real _root_.Filter Compression EN ArithmeticIntersections.Meters
set_option autoImplicit false

def Heard {H : Geo finiteKit} {A B : Lab finiteKit} (w d : ℝ) (p : Piece A B)
    (x y : State H A) (cost ε : ℝ) : Prop :=
  |entropy p x + cost| ≤ w*d*ε ∧ dist (heat p x d) y ≤ √w*d*ε

lemma heard_of_near {H : Geo finiteKit} {A B : Lab finiteKit} {w d : ℝ} {p : Piece A B}
    {x y x' y' : State H A} {c ε err slip deposit : ℝ}
    (hx : dist x x' ≤ slip) (hy : dist y' y ≤ slip)
    (he : |entropy p x' + c| ≤ deposit)
    (hd : dist (heat p x' d) y' ≤ err)
    (he' : slip * √(rate H B) + deposit ≤ w*d*ε)
    (hd' : slip + (err + slip) ≤ √w*d*ε) : Heard w d p x y c ε := by
  constructor
  · rw [← sub_add_cancel (entropy p x) (entropy p x'),add_assoc]
    exact (abs_add_le ..).trans ((add_le_add ((abs_entropy_sub ..).trans
      (mul_le_mul_of_nonneg_right hx (sqrt_nonneg _))) he).trans he')
  · exact (dist_triangle _ (heat p x' d) _).trans ((add_le_add
      ((dist_heat_le ..).trans hx)
      ((dist_triangle _ y' _).trans (add_le_add hd hy))).trans hd')

namespace Regime

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : Regime ι}
    {p : Nat.Primes} {H : Geo finiteKit} {P : PhysicalModel p H} {w : ℝ} {T : Traj p ι}

omit [DecidableEq ι] in
lemma soot_low (q : Regime ι) :
    q.m.soot ≤ q.hush ^ 10 := by
  have h : 10000 * q.m.lg ≤ q.m.lg ^ 2 := by growth [q.brash]
  growth unfold [hush,Micro.soot] [q.brash,h]

def Shades (q : Regime ι) (P : PhysicalModel p H) (w : ℝ) (T : Traj p ι)
    (v : RayBeam (State H q.N)) : Prop :=
  ∀ ⦃d⦄, 0 ≤ d → dist (run P q.slim T d) (v.point d) ≤ q.hush * d * √w

namespace Scene
variable (h : q.Scene P w T)
include h

lemma shadow : ∃ v, q.Shades P w T v := by
  have radial (s : ℝ) (hs : 0 < s) : ∀ᶠ d : ℝ in atTop,
      dist (run P q.slim T s) (interp 0 (run P q.slim T d) (s/d)) ≤
        s * (q.m.soot * √w) := by
    filter_upwards [eventually_ge_atTop s] with d hd
    have hp := hs.trans_le hd
    simpa only [div_mul_cancel₀ _ hp.ne',mul_comm q.m.soot s,mul_assoc] using
      h.slimLaw.radial h.bound hp.le (r := s/d)
        ⟨(div_pos hs hp).le,(div_le_one hp).mpr hd⟩
  obtain ⟨c,_,f,hf,hr,near⟩ := rayOfAlmost (by positivity) radial
  refine ⟨⟨f,c^2,hf,fun hd hs => by rw [hr _ _ hd hs,mul_pow,sq_abs]⟩,?_⟩
  intro d hd
  change dist (run ..) (f d) ≤ _
  obtain rfl|hd := hd.eq_or_lt
  · rw [hf,run,h.slimLaw.played_zero h.bound]; simp
  rw [dist_comm]
  exact (near d hd).trans (by growth unfold [hush] [q.brash,q.soot_low,q.m.soot_pos,hd,h.wp])

variable {v : RayBeam (State H q.N)} {d : ℝ}

lemma small_rate {A : Lab finiteKit} (ha : bits A ≤ q.m.lg ^ 201) :
    rate H A ≤ w * q.m.M := by
  rw [h.player.good.rate]
  exact mul_le_mul_of_nonneg_left (ha.trans (by growth [q.brash])) h.wp.le

omit h [DecidableEq ι] in
private lemma pad_err (q : Regime ι) {r c : ℝ} (hw : 0 < w) (hd : 0 ≤ d)
    (rp : 0 ≤ r) (hr : r ≤ w * q.m.M) (hc : c ≤ q.m.soot * d * w) :
    100 * √(d*c + d * √(d*c*r)) ≤ q.hush * d * √w := by
  growth unfold [hush] [hw,hd,rp,hr,hc,q.brash,q.soot_low,q.m.soot_pos]


lemma first [RealAPI] [ReadAPI] [StructuralAPI] [PadAPI]
    {B : Lab finiteKit} {e : q.Fold B} {u}
    (fit : q.Fit e u) (hv : q.Shades P w T v) (hd : 0 ≤ d) :
    Heard w d (.snd ..) (push e (run P q.src T d)) (v.point d ⊗ₑ anchor H B d) 0 q.m.M⁻¹ := by
  obtain ⟨E,he⟩ := h.any_env d
  have hm := fit.metric h.real (h.ok hd he q.src_valid)
  obtain ⟨_,_,h₁,h₂⟩ := PadAPI.pad (h.ok hd he h.slimRipe.valid) B u
  have hr := h.small_rate fit.space
  have rp := rate_nonneg H B
  have herr := pad_err q h.wp hd rp hr (h.cheap hd he)
  rw [h.expr hd he q.src_valid]
  refine heard_of_near (deposit := q.hush * d * √w * √(rate H B))
    hm ?_ (by
      rw [add_zero]
      exact h₂.trans (mul_le_mul_of_nonneg_right herr (sqrt_nonneg _))) (h₁.trans herr) ?_ ?_
  · rw [dist_tens_tens_right, ← h.expr hd he h.slimRipe.valid]
    exact hv hd
  · growth unfold [hush] [hr,rp,h.wp,hd,q.brash]
  · growth unfold [hush] [h.wp,hd,q.brash]

lemma next [ShellBaseAPI] {R : Cell} {J : Lab finiteKit} {e : q.second R J}
    (hg : q.Greet e) (hv : q.Shades P w T v) (hd : 0 ≤ d) :
    Heard w d (.fst ..) (push e (v.point d ⊗ₑ q.snow H d))
      (warm (run P q.coarse T d) d ⊗ₑ ((Twice.box ι R).thermal H d ⊗ₑ 0))
      (w*d*q.net H w) (pot q.s 0.225)⁻¹ := by
  have hr := h.small_rate (q.cBits.trans (by growth [q.big,q.brash,q.tiny]))
  obtain ⟨he,h'⟩ := h.two hg hd
  refine heard_of_near (slip := q.hush * d * √w) ?_ ?_ he h' ?_ ?_
  · rw [dist_push,stack,dist_tens_tens_right,dist_comm]
    exact hv hd
  · rw [dist_self]; positivity
  · growth unfold [L,pot,hush] [hr,rate_nonneg H q.C,h.wp,hd,q.brash,q.big,q.tiny]
  · growth unfold [L,pot,hush] [h.wp,hd,q.brash,q.big,q.tiny]

end Scene
end Regime

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Narrow
