module
public import OAI.Yamabe.Boundary.JetCylinder
public import OAI.Yamabe.Sobolev.EvalDefs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

namespace OAI

/-!
# Sobolev germs and normal jets on the half-cylinder

Normal trace is defined mode-by-mode: take the tangential Hartley coefficient of
each slice, then the classical iterated derivative at 0 (one-sided on a half-cylinder).
This gives a single definition uniform in the Sobolev exponent even at the top order.
Agreement to order k means equality of the first k jets (index < k).
-/

namespace Yamabe.Boundary.Jet

noncomputable section
@[expose] public section
open Manifolds Sobolev Filter Topology

/-- Tangential spectrum (sequences indexed by tangential frequencies). -/
abbrev TangentialSpectrum (E : Type) := (Fin 3 → ℤ) → E

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The normal jet of index `i` on the seam, in Hartley coefficients. -/
def coeff (s : Side) (f : TorusCylinder → E) (i : ℕ) : TangentialSpectrum E := fun k =>
  iteratedDerivWithin i (fun t : ℝ => hartleyCoefficient (fun y => f (t,y)) k) (times s) 0

/-- Near the seam the field is a restriction of a full (periodic) H^m field. -/
def SobolevGerm (m : ℕ) (s : Side) (f : TorusCylinder → E) : Prop :=
  ∃ a : Modes (Fin 4) E m, f =ᶠ[nb s] a.eval ∘ periodize

/-- Agreement through index `k - 1`. -/
def Agrees (k : ℕ) (s : Side) (f : TorusCylinder → E) (t : Side) (g : TorusCylinder → E) : Prop :=
  ∀ i < k, coeff s f i = coeff t g i

/-- Agreement to order k, with H^m regularity on both sides. -/
structure MatchingJets (m k : ℕ) (s : Side) (f : TorusCylinder → E) (t : Side)
    (g : TorusCylinder → E) : Prop where
  left : SobolevGerm m s f
  right : SobolevGerm m t g
  le : k ≤ m
  agrees : Agrees k s f t g

variable {m k l : ℕ} {s t u : Side} {f g r f' g' : TorusCylinder → E}

theorem coeff_congr (h : f =ᶠ[nb s] g) (i : ℕ) : coeff s f i = coeff s g i := by
  funext k
  have ht : (fun t : ℝ => hartleyCoefficient (fun y => f (t,y)) k) =ᶠ[𝓝[times s] 0]
      fun t : ℝ => hartleyCoefficient (fun y => g (t,y)) k := by
    filter_upwards [eventually_nb.mp h] with t ht
    rw [funext ht]
  exact ht.iteratedDerivWithin_eq (ht.eq_of_nhdsWithin (zero_mem_times s))

theorem coeff_zero_order (s : Side) (f : TorusCylinder → E) :
    coeff s f 0 = hartleyCoefficient (fun y => f (0,y)) := by
  funext k
  simp [coeff]

theorem sobolevGerm_eval (s : Side) (a : Modes (Fin 4) E m) :
    SobolevGerm m s (a.eval ∘ periodize) :=
  ⟨a, EventuallyEq.refl _ _⟩

theorem SobolevGerm.congr (hf : SobolevGerm m s f) (h : g =ᶠ[nb s] f) : SobolevGerm m s g := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a, h.trans ha⟩

theorem SobolevGerm.side (hf : SobolevGerm m .both f) (s : Side) : SobolevGerm m s f := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a, ha.filter_mono (nb_le_both s)⟩

theorem Agrees.mono (h : Agrees k s f t g) (hlk : l ≤ k) : Agrees l s f t g :=
  fun _ hi => h _ (hi.trans_le hlk)

theorem Agrees.symm (h : Agrees k s f t g) : Agrees k t g s f :=
  fun _ hi => (h _ hi).symm

theorem Agrees.trans (h : Agrees k s f t g) (h' : Agrees k t g u r) :
    Agrees k s f u r :=
  fun _ hi => (h _ hi).trans (h' _ hi)

theorem SobolevGerm.match_self (hf : SobolevGerm m s f) (hkm : k ≤ m) : MatchingJets m k s f s f :=
  ⟨hf, hf, hkm, fun _ _ => rfl⟩

theorem MatchingJets.mono (h : MatchingJets m k s f t g) (hlk : l ≤ k) : MatchingJets m l s f t g :=
  ⟨h.left, h.right, hlk.trans h.le, h.agrees.mono hlk⟩

theorem MatchingJets.symm (h : MatchingJets m k s f t g) : MatchingJets m k t g s f :=
  ⟨h.right, h.left, h.le, h.agrees.symm⟩

theorem MatchingJets.trans (h : MatchingJets m k s f t g) (h' : MatchingJets m k t g u r) :
    MatchingJets m k s f u r :=
  ⟨h.left, h'.right, h.le, h.agrees.trans h'.agrees⟩

theorem MatchingJets.congr (h : MatchingJets m k s f t g)
    (hf : f' =ᶠ[nb s] f) (hg : g' =ᶠ[nb t] g) : MatchingJets m k s f' t g' := by
  refine ⟨h.left.congr hf, h.right.congr hg, h.le, fun i hi => ?_⟩
  rw [coeff_congr hf, coeff_congr hg]
  exact h.agrees i hi

theorem MatchingJets.succ (h : MatchingJets m k s f t g) (hkm : k < m)
    (he : coeff s f k = coeff t g k) : MatchingJets m (k+1) s f t g := by
  refine ⟨h.left, h.right, hkm, fun i hi => ?_⟩
  rcases (Nat.lt_succ_iff_lt_or_eq.mp hi) with hi | rfl
  · exact h.agrees i hi
  · exact he

end

end

end Yamabe.Boundary.Jet

end OAI
