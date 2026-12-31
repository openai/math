module

public import OAI.NumberTheory.Langlands.LatticeModifications.Keel.RotorTack
public import OAI.NumberTheory.Langlands.LatticeModifications.Narrow
import OAI.NumberTheory.Langlands.LatticeModifications.Keel.RotorPrice
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay

/-!
# The steady part matches the roll
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Keel

open _root_.CategoryTheory DG Filter Probe

variable {ι σ : Type} [Fintype σ] {d : σ → ℕ}
  {C : DGCat.{0}} [Stable C] {M : Metal}
  {L : Lab ι} {s : Lab.Stencil σ ι}
  {p : (ι → ℂ) → Price C.triCat}
  {j : Light C M d} {r : ℝ} {G : Graph}

variable [PricingAPI] [PrismLaw]

theorem sustain {f : Fan G C.Obj} {R : Roll G (Line ℚ d) M.C.Obj}
    (m : M.Good) (c : s.Covers L)
    (h : Light.Shines j L s p r)
    (live : ∀ x, ∀ᶠ t in probeHigh d, R.live x t)
    (w : Wind (f.post j.h) R (M.portrait d).view)
    (ok : ∀ x n, Light.Lit j ((f.rep n).obj x)) :
    ∃ b, Nonempty (f.sustains b) ∧ Light.Draws j R b := by
  suffices ∃ b, Nonempty (f.sustains b) by
    obtain ⟨b,⟨t⟩⟩ := this
    exact ⟨b, ⟨t⟩, ⟨w.frame (t.post j.h)⟩⟩
  apply Blade.assemble
  intro x
  obtain ⟨z,hz,a⟩ := h.tiny m c (fun i : Fin 5 => (f.rep i).obj x)
    (fun _ => ok _ _) (show (0:ℝ) < 1/2 by norm_num)
  obtain ⟨v,hv,rfl⟩ := c hz
  have b (i : Fin 5) : (p (s.route v)).Ioc (-(1/2)) (-(1/2)+1) ((f.rep i).obj x) := by
    rw [show (-(1/2):ℝ)+1 = 1/2 by norm_num]
    exact a i
  have link := w.splice (PrismLaw.clean d m) x (ok x) (live x)
  exact Rotor.lift ((h hv hz).shows m).display'
    (e := (f.step 0).app x) (k := (f.step 3).app x)
    (b 0) (b 1) (b 2) (b 3) (b 4)
    (link 0) (link 1) (link 2)

/-- If we have a target frame on a commuting sequence and a steady
roll inside it, then a subassignment in the target realizes the steady
roll. Hence, for example, we can apply the Studio matching criterion to
that subassignment. -/
theorem steady_assignment
    {y : (yard.box G).Rep C.Obj} {R : Roll G (Line ℚ d) M.C.Obj}
    {S : Roll (yard.box G) (Line ℚ d) M.C.Obj}
    (q : y.Quiet) (m : M.Good) (c : s.Covers L)
    (h : Light.Shines j L s p r)
    (tack : Tack R S)
    (live : ∀ x, ∀ᶠ t in probeHigh d, R.live x t)
    (pos : (M.portrait d).Positive S)
    (a : Light.Draws j S y) :
    ∃ b, Nonempty ((Fan.fromBox q).sustains b) ∧ Light.Draws j R b :=
  sustain m c h live
    (tack.wind (q.post j.h) a.some)
    (fun x n => (PrismLaw.clean d m).lit pos (a.some.vertex (n,x)))

end OAI.NumberTheory.Langlands.LatticeModifications.Keel
