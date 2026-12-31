module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Tube
public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Model.Change
import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Graph

/-!
# Projection of tube points onto finite models

Every finite coordinate of depth at least `h` lifts to an actual
tube point of that depth.

The argument uses only one-variable equations. The Eisenstein
saturation lemma gives a graph over the current finite-model subring;
the depth-preserving change of variable lets us enlarge that graph at
will. Then run a countable recursion.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Lift

open Polynomial Thick

variable {p : ℕ} [Fact p.Prime]

namespace Tube

variable {m n : Model p} {y : Tube p} {v : Cp p}

lemma Fits.change (t : m.Change n) (hv : y.Fits n v) : y.Fits m (ev v t.poly) := by
  have h := hv.eval t.poly
  rw [show oev n.opi t.poly = m.opi from Subtype.ext t.pi] at h
  exact h

lemma Fits.deep (hv : y.Fits m v) : prodDist m.roots v ≤ radius p y.h := by
  have h := hv.eval m.eqn
  rw [show oev m.opi m.eqn = 0 from Subtype.ext m.ev_pi] at h
  rw [← m.norm_ev, ← dist_zero_right]
  exact h.dist_le y.rep_zero

lemma Fits.norm (hv : y.Fits m v) : ‖v‖ = ‖m.pi‖ :=
  m.deep_norm y.deep hv.deep

variable {h : ℕ}

open TopologicalSpace in
private lemma thick_countable : Countable (Thick p h) := by
  apply Function.Surjective.countable (f := red h ∘ denseSeq (O p))
  intro z
  obtain ⟨x, rfl⟩ := red_surjective z
  obtain ⟨i, hi⟩ := (denseRange_denseSeq (O p)).exists_dist_lt x (radius_pos p h)
  exact ⟨i, (red_eq.mpr hi.le).symm⟩

private structure Point (p : ℕ) [Fact p.Prime] (h : ℕ) where
  m : Model p
  x : O p
  deep : prodDist m.roots x ≤ radius p h

private def graph (i : Point p h) : Subring (Thick p h × Thick p h) :=
  (((red h).comp (oev i.m.opi)).prod ((red h).comp (oev i.x))).range

variable [LocalInput p]
private lemma unif (hh : 1 < h) (i : Point p h) (z : Thick p h)
    (hz : (0, z) ∈ graph i) : z = 0 := by
  obtain ⟨P, hP⟩ := hz
  have e : red h (oev i.m.opi P) = 0 := congrArg Prod.fst hP
  have e' : red h (oev i.x P) = z := congrArg Prod.snd hP
  rw [← e', red_zero]
  exact i.m.deep_eval hh i.deep P (red_zero.mp e)

private lemma larger (hh : 1 < h) (i : Point p h) (hle : i.m ≤ n) :
    ∃ j : Point p h, graph i ≤ graph j ∧ j.m = n := by
  obtain ⟨t⟩ := Model.exists_change hle
  obtain ⟨x, hx, e⟩ := t.surj ((i.m.deep_norm hh i.deep).trans_lt i.m.norm_lt)
  have hd : prodDist n.roots x ≤ radius p h := by
    rw [← t.depth hx, e]; exact i.deep
  let j : Point p h := ⟨n, ⟨x, hx.le⟩, hd⟩
  refine ⟨j, ?_, rfl⟩
  rintro _ ⟨P, rfl⟩
  refine ⟨P.comp t.poly, ?_⟩
  change (red h (oev n.opi (P.comp t.poly)), red h (oev j.x (P.comp t.poly))) = _
  rw [oev_comp, oev_comp, show oev n.opi t.poly = i.m.opi from Subtype.ext t.pi,
    show oev j.x t.poly = i.x from Subtype.ext e]
  rfl

private lemma extend (hh : 1 < h) (i : Point p h) (z : Thick p h) :
    ∃ j : Point p h, graph i ≤ graph j ∧ ∃ w, (z, w) ∈ graph j := by
  obtain ⟨x, rfl⟩ := red_surjective z
  obtain ⟨a, ha, hd⟩ := exists_int_approx (O_norm_le x) h
  obtain ⟨m, hle, P, hP⟩ := LocalInput.pair i.m.pi_int ha
  obtain ⟨j, hj, rfl⟩ := larger hh i hle
  subst a
  have e : red h x = red h (oev j.m.opi P) := red_eq.mpr hd
  rw [e]
  exact ⟨j, hj, _, P, rfl⟩

/-- Projection onto a finite model. -/
lemma lift (hh : 1 < h) (hv : prodDist m.roots v ≤ radius p h) :
    ∃ y : Tube p, y.h = h ∧ y.Fits m v := by
  have hv1 := (m.deep_norm hh hv).trans_lt m.norm_lt
  let i : Point p h := ⟨m, ⟨v, hv1.le⟩, hv⟩
  have : Countable (Thick p h) := thick_countable
  obtain ⟨f, hf⟩ := extend_graph graph (unif hh) (extend hh) i
  have on_poly (P) :
      f (red h (oev m.opi P)) = red h (oev i.x P) :=
    hf _ _ ⟨P, rfl⟩
  have on_base (a : base p) : f (red h (ofBase a)) = red h (ofBase a) := by
    simpa only [oev_C] using on_poly (C a)
  have on_pi : f (red h m.opi) = red h i.x := by
    simpa only [oev_X] using on_poly X
  exact ⟨⟨h, hh, f.comp (red h), on_base⟩, rfl, hv1.le, on_pi⟩

end Tube

end OAI.NumberTheory.Langlands.WeightMonodromy.Lift
