module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Model.Label
public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Boost
import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Tube.Projection

/-!
# Packets to charts

Given the tube-wise solution, we approximate at one sufficiently
high finite model. Surjectivity from the tube then proves the
chart estimates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Lift

open Filter Polynomial

variable {p : ℕ} [Fact p.Prime]

/-- A tube-wise solution for a single reading at a fixed Frobenius scale. -/
structure Packet (A : inertia p → ℤ_[p]) (m : Model p) (r w c k H N : ℕ) where
  val : Tube p → AinfC p
  approx (i : ℕ) : Approx c (fun y => ((val y).coeff i).val.sharp)
  near (y) (lo : k ≤ y.h) (hi : y.h ≤ H)
    (g : inertia p) (e : (m.label y).val = (g : Gp p) • m.pi) :
    Far r ((y.h : ℝ) / 2) ((Witt.frob ^ N) (val y) - refWord w (A g))

lemma chart [LocalInput p]
    {ι : Type} [Finite ι] {A : inertia p → ι → ℤ_[p]}
    {m : Model p} {r w c k H N : ℕ}
    (hc : 1 < c) (hk : c ≤ k) (hm : m.Separated k) (hN : r + H ≤ N)
    (S : ∀ i, Packet (fun g => A g i) m r w c k H N) :
    Nonempty (Chart A m r w c k H N) := by
  let v (ij : ι × Fin r) (y) := (((S ij.1).val y).coeff ij.2).val.sharp
  have app := Approx.finite_family v (fun ij => (S ij.1).approx ij.2) (fun _ => radius p 1)
    (fun _ => radius_pos p 1)
  obtain ⟨n, hm', P, hP⟩ := ((eventually_ge_atTop m).and app).exists
  obtain ⟨t⟩ := Model.exists_change hm'
  let f := t.poly.map (base p).subtype
  have ef (x) : f.eval x = ev x t.poly := eval_map_subtype ..
  have prod (Y) (hY : ‖Y‖ < 1) :
      prodDist m.roots (f.eval Y) = prodDist n.roots Y := by rw [ef, t.depth hY]
  refine ⟨⟨f, ?_, ?_, ?_, n, prod, fun i j => P (i, j), ?_, ?_⟩⟩
  · intro j
    dsimp only [f]
    rw [coeff_map]
    exact base_bounded _
  · intro x hx
    rw [ef]; exact t.disk hx
  · intro x hx
    simp_rw [ef]
    exact t.surj hx
  · intro Y hY hd i j
    rw [prod _ hY] at hd
    obtain ⟨y, e, hy⟩ := Tube.lift hc hd
    refine norm_chain ((hP _ e.ge _ hy (i,j)).trans (radius_le_one ..)) ?_
    dsimp only [v]
    rw [Tilt.norm_sharp]
    exact (((S i).val y).coeff j).prop
  · intro h lh uh Y hY hd g hg i x hx
    rw [prod _ hY] at hd
    obtain ⟨y, rfl, hy⟩ := Tube.lift (hc.trans_le (hk.trans lh)) hd
    rw [ef] at hg
    have label := hm y lh _ (hy.change t) _ hg
    refine Far.trans ?_ ((S i).near y lh uh g label)
    apply boost hN
    · have le : (y.h : ℝ) ≤ H := by exact_mod_cast uh
      linarith
    · intro j
      have e := hP y (hk.trans lh) Y hy (i,j)
      rw [radius_one, dist_comm] at e
      exact (dist_triangle_max _ _ _).trans (max_le (hx j) e)

end OAI.NumberTheory.Langlands.WeightMonodromy.Lift
