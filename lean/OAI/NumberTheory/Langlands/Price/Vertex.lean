module

public import OAI.NumberTheory.Langlands.Price.Vertex.VertexDef
public import OAI.NumberTheory.Langlands.Price.Comparison
public import OAI.NumberTheory.Langlands.ScaleDef
import OAI.NumberTheory.Langlands.Price.Complete

/-!
# Properties of vertex prices

Including continuous dependence on the inputs (P4 vertices:input).
-/

public section

namespace OAI.NumberTheory.Langlands.Price.Vertex

open CategoryTheory Limits Filter Topology
open scoped Real

variable {C C' : TriCat.{0}} {ι : Type} [Fintype ι] {D : ι → TriCat.{0}}
  {P P' : Price C} {Q Q' : ∀ i, Price (D i)} {F : ∀ i, C ⥤ D i}
  {k α k' α' : ι → ℝ} {lo hi lo' hi' : ℝ}
  (h : P.Vertex Q F k α lo hi)

include h

lemma precomp {R : Price C'} {G : C' ⥤ C} (r : R.Complete) (g : R.Display P G) :
    R.Vertex Q (fun i => G ⋙ F i) k α lo hi where
  exact i := g.exact.comp (h.exact i)
  complete := r
  pos := h.pos
  range := h.range
  spread := h.spread
  charge X := by rw [← g.charge]; exact h.charge _
  le_mass X := by rw [← g.mass]; exact h.le_mass _
  mass_le X := by rw [← g.mass]; exact h.mass_le _
  high _ _ x := h.high (g.high x)
  low _ _ x := h.low (g.low x)
  of_high _ _ x := g.high_iff.mp (h.of_high x)
  of_low _ _ x := g.low_iff.mp (h.of_low x)
  single_high i _ z p := g.high_iff.symm.trans (h.single_high i z p)
  single_low i _ z p := g.low_iff.symm.trans (h.single_low i z p)

lemma transport {G : C' ⥤ C} [G.IsEquivalence] (e : TriCat.Exact G) :
    ∃ R : Price C', R.Vertex Q (fun i => G ⋙ F i) k α lo hi := by
  have g := (P.restricts_equivalence e).display
  exact ⟨_, h.precomp (g.complete h.complete) g⟩

lemma of_iso {G} (e : ∀ i, F i ≅ G i) : P.Vertex Q G k α lo hi := by
  have z i X := (Q i).Z_iso ((e i).app X)
  have m i X := (Q i).mass_iso ((e i).app X)
  have hi' p i X : (Q i).High p ((F i).obj X) ↔ (Q i).High p ((G i).obj X) :=
    ⟨fun x => (Q i).high_iso x ((e i).app X), fun x => (Q i).high_iso x ((e i).app X).symm⟩
  have lo' p i X : (Q i).Low p ((F i).obj X) ↔ (Q i).Low p ((G i).obj X) :=
    ⟨fun x => (Q i).low_iso x ((e i).app X), fun x => (Q i).low_iso x ((e i).app X).symm⟩
  have w i X : IsZero ((F i).obj X) ↔ IsZero ((G i).obj X) := by
    rw [← (Q i).mass_eq_zero_iff, m, (Q i).mass_eq_zero_iff]
  exact {
    exact := fun i => (h.exact i).of_iso (e i)
    complete := h.complete
    pos := h.pos
    range := h.range
    spread := h.spread
    charge := by simpa only [z] using h.charge
    le_mass := by simpa only [m] using h.le_mass
    mass_le := by simpa only [m] using h.mass_le
    high := by simpa only [hi'] using h.high
    low := by simpa only [lo'] using h.low
    of_high := by simpa only [hi'] using h.of_high
    of_low := by simpa only [lo'] using h.of_low
    single_high := by simpa only [hi', w] using h.single_high
    single_low := by simpa only [lo', w] using h.single_low
  }

lemma cos_pos : 0 < Real.cos (π*((hi-lo)/2)) :=
  cos_pi_mul_pos (abs_lt.mpr ⟨by linarith [h.spread.1], by linarith [h.spread.2]⟩)

lemma mapBounded (i) : P.MapBounded (Q i) (F i) where
  phase := by
    have k : P.Strict (Q i) (F i) (max hi (-lo)) := by
      constructor
      · intro p X x
        exact (Q i).high_mono (h.high x i) (by linarith [le_max_left hi (-lo)])
      · intro p X x
        exact (Q i).low_mono (h.low x i) (by linarith [le_max_right hi (-lo)])
    exact ⟨_, k.sends⟩
  mass := by
    refine ⟨(Real.cos (π*((hi-lo)/2)) * k i)⁻¹, fun X => ?_⟩
    rw [le_inv_mul_iff₀ (mul_pos h.cos_pos (h.pos i)), mul_assoc]
    refine le_trans ?_ (h.le_mass X)
    refine mul_le_mul_of_nonneg_left ?_ h.cos_pos.le
    exact Finset.single_le_sum (f := fun j => k j * (Q j).mass ((F j).obj X))
      (fun j _ => mul_nonneg (h.pos j).le ((Q j).mass_nonneg _)) (Finset.mem_univ _)

variable (g : P'.Vertex Q' F k' α' lo' hi') {ε d : ℝ}

include g

lemma disp (dq : ∀ i, (Q i).Disp (Q' i) ε)
    (u : hi-lo'+ε ≤ d) (v : hi'-lo+ε ≤ d) : P.Disp P' d where
  high p X x := g.of_high (fun i => (Q' i).high_mono ((dq i).high (h.high x i)) (by linarith))
  low p X x := g.of_low (fun i => (Q' i).low_mono ((dq i).low (h.low x i)) (by linarith))

lemma error (e : 0 ≤ ε) (z : ∀ i,
    ((Q i).scale (k i) (α i)).Error ((Q' i).scale (k' i) (α' i)).Z
      (ε * Real.cos (π*((hi-lo)/2)))) :
    P.Error P'.Z ε := by
  intro X
  rw [g.charge, h.charge, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (h.le_mass X) e))
  rw [← mul_assoc, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => by
    simpa [scale_mass _ (h.pos i),
      scale_Z _ (h.pos i), scale_Z _ (g.pos i)] using z i ((F i).obj X))


omit g

lemma unique (g : P'.Vertex Q F k α lo hi) : P = P' :=
  (h.disp g (fun i => .refl _) le_rfl le_rfl).eq (by linarith [h.spread.2])
    (funext fun X => (h.charge X).trans (g.charge X).symm)

lemma tendsto {ι' : Type*} {s : Filter ι'} {p : ι' → Price C}
    {q : ι' → ∀ i, Price (D i)} {r a : ι' → ι → ℝ} {l u : ι' → ℝ}
    (vertex : ∀ᶠ j in s, (p j).Vertex (q j) F (r j) (a j) (l j) (u j))
    (qt : ∀ i, Tendsto (q · i) s (𝓝 (Q i))) (rt : ∀ i, Tendsto (r · i) s (𝓝 (k i)))
    (at' : ∀ i, Tendsto (a · i) s (𝓝 (α i)))
    (lt : Tendsto l s (𝓝 lo)) (ut : Tendsto u s (𝓝 hi)) :
    Tendsto p s (𝓝 P) := by
  obtain ⟨d, hd, d1⟩ := exists_between h.spread.2
  apply tendsto_of_error d1
  · obtain ⟨w,w0,w1⟩ := exists_between (sub_pos.mpr hd)
    have t i := tendsto_iff.mp (qt i) _ w0
    have bound := gt_mem_nhds (by linarith : hi-lo+w < d)
    filter_upwards [vertex, eventually_all.mpr t,
      ((lt.const_sub hi).add_const w).eventually bound,
      ((ut.sub_const lo).add_const w).eventually bound] with j g hq dl du
    exact h.disp g (fun i => (hq i).disp) dl.le du.le
  · intro ε e
    have t i := (tendsto_scale (qt i) (rt i) (at' i) (h.pos i)).eventually
      (eventually_error _ (mul_pos e h.cos_pos))
    filter_upwards [vertex, eventually_all.mpr t] with j g hz
    exact h.error g e.le hz

end OAI.NumberTheory.Langlands.Price.Vertex
