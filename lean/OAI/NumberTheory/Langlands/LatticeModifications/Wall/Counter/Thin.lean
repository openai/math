module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Handshake.Ready
import OAI.NumberTheory.Langlands.TriCat.TriAPI

/-! # Thinness via protected gaps -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter

open _root_.CategoryTheory Limits DG Test Collapse Lab
open scoped NNRat

private lemma killed {D : DGCat.{0}} [Stable D] {E : Type} [AddCommMonoid E]
    {A : E → Mark D} (l : Mark.Law A) (d : E) (X) :
    l.action.liftId.Kill d X → (A d).arrow X = 0 := id

variable {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ] (Q : Counter S σ)
    (T : Test Q.ι) (m : Q.E → T.Push)

variable {Q T m} {n : ℕ} (h : Q.Covenant T m n)
    {C : DGCat.{0}} [Stable C] {P : Price C.triCat}

namespace Covenant

open Handshake
open _root_.Filter Topology

variable [PushLaw]

include h

lemma shelter {d x} (gap : Q.Protected x d) : T.Shelter (m d).core x := by
  filter_upwards [(Q.open_protected d).mem_nhds gap] with y p
  rintro s t rfl c f tri
  obtain ⟨i,e⟩ := (m d).core_on
  let j : (m d).core.obj (T.gen.obj t) ≅ T.gen.obj ((m d).move.f.obj t) := i.app t
  exact h.vanishing d s t p (TriCat.tri.of_iso (g' := j.inv ≫ f) tri
    (.refl _) j (.refl _) ((e t).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (j.hom_inv_id_assoc f).symm))

omit [PushLaw] in
lemma short {d x} (s : Q.Shelter d x) :
    ∃ r : ℚ≥0, 0 < r ∧ Q.Protected (x - Q.desk.v (r • d)) (r • d) := by
  obtain ⟨δ,z,p⟩ := s.protected h.healthy
  have t : Tendsto (fun a : ℝ => x - a • Q.desk.v d) (𝓝 0) (𝓝 x) := by
    have c : Continuous (fun a : ℝ => x - a • Q.desk.v d) := by fun_prop
    simpa using c.tendsto 0
  obtain ⟨b,g,w⟩ := Metric.eventually_nhds_iff.mp (t.eventually p)
  obtain ⟨r,u,v⟩ : ∃ r : ℚ≥0, 0 < (r:ℝ) ∧ (r:ℝ) < min b δ := by
    obtain ⟨q,l,j⟩ := exists_rat_btwn (lt_min g z)
    refine ⟨⟨q, by exact_mod_cast l.le⟩,?_,?_⟩
    · simpa using l
    · simpa using j
  refine ⟨r, by exact_mod_cast u, ?_⟩
  rw [v_fraction]
  obtain ⟨v₁,v₂⟩ := lt_min_iff.mp v
  exact w (y := (r:ℝ)) (by simpa [Real.dist_eq, abs_of_pos u]) _ v₂

variable [SlabLaw] [TariffLaw] [Price.InitialAPI]

lemma thin (a : T.Feasible C) (p : P.Complete)
    {d : Q.E} {q} (t : Q.desk.trivialOn d q) :
    SlidesThin (h.law.mark C).action (cash Q T m P a).home.P d q := by
  apply h.cast P a (fun _ b => SlidesThin (h.law.mark C).action b d q)
  apply (h.rich.slabs p).thin (h.rich.priced p).bench
  intro x hx z
  rw [h.cone] at hx
  obtain ⟨r,u,g⟩ := h.short (Q.shelter_translate (h.healthy.pos.mp hx).2.2 t z)
  exact ⟨r,u,_,_,h.moves _, h.shelter g,
    fun X k => (plays (T := T) (m := m) _).knock X
      (killed (h.law.mark C) _ X k)⟩

end Covenant

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter
