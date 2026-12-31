module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.OrbitAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Narrow
public import OAI.NumberTheory.Langlands.LatticeModifications.Stern.Split

import OAI.NumberTheory.Langlands.ATBasic
import OAI.NumberTheory.Langlands.ConcreteBasic
import OAI.NumberTheory.Langlands.DG.DMap.DMapExact
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Corner
import OAI.NumberTheory.Langlands.Cuts.CohExact
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.Price.IsIntegral.IntegralHeart
import OAI.NumberTheory.Langlands.Probe.Travel

/-!
# Reflection of periodic splitting

Shift corner as in Oriel, here to feed a positive grid to the Orbit rule.
Completeness needed only on the metal side.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stern

open _root_.CategoryTheory DG Probe Oriel Flight Filter

private theorem exact_period {C : TriCat.{0}} (P : Cuts C)
    {X Y : C} {d : X ⟶ Y} {e : Y ⟶ X} (s : Split C d e)
    {a : ℝ} (h : P.Ioc a (a+1) X) (k : P.Ioc a (a+1) Y) :
    ExactA (P.Hmap a d) (P.Hmap a e) := by
  obtain ⟨_,_,i,p,j,q,t,u,rfl,rfl⟩ := s
  obtain ⟨v,w⟩ := period_range P t.ext u.ext h k
  have r := P.Hmap_shortExact a t v.1 w.2
  rw [P.Hmap_comp, P.Hmap_comp, ExactA.epi_seq r.epic, ExactA.seq_mono r.monic]
  exact (P.Hmap_shortExact a u w.1 v.2).exact

private theorem samples_eq {A B : TriCat.{0}} {E : Ac.{0}}
    {f g : A ⥤ B} (hf : TriCat.Exact f) (hg : TriCat.Exact g)
    (H : AF B.ac E) (e : g = f) :
    Nonempty (AI (hf.af.seq H) (hg.af.seq H)) := by
  subst g
  exact ⟨.refl _⟩

-- Faster unification at composite samples.
set_option backward.isDefEq.lazyProjDelta false in
theorem split_reflect [OrbitAPI] [PricingAPI] [ComparisonAPI]
    {σ : Type} [Fintype σ] {d : σ → ℕ} {D : DGCat.{0}} [Stable D] {M : Metal}
    (j : Light D M d) (m : M.Good)
    (g : ∀ z ∈ upper, ∃ (Q : Price D.triCat) (r : ℝ), Light.Glows j Q z r)
    {X Y : D.Obj} {δ : X ⟶ Y} {ε : Y ⟶ X}
    (hs : ∀ᶠ x in atTop,
      M.ok ((j.eval x).obj X) ∧ M.ok ((j.eval x).obj Y) ∧
      Split M.C.triCat ((j.eval x).map δ) ((j.eval x).map ε)) :
    Split D.triCat δ ε := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp hs
  let := m.integral.iMeasured
  have h := m.integral.iMeasured_zeroth
  let H := M.price.coh (-1/2)
  let S : {p : Price M.C.triCat // p.Complete} := ⟨_,m.complete⟩
  -- Probe starting at a.
  let u : Zoom σ := ⟨1,a,fun _ => one_pos⟩
  have hu : (fun _ : σ => Complex.I) ∈ upper := fun _ => by simp
  have tk := j.exact.comp (u.display S d hu).exact
  refine OrbitAPI.orbit (s := corner j H a) m.complete h tk (fun x => ?_) ?_ δ ε ?_ ?_ ?_ ?_
  · -- Samples.
    refine samples_eq (sight_exact j (x+a)) (tk.comp (eval_exact _ _ _ x)) H ?_
    have ox : u.level x = x+a := by ext; simp [Zoom.level_apply,u]
    rw [← ox]
    exact congrArg (j.h ⋙ ·) (u.eval_res d M.C x)
  · -- Glowing prices suffice at the shifted parameter.
    intro τ ht
    have hw : (fun _ : σ => -1 + τ * Complex.I) ∈ upper := by intro; simp; exact ht
    have hi := u.symm.param_mem hw
    obtain ⟨_,_,gl⟩ := g _ hi
    have b := u.display S d hi
    rw [u.param_symm] at b
    exact ⟨_,(gl.shows m).display.trans b⟩
  · exact (corner_lit j h _ _ _).mpr fun _ hx => (ha _ (le_add_of_nonneg_left hx)).1
  · exact (corner_lit j h _ _ _).mpr fun _ hx => (ha _ (le_add_of_nonneg_left hx)).2.1
  · intro x hx
    obtain ⟨u,v,s⟩ := ha _ (le_add_of_nonneg_left hx)
    exact exact_period _ s u v
  · intro x hx
    obtain ⟨u,v,s⟩ := ha _ (le_add_of_nonneg_left hx)
    exact exact_period _ s.swap v u

end OAI.NumberTheory.Langlands.LatticeModifications.Stern
