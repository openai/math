module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark.Prism
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clearance
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark.Source
import OAI.NumberTheory.Langlands.AG.ChartedDimension

/-! An isolated-at-center map between meadow charts
lifts through the center on algebraically closed fields. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark

open _root_.CategoryTheory AG Space Set

variable {G : Ground} [ChartDimAPI G.k] [Clearance G] {ι : Type} [Fintype ι]
  {X Y : Space G.k} {K : Type} [Field K] [Algebra G.k K]

lemma flood [IsAlgClosed K] (hp : Prism G)
    (hx : PerfectQP X) (hy : PerfectQP Y)
    {r : X ⟶ G.meadow ι} {p : Y ⟶ G.meadow ι}
    (hr : OpenImm r) (hp' : OpenImm p)
    {m : Y ⟶ X} {c : pt G.k ⟶ Y} (hm : IsolatedAt m c)
    (x : X (CommAlgCat.of G.k K)) (h : point x ⊥ ≤ ptMap m (bpt c)) :
    ∃ y, m.app y = x ∧ point y ⊥ ≤ bpt c := by
  let C : Y (baseAlg G.k) := c.app ()
  have cen : bpt c = point C ⊥ := ptMap_point ..
  let j := prod.lift (𝟙 X) (toPt X ≫ c)
  let f : X ×ₛ Y ⟶ G.meadow ι := prod.fst ≫ r
  let g : X ×ₛ Y ⟶ G.meadow ι := prod.snd ≫ m ≫ r
  let pair : (X ×ₛ Y) (baseAlg G.k) := (m.app C,C)
  obtain ⟨u,us,ue,ud⟩ := Clearance.free hx.charted hp' (ptMap j (point x ⊥))
  have uu : ptMap prod.fst (ptMap j (point x ⊥)) = point x ⊥ := by
    rw [← ptMap_comp,prod.lift_fst,ptMap_id]
  rw [uu] at ue ud
  rw [cen,ptMap_point] at h
  have up : u ≤ point pair ⊥ := le_trans us (by
    have e := ptMap_mono j h
    rw [ptMap_point j (m.app C)] at e
    exact e)
  have pq := hx.prod hy
  obtain ⟨z,ez,uz,zp,zd⟩ := hp pq.charted f g up ((panel_zero (K := G.k) _ _ pair).mpr rfl)
  let w := ptMap prod.snd z
  have wc : w ≤ bpt c := (ptMap_mono prod.snd zp).trans (by rw [ptMap_point,cen]; exact le_refl _)
  have xz : point x ⊥ ≤ ptMap prod.fst z := by rw [← ue]; exact ptMap_mono prod.fst uz
  let j' := prod.lift m (𝟙 Y)
  have graph : ptMap j' w = z := by
    obtain ⟨L,_,_,_,_,s,e⟩ := source pq.locallyFiniteExpansion z
    have := charP_of_injective_algebraMap (algebraMap G.k L).injective G.p
    have := hr.mono
    have e' : j'.app (prod.snd.app s) = s := Prod.ext (app_injective r ((panel_zero f g s).mp
      (e.symm ▸ ez)).symm) rfl
    change ptMap j' (ptMap prod.snd z) = _
    rw [← e,ptMap_point,ptMap_point,e']
  rw [← graph,← ptMap_comp,prod.lift_fst] at xz
  obtain ⟨_,hu,iu,qu⟩ := Clearance.qf hy.charted hx.charted hm
  have pb : IsPullback (𝟙 Y) m m (𝟙 X) := .of_horiz_isIso ⟨by simp⟩
  have eq : dimCl w = dimCl (ptMap m w) := le_antisymm (qu hx.charted pb w
    (by rw [ptMap_id]; exact Specializes.mem_open wc hu iu))
    (hy.charted.dimCl_map_le hx.charted _ _)
  have le : dimCl (point x ⊥) ≤ dimCl (ptMap m w) :=
    calc _ ≤ dimCl z := (ENat.add_le_add_iff_right (by simp)).mp (ud.trans zd)
         _ ≤ dimCl w := graph ▸ hy.charted.dimCl_map_le pq.charted j' w
         _ = _ := eq
  have := hx.charted.t0
  have eqp : point x ⊥ = ptMap m w := by
    by_contra! hne
    exact le.not_gt (strict hx.locallyFiniteExpansion (lt_of_le_of_ne xz hne))
  obtain ⟨y,ey,a⟩ := liftDim hy.locallyFiniteExpansion hx.locallyFiniteExpansion m w eq x eqp
  exact ⟨y,a,ey.symm ▸ wc⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark
