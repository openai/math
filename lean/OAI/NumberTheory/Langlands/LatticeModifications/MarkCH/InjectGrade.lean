module

public import OAI.NumberTheory.Langlands.LatticeModifications.Inject
public import OAI.NumberTheory.Langlands.AG.Op.Leads

/-! # Universal property at fixed grade -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.MarkCH
open CategoryTheory AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {σ : Equiv.Perm E}
    [ChowBM k] [MarkProper p k n E]
    [Finite E] [Biv (Space k)] [Good (pt k)]
    [ProperCancel (Space k)] [ChowPointAPI k]
    [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]
    {W M : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup M] [Module ℂ M]

/-- Together with `inject_grade`, `grade_le_inject`, `inject_expand`, `inject_translate`:
the universal property at a single grade. Extension is to the whole space, unique on
grade `-i` by `grade_le_inject`. -/
theorem fixed_grade (ρ : J p k n σ →* Module.End ℂ W)
    (w : List (Step n E)) (i : ℤ)
    (F : ∀ a, Op.graded (bounded p k σ w a).toPt i →+ (W →ₗ[ℂ] M))
    (expand : ∀ {a b} (h : a ≤ b) x (hx : Op.HasDegree x i),
      F b ⟨x.post (bounded.expand p k σ w h) rfl, hx.post _⟩ = F a ⟨x,hx⟩)
    (translate : ∀ {a b} {j : J p k n σ} (h : j.Allows a b) x (hx : Op.HasDegree x i) m,
      F b ⟨x.post (bounded.translate w h) rfl, hx.post _⟩ (ρ j m) = F a ⟨x,hx⟩ m) :
    ∃ L : MarkCH ρ w →ₗ[ℂ] M, ∀ a x (hx : Op.HasDegree x i) m,
      L (inject ρ x m) = F a ⟨x,hx⟩ m := by
  let P a : Op (bounded p k σ w a).toPt →ₗ[ℚ] Op.graded _ i :=
    (Op.partₗ bounded.proper.rep i).codRestrict _ (fun _ => Op.part_degree _ bounded.proper.rep i)
  have post {a b} (g : bounded p k σ w a ⟶ bounded p k σ w b) (x : Op (toPt _)) :
      P b (x.post g rfl) = ⟨(P a x).val.post g rfl, Op.HasDegree.post (P a x).property _⟩ :=
    Subtype.ext (Op.part_post _ (bounded.proper_in bounded.proper) bounded.proper.rep rfl i)
  let G : Family ρ w M :=
    { app := fun a => (F a).comp (P a).toAddMonoidHom
      expand := by
        intro a b h x
        change F _ (P _ _) = F _ (P _ _)
        rw [post]; exact expand ..
      translate := by
        intro a b j h x m
        change F _ (P _ _) _ = F _ (P _ _) _
        rw [post]; exact translate .. }
  refine ⟨G.lift, fun a x hx m => ?_⟩
  have eq : P a x = ⟨x,hx⟩ := Subtype.ext (hx.part_self bounded.proper.rep)
  rw [G.lift_inject, ← eq]; rfl

end OAI.NumberTheory.Langlands.LatticeModifications.MarkCH
