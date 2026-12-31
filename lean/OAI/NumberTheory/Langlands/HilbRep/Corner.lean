module

public import OAI.NumberTheory.Langlands.HilbRep.Factor
public import OAI.NumberTheory.Langlands.HilbRep.PI.Alternation
public import OAI.NumberTheory.Langlands.HilbRep.Subrep
import OAI.NumberTheory.Langlands.HilbRep.PI.SeparateWords

/-!
# Finite corners and local constituents

Use a polynomial identity on the local group, extending to an external
factor and exploiting global irreducibility. Obtaining a finite rank
bound on cyclic subrepresentations suffices; no direct integrals.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.HilbRep

variable {H G : Type*} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G]

/-- A corner with polynomial identity. -/
structure Corner (σ : HilbRep H) (e : σ →L[ℂ] σ) : Prop where
  idem (x) : e (e x) = e x
  comm (z : σ →L[ℂ] σ) : (∀ g, Commute z (σ.ρ g)) → Commute z e
  identity : ∃ d : ℕ, ∀ g h : Fin d → H,
    PI.capelli (fun i => e * σ.ρ (g i) * e) (σ.ρ ∘ h) = 0

namespace Corner

def FiniteCompression (σ : HilbRep H) (e : σ →L[ℂ] σ) : Prop :=
  FiniteDimensional ℂ (Submodule.span ℂ (Set.range (fun h => e * σ.ρ h * e)))

omit [TopologicalSpace H] [TopologicalSpace G] in
private theorem split {i : H →* G} (hf : IsFactor i) (g : G) :
    ∃ (h : H) (z : G), g = i h * z ∧ ∀ a, Commute z (i a) := by
  obtain ⟨h,hh⟩ := hf g
  refine ⟨h,(i h)⁻¹ * g,by simp,?_⟩
  intro a
  rw [Commute, SemiconjBy, mul_assoc, hh]
  simp [mul_assoc]

theorem finiteCompression_factor {π : HilbRep G} {i : H →* G} {hc : Continuous i}
    {e : π →L[ℂ] π} (he : Corner (π.comp i hc) e)
    (hf : IsFactor i) (hi : π.Irred) (hu : π.Unitary) :
    FiniteCompression (π.comp i hc) e := by
  let x (h : H) : π →L[ℂ] π := e * π.ρ (i h) * e
  change FiniteDimensional ℂ (Submodule.span ℂ (Set.range x))
  obtain ⟨b,hb,hsp,hl⟩ := exists_linearIndependent ℂ (Set.range x)
  rw [← hsp]
  apply FiniteDimensional.span_of_finite
  by_contra hinf
  have : Infinite b := Set.infinite_coe_iff.mpr hinf
  obtain ⟨d,hid⟩ := he.identity
  let v : Fin d ↪ b := Fin.valEmbedding.trans (Infinite.natEmbedding b)
  choose g hg using fun j => hb (v j).property
  have h : LinearIndependent ℂ (fun j => x (g j)) :=
    (funext hg).symm ▸ hl.comp v v.injective
  refine PI.dependent hi hu _ ?_ h
  intro a
  choose k z eq hz using fun j => split hf (a j)
  have hy j h : Commute (π.ρ (z j)) (π.ρ (i h)) := (hz j h).map _
  have hx j h : Commute (π.ρ (z j)) (x h) := by
    have hc : Commute (π.ρ (z j)) e := he.comm _ (hy j)
    exact (hc.mul_right (hy j h)).mul_right hc
  have heq : π.ρ ∘ a = fun j => π.ρ (i (k j)) * π.ρ (z j) :=
    funext fun j => by rw [Function.comp_apply, eq, map_mul]
  have : PI.capelli (fun j => x (g j)) (fun j => π.ρ (i (k j))) = 0 := hid g k
  rw [heq, PI.capelli_extend (fun j => x (g j)) (fun j => π.ρ (i (k j)))
    (fun j => π.ρ (z j)) (fun _ _ => hx _ _) (fun _ _ => hy _ _), this, zero_mul]

variable {σ : HilbRep H} {e : σ →L[ℂ] σ}

theorem finiteCompression (he : Corner σ e) (hi : σ.Irred) (hu : σ.Unitary) :
    FiniteCompression σ e :=
  finiteCompression_factor (i := MonoidHom.id H) (hc := continuous_id) he
    (fun g => ⟨g, fun h => by simp⟩) hi hu

private def part (e : σ →L[ℂ] σ) (x : σ) : Submodule ℂ σ :=
  (Subrep.cyclic x).S ⊓ e.range

private theorem finite_part (he : Corner σ e) (hc : FiniteCompression σ e)
    {x : σ} (hx : x ∈ e.range) :
    FiniteDimensional ℂ (part e x) := by
  obtain ⟨v, rfl⟩ := hx
  let S := Submodule.span ℂ (Set.range (fun h => e * σ.ρ h * e))
  have : FiniteDimensional ℂ S := hc
  let T := S.map (ContinuousLinearMap.apply ℂ σ v).toLinearMap
  have h : σ.cyclic (e v) ≤ T.comap e.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact ⟨_, Submodule.subset_span ⟨g,rfl⟩, rfl⟩
  have h' : (Subrep.cyclic (e v)).S ≤ T.comap e.toLinearMap :=
    SetLike.coe_subset_coe.mp (closure_minimal (SetLike.coe_subset_coe.mpr h)
      (T.closed_of_finiteDimensional.preimage e.continuous))
  refine Submodule.finiteDimensional_of_le (S₂ := T) ?_
  rintro _ ⟨hy, u, rfl⟩
  change e u ∈ T
  rw [← he.idem]
  exact h' hy

theorem finite_range (he : Corner σ e) (hi : σ.Irred) (hu : σ.Unitary) :
    FiniteDimensional ℂ e.range := by
  rcases eq_or_ne e.range ⊥ with h|h
  · rw [h]; infer_instance
  obtain ⟨x,hx,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have ht : (Subrep.cyclic x).S = ⊤ :=
    Submodule.dense_iff_topologicalClosure_eq_top.mp (hi.dense_cyclic hn)
  have hpart : part e x = e.range := by rw [part, ht, top_inf_eq]
  rw [← hpart]
  exact he.finite_part (he.finiteCompression hi hu) hx

/-- A nonzero finite compression corner gives a local constituent. -/
theorem constituent (he : Corner σ e) (hc : FiniteCompression σ e)
    (hu : σ.Unitary) (hne : e ≠ 0) :
    ∃ B : Subrep σ, B.rep.Irred := by
  classical
  have H : ∃ n, ∃ x ∈ e.range, x ≠ 0 ∧ Module.finrank ℂ (part e x) = n := by
    obtain ⟨x,hx⟩ : ∃ x, e x ≠ 0 := by
      by_contra! h
      exact hne (ContinuousLinearMap.ext h)
    exact ⟨_,e x,⟨_,rfl⟩,hx,rfl⟩
  obtain ⟨x,hx,hn,hmin⟩ := Nat.find_spec H
  have hm := Subrep.mem_cyclic x
  have : FiniteDimensional ℂ (part e x) := he.finite_part hc hx
  refine ⟨Subrep.cyclic x, Subrep.irred_of_minimal _ ?_ ?_⟩
  · intro h
    rw [h] at hm
    exact hn hm
  intro B hb hne
  let p := B.emb.toContinuousLinearMap ∘L B.proj
  have hn : p x ≠ 0 := by
    intro h
    have hz : B.proj x = 0 := B.emb.injective (h.trans (map_zero _).symm)
    have ho : B ≤ B.orthogonal hu := hb.trans
      ((B.orthogonal hu).cyclic_le (Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hz))
    apply hne
    refine le_bot_iff.mp fun z hz => ?_
    exact inner_self_eq_zero.mp ((show z ∈ B.Sᗮ from ho hz) z hz)
  have hp : p x ∈ e.range := by
    have h : Commute p e := he.comm _ fun g => ContinuousLinearMap.ext
      ((B.intertwines_emb.comp (B.intertwines_proj hu)) g)
    obtain ⟨v, hv⟩ := hx
    exact ⟨p v, (DFunLike.congr_fun h.symm.eq v).trans (congrArg p hv)⟩
  have hs : Subrep.cyclic (p x) ≤ B := B.cyclic_le (B.emb_mem _)
  have h : part e (p x) = part e x :=
    Submodule.eq_of_le_of_finrank_le (inf_le_inf (hs.trans hb) le_rfl)
      (hmin.le.trans (Nat.find_min' H ⟨p x, hp, hn, rfl⟩))
  have : x ∈ part e (p x) := h.ge ⟨hm,hx⟩
  exact B.cyclic_le (hs this.1)

end Corner
end OAI.NumberTheory.Langlands.HilbRep
