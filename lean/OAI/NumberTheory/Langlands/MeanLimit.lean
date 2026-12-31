module

public import OAI.NumberTheory.Langlands.Mean.Mass
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
Constructing means: extend from bounded functions; ultrafilter limits.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Mean

open Set Filter Topology

variable {α β : Type*}

/-- Construct a mean given its values on bounded functions. -/
lemma exists_extend (v : (α → ℝ) → ℝ)
    (v_add : ∀ ⦃f g⦄, HasBound f → HasBound g →
      v (fun x ↦ f x + g x) = v f + v g)
    (v_mul : ∀ ⦃f⦄, HasBound f → ∀ c, v (fun x ↦ c * f x) = c * v f)
    (v_const : ∀ c, v (fun _ ↦ c) = c)
    (v_mono : ∀ ⦃f g⦄, HasBound f → HasBound g → (∀ x, f x ≤ g x) → v f ≤ v g) :
    ∃ μ : Mean α, ∀ f, HasBound f → μ f = v f := by
  let B : Submodule ℝ (α → ℝ) :=
    { carrier := {f | HasBound f}
      zero_mem' := HasBound.const (α := α) (0 : ℝ)
      add_mem' := fun {a b} h k ↦ HasBound.add (f := a) (g := b) h k
      smul_mem' := fun c f h ↦ HasBound.const_mul (f := f) h c }
  let L : B →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ v f.val
      map_add' := fun f g ↦ v_add f.prop g.prop
      map_smul' := fun c f ↦ v_mul f.prop c }
  obtain ⟨M, hM⟩ := L.exists_extend
  have h (f : α → ℝ) (hf : HasBound f) : M f = v f := DFunLike.congr_fun hM ⟨f, hf⟩
  exact ⟨{ toLinearMap := M
           const' := fun c ↦ (h _ (.const c)).trans (v_const _)
           mono' := fun hf hg hfg ↦ (h _ hf).le.trans ((v_mono hf hg hfg).trans (h _ hg).ge) }, h⟩

lemma _root_.OAI.NumberTheory.Langlands.HasBound.tendsto_ultra [PseudoMetricSpace β] [ProperSpace β] [Nonempty β]
    {f : α → β} (hf : HasBound f) (u : Ultrafilter α) :
    Tendsto f u (𝓝 (limUnder u f)) := by
  apply tendsto_nhds_limUnder
  have h : (u.map f : Filter β) ≤ 𝓟 (closure (range f)) :=
    le_principal_iff.mpr <| mem_map.mpr <|
      Eventually.of_forall (fun _ ↦ subset_closure (mem_range_self _))
  obtain ⟨b, -, hb⟩ := isCompact_iff_ultrafilter_le_nhds.mp
    hf.isBounded_range.isCompact_closure _ h
  exact ⟨b, hb⟩

variable (u : Ultrafilter α)

private lemma exists_ultra : ∃ μ : Mean α, ∀ f, HasBound f → μ f = limUnder u f := by
  refine exists_extend (limUnder (u : Filter α)) ?_ ?_ ?_ ?_
  · exact fun _ _ hf hg ↦ ((hf.tendsto_ultra u).add (hg.tendsto_ultra u)).limUnder_eq
  · exact fun _ hf c ↦ ((hf.tendsto_ultra u).const_mul c).limUnder_eq
  · exact fun _ ↦ tendsto_const_nhds.limUnder_eq
  · exact fun _ _ hf hg ↦ le_of_tendsto_of_tendsto' (hf.tendsto_ultra u) (hg.tendsto_ultra u)

/-- Mean of an ultrafilter. -/
def ultra : Mean α := (exists_ultra u).choose

lemma ultra_apply {f : α → ℝ} (hf : HasBound f) : ultra u f = limUnder u f :=
  (exists_ultra u).choose_spec _ hf

lemma tendsto_ultra {f : α → ℝ} (hf : HasBound f) : Tendsto f u (𝓝 (ultra u f)) := by
  rw [ultra_apply u hf]
  exact hf.tendsto_ultra u

@[simp] lemma ae_ultra : (ultra u).ae = (u : Filter α) := by
  refine u.unique ?_
  intro s hs
  rw [mem_ae, mass]
  apply tendsto_nhds_unique (tendsto_ultra u ((HasBound.const _).indicator _))
  exact tendsto_const_nhds.congr' (mem_of_superset hs fun _ hx ↦ (indicator_of_mem hx _).symm)

/-- Ultralimit of means (weak-star). -/
@[expose] def lim (k : α → Mean β) : Mean β := (ultra u).bind k

lemma lim_apply (k : α → Mean β) {f : β → ℝ} (hf : HasBound f) :
    lim u k f = limUnder u (fun i ↦ k i f) := ultra_apply u (hf.mean k)

lemma tendsto_lim (k : α → Mean β) {f : β → ℝ} (hf : HasBound f) :
    Tendsto (fun i ↦ k i f) u (𝓝 (lim u k f)) :=
  tendsto_ultra u (hf.mean k)

lemma tendsto_mass_lim (k : α → Mean β) (s : Set β) :
    Tendsto (fun i ↦ (k i).mass s) u (𝓝 ((lim u k).mass s)) :=
  tendsto_lim u k ((HasBound.const _).indicator s)

lemma ae_lim {k : α → Mean β} {p : β → Prop}
    (h : ∀ᶠ i in (u : Filter α), ∀ᶠ x in (k i).ae, p x) :
    ∀ᶠ x in (lim u k).ae, p x :=
  ae_bind _ (by rwa [ae_ultra])

end OAI.NumberTheory.Langlands.Mean
