module

public import OAI.NumberTheory.Langlands.ArchIndTower
public import OAI.NumberTheory.Langlands.ArchIndRegular
import OAI.NumberTheory.Langlands.Blocks.Reindex
import OAI.NumberTheory.Langlands.Blocks.PrincipalStages
import OAI.NumberTheory.Langlands.TensorRep
import OAI.NumberTheory.Langlands.GNS

/-!
# Induction in stages: degenerate cases and completion of the proof

In the singleton case, to get back a representation isometrically,
we need the action of the maximal compact already isometric on it.
-/

open scoped InnerProductSpace

noncomputable section

namespace OAI.NumberTheory.Langlands

namespace Blocks

variable {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
  {K : Type} [NontriviallyNormedField K]

section
variable [Subsingleton ι]

public lemma lower_all (g : MGL n K) : g ∈ s.lower K :=
  s.mem_lower_iff_contragredient.mpr (s.mem_parabolic.mpr fun _ _ h =>
    (h.ne (Subsingleton.elim ..)).elim)

variable [LocalFld K]

public lemma half_all (p : s.lower K) : (s.lowerSpec K).half p = 1 := by
  have h (i j : ι) : ¬i < j := fun h => h.ne (Subsingleton.elim ..)
  simp [lowerSpec_half, delta_apply, h]

open HilbRep

variable [IsArch K] [HasArchInd]

local notation "S" => lowerSpec s K

lemma iso_full {τ : HilbRep (∀ i, MGL (s.size i) K)} {π : HilbRep (MGL n K)}
    (e : τ ≃ₗᵢ[ℂ] π)
    (he : ∀ p : s.lower K, ∀ v, e (τ.ρ (s.lowerProj p) v) = π.ρ p (e v))
    (hK : ∀ (k : MGL.maxK n K) x, ‖π.ρ k x‖ = ‖x‖) :
    (s.lowerInd τ).IsIso π := by
  let F (f : (S).sections τ) := e (f.val 1)
  have hf (f : (S).sections τ) g : e (f.val g) = π.ρ g (F f) := by
    let p : s.lower K := ⟨g, s.lower_all g⟩
    have h := f.property.2 p 1
    rw [mul_one, half_all, Complex.ofReal_one, one_smul] at h
    exact (congrArg e h).trans (he p _)
  have hs : Function.Surjective F := by
    intro v
    refine ⟨⟨fun g => e.symm (π.ρ g v), e.symm.continuous.comp (π.continuous_ρ v),
        fun p g => ?_⟩, ?_⟩
    · apply e.injective
      rw [half_all, Complex.ofReal_one, one_smul]
      dsimp only
      rw [lowerSpec_proj, he, e.apply_symm_apply, e.apply_symm_apply, map_mul]; rfl
    · change e (e.symm (π.ρ 1 v)) = _
      rw [e.apply_symm_apply, map_one]; rfl
  refine isIso_of_gram ((S).encode τ) F
    (((S).compactModel _).dense.mono Submodule.subset_span)
    (hs.denseRange.mono Submodule.subset_span) ?_ ?_
  · intro f f'
    have := (S).compact
    borelize ((S).K : Type)
    rw [((S).compactModel _).inner_eq, (S).kMean_eq]
    have hi (k : (S).K) :
        ⟪f.val k, f'.val k⟫_ℂ = ⟪F f, F f'⟫_ℂ := by
      rw [← e.inner_map_map, hf, hf]
      let L : π →ₗᵢ[ℂ] π := ⟨(π.ρ k).toLinearMap, hK k⟩
      exact L.inner_map_map _ _
    simp [hi]
  · intro g f
    exact ⟨_, (S).encode_shift _ g f, by change e (f.val (1*g)) = _; rw [one_mul, hf]⟩

end

open HilbRep

variable [LocalFld K] [IsArch K] [HasArchInd]

lemma empty [IsEmpty ι] (τ : ∀ i, HilbRep (MGL (s.size i) K)) :
    (s.parInd τ).IsIso (HilbRep.trivial _) := by
  obtain ⟨e,he⟩ := isIso_tensor_empty τ
  exact s.iso_full (τ := tensor τ) (π := HilbRep.trivial _) e (fun p v => he _ v)
    (fun _ _ => rfl)

section

variable [Unique ι]

abbrev single (n : ℕ) (ι : Type) [Fintype ι] [LinearOrder ι] [Unique ι] : Blocks n ι :=
  ⟨fun _ => n, by simp⟩

lemma unique (τ : ∀ i, HilbRep (MGL (s.size i) K))
    (π : HilbRep (MGL n K))
    (h : ∀ i, (⟨_, τ i⟩ : Σ k, HilbRep (MGL k K)) = ⟨n, π⟩)
    (hK : ∀ (k : MGL.maxK n K) x, ‖π.ρ k x‖ = ‖x‖) :
    (s.parInd τ).IsIso π := by
  let t := single n ι
  have hs : s = t := Blocks.ext (funext fun i => congrArg Sigma.fst (h i))
  subst s
  have ht : τ = fun _ => π := funext fun i => eq_of_heq (Sigma.mk.inj (h i)).2
  subst τ
  obtain ⟨e, he⟩ := isIso_tensor_singleton (fun _ : ι => π) default
  refine t.iso_full e (fun p v => ?_) hK
  have hc (x : Fin n) : t.coord default x = x := by
    apply Fin.ext; rw [val_coord]; simp [offset]
  have eqn : t.lowerProj p default = p.val := by
    ext x y; rw [lowerProj_apply, hc, hc]
  exact (he _ v).trans (congrArg (fun g => π.ρ g (e v)) eqn)

end

end Blocks

public theorem HasArchTower.of_regular [HasLowerRegular] [CanInduct] : HasArchTower :=
  letI := HasArchInd.of_regular
  { towerProps := fun s _ => {
      parInd_iso := fun τ τ' h =>
        (s.lowerSpec _).ind_isIso (HilbRep.isIso_tensor τ τ' h)
      parInd_empty := fun τ => s.empty τ
      parInd_singleton := fun τ => s.unique τ
      parInd_reindex := fun t τ τ' e => t.parInd_iso_reindex e s τ τ'
      parInd_stages := fun t τ => s.parInd_stages_iso t τ
      principal_stages := fun χ => s.principal_stages χ
    } }

end OAI.NumberTheory.Langlands
