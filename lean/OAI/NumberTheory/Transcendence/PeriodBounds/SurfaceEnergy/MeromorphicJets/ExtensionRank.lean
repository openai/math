module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.DiskPositions
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.Multipliers

/-!
# Rank by meromorphic extension
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

open MatrixApprox
open Line
open Real (exp log)

variable [IsSurface S] {x : S} {z : ℂ}
variable {L : Line S} {f g h : S → ℂ}
variable {ι : Type} {P : ι ⊕ ι → Port S} {s : Seed S (ι ⊕ ι)}
variable {δ η : ℂ} {m n l : ℕ}

open scoped Kronecker

variable [Fintype ι] [DecidableEq ι]
variable {ρ : Type} [Fintype ρ] [DecidableEq ρ]

structure Weft (s : Seed S (ι ⊕ ι)) (P : ι ⊕ ι → Port S)
    (E : Divs S) (δ η : ℂ) {l m : ℕ}
    (v : ι × Fin l → ℂ) (w : ι × Fin m → ℂ) (f : S → ℂ) : Prop where
  away (x : S) (hx : ∀ i, x ≠ place (P (.inl i)) δ) : s.line.Low f x (-E x)
  low i : s.line.Low f (place (P (.inl i)) δ) (-l)
  neg (i : ι × Fin l) : s.MC P (.inl i.1) δ (-i.2.val-1) f = v i
  pos (i : ι × Fin m) : s.MC P (.inr i.1) η i.2.val f = w i

lemma weave_mul {a b c : Type} [Fintype b] (A : Matrix a b ℂ)
    (B : Matrix (ρ × b) c ℂ) (r : ρ) (i : a) (k : c) :
    (((1 : Matrix ρ ρ ℂ) ⊗ₖ A) * B) (r,i) k = ∑ j, A i j * B (r,j) k := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type_right]
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul]

namespace Sound

variable [CompactSpace S] (H : Sound s P)
  {E : Divs S} (he : ∀ x, 0 ≤ E x) (hδ : ‖δ‖ ≤ 1) (hη : ‖η‖ ≤ 1)
include H he hδ hη

-- Like Trap.via_mix, here modulo a pole allowance.
lemma fray {v : ι × Fin l → ℂ} {w : ι × Fin m → ℂ} (hf : Weft s P E δ η v w f) :
    ∃ g : (s.line.twist E).globals, ∀ i : ι × Fin m,
      s.MC P (.inr i.1) η i.2.val g.val = w i - ∑ j, s.sweep P η δ m l i j * v j := by
  let g := f - ∑ j : ι × Fin l, v j • s.column P (.inl j.1) δ j.2
  have hg (x) : (s.line.twist E).Safe g x := by
    have bound : -E x ≤ 0 := neg_nonpos.mpr (he x)
    rw [twist_safe]
    by_cases hx : ∀ i, x ≠ place (P (.inl i)) δ
    · exact (hf.away x hx).sub (low_sum fun j _ =>
        ((((H.col _ hδ _).2 x (hx j.1)).safe.mono bound).smul _))
    push Not at hx
    obtain ⟨i,rfl⟩ := hx
    have low : s.line.Low g (place (P (.inl i)) δ) (-l) :=
      (hf.low i).sub (low_sum fun j _ => ((H.col_low _ hδ _ _).mono (by omega)).smul _)
    refine (low.mero.low_iff (H.ch _ hδ) (H.fr _ hδ)).mpr fun k hk => ?_
    by_cases h : k < -l
    · exact low.zero (H.ch _ hδ) (H.fr _ hδ) h
    let a : ι × Fin l := (i,⟨(-k-1).toNat,by omega⟩)
    change s.MC P (.inl a.1) δ k g = _
    rw [show k = -(a.2.val : ℤ)-1 by simp [a]; omega]
    simp [g,hf.neg,H.col_neg _ _ hδ, ← Fin.ext_iff, ← Prod.ext_iff]
  refine ⟨⟨_,fun x => (hg x).mend⟩, fun i => ?_⟩
  rw [Seed.MC, cf_congr (H.ch _ hη) (hg _).mero.mend_eq]
  change s.MC _ _ _ _ (_ - _) = _
  rw [map_sub, map_sum, hf.pos]
  exact congrArg (w i - ·) (Finset.sum_congr rfl fun _ _ =>
    (map_smul _ _ _).trans (mul_comm ..))

lemma warp {β : Type} [Fintype β]
    (X : Matrix (ρ × ι × Fin l) β ℂ) (Y : Matrix (ρ × ι × Fin m) β ℂ)
    (h : ∀ r b, ∃ f, Weft s P E δ η (fun i => X (r,i) b) (fun i => Y (r,i) b) f) :
    (Y - ((1 : Matrix ρ ρ ℂ) ⊗ₖ s.sweep P η δ m l) * X).rank ≤
      Module.finrank ℂ (s.line.twist E).globals * Fintype.card ρ := by
  let G := (s.line.twist E).globals
  let T : (ρ → G) →ₗ[ℂ] (ρ × ι × Fin m → ℂ) :=
    LinearMap.pi fun (r,i,k) => (s.MC P (.inr i) η k.val).comp
      (G.subtype.comp (LinearMap.proj r))
  have : FiniteDimensional ℂ G := finite_globals _
  have ht := T.finrank_range_le
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    smul_eq_mul,mul_comm] at ht
  rw [Matrix.rank_eq_finrank_span_cols]
  refine (Submodule.finrank_mono (Submodule.span_le.mpr ?_)).trans ht
  rintro _ ⟨b,rfl⟩
  choose g hg using fun r => H.fray he hδ hη (h r b).choose_spec
  refine ⟨g, funext ?_⟩
  rintro ⟨r,i⟩
  rw [Matrix.col_apply, Matrix.sub_apply, weave_mul]
  exact hg r i

end Sound

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
