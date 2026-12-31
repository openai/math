module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.Wire.WireBasic
import OAI.NumberTheory.Langlands.FRep.IsContinuous.StableBasis
import OAI.NumberTheory.Langlands.Baire

/-!
# Existence and descent of wires

Choose a valid wire over the full algebraic coefficient closure by a stable basis.
Then any such wire descends to sufficiently large finite coefficients
(in the sense of any complete subfield containing a certain finite set).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData

open LinearAlgebra.Langlands.MatrixTape Module

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
  {S : OpenSubgroup (AbsGal ℚ)} {d : ProbeData ι S}

/-- Preliminary wire over the algebraic closure. -/
theorem Basic.exists_wire (hd : d.Basic) :
    ∃ w : d.Wire (QpBar ℓ), w.Valid (RingHom.id _) := by
  choose e he using fun i =>
    (hd.continuous i).exists_stable_basis (ι := Fin (d.size i)) (Module.finBasis _ _)
  let ρ : S →* Blocks d.size (QpBar ℓ) := {
    toFun := fun g i => LinearMap.toMatrix (e i) (e i) ((d.V i).ρ g)
    map_one' := funext fun i => by dsimp; rw [map_one, LinearMap.toMatrix_one]
    map_mul' := fun g g' => funext fun i => by rw [Pi.mul_apply]; rw [map_mul, LinearMap.toMatrix_mul]
  }
  let w : d.Wire (QpBar ℓ) :=
    ⟨ρ, fun p g i => ι.symm (d.coldCoeff p g i), fun p g i => ι.symm (d.hotCoeff p g i)⟩
  refine ⟨w, isometry_id, ?_, ?_, fun i => ⟨e i, fun _ => rfl⟩,
    fun _ _ _ => ι.apply_symm_apply _, fun _ _ _ => ι.apply_symm_apply _⟩
  · intro g
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    rintro ⟨i, j, k⟩
    exact he i g j k
  · exact continuous_pi fun i => (hd.continuous i).matrix (e i)

namespace Wire

private lemma finite_seed (E : IntermediateField ℚ_[ℓ] (QpBar ℓ))
    [FiniteDimensional ℚ_[ℓ] E] :
    ∃ A : Set (QpBar ℓ), A.Finite ∧ ∀ F : Subfield (QpBar ℓ), IsClosed (F : Set (QpBar ℓ)) →
      A ⊆ (F : Set (QpBar ℓ)) → ∀ x, x ∈ E → x ∈ F := by
  let e := Module.finBasis ℚ_[ℓ] E
  refine ⟨Set.range (fun i => (e i : QpBar ℓ)), Set.finite_range _, fun F hF h x hx => ?_⟩
  have hb (a : ℚ_[ℓ]) : algebraMap ℚ_[ℓ] (QpBar ℓ) a ∈ F := by
    refine (Padic.denseRange_ratCast ℓ).induction_on a ?_ ?_
    · exact hF.preimage (continuous_algebraMap ..)
    · intro q
      rw [map_ratCast]
      exact SubfieldClass.ratCast_mem F _
  let y : E := ⟨x, hx⟩
  change E.val y ∈ F
  rw [← e.sum_repr y, map_sum]
  apply sum_mem
  intro i _
  rw [Algebra.smul_def, map_mul, AlgHom.commutes]
  exact F.mul_mem (hb _) (h ⟨i, rfl⟩)

variable {w : d.Wire (QpBar ℓ)}

private lemma seed_block (hw : w.Valid (RingHom.id _)) (hd : d.Basic) (i) :
    ∃ A : Set (QpBar ℓ), A.Finite ∧ ∀ F : Subfield (QpBar ℓ), IsClosed (F : Set (QpBar ℓ)) →
      A ⊆ (F : Set (QpBar ℓ)) → ∀ g j k, w.rho g i j k ∈ F := by
  obtain ⟨e, he⟩ := hw.basis i
  obtain ⟨E, _, hE⟩ := (hd.continuous i).exists_finite_matrix ℚ_[ℓ] e
  obtain ⟨A, hA, ha⟩ := finite_seed E
  refine ⟨A, hA, fun F hc h g j k => ha F hc h _ ?_⟩
  specialize hE g j k
  rw [he] at hE
  exact hE

private lemma down {L : Type} [NormedField L] {σ : L →+* QpBar ℓ}
    (hr : ∀ g i j k, w.rho g i j k ∈ Set.range σ)
    (ha : ∀ p g i, w.α p g i ∈ Set.range σ)
    (hb : ∀ p g i, w.β p g i ∈ Set.range σ) :
    ∃ v : d.Wire L, v.map σ = w := by
  obtain ⟨ρ, hρ⟩ := exists_rep_down w.rho σ σ.injective hr
  choose a ha' using ha
  choose b hb' using hb
  exact ⟨⟨ρ, a, b⟩, ext hρ
    (funext fun _ => funext fun _ => funext fun _ => ha' ..)
    (funext fun _ => funext fun _ => funext fun _ => hb' ..)⟩

/-- Any valid wire over the algebraic closure descends given finitely
many coefficient elements. -/
theorem Valid.exists_down (hw : w.Valid (RingHom.id _)) (hd : d.Basic) :
    ∃ A : Set (QpBar ℓ), A.Finite ∧
      ∀ (L : Type) [NormedField L] [CompleteSpace L] (σ : L →+* QpBar ℓ),
        Isometry σ → A ⊆ Set.range σ →
        ∃ v : d.Wire L, v.Valid σ ∧ v.map σ = w := by
  choose R hR hr using seed_block hw hd
  let ac p i := Set.range (fun g => w.α p g i)
  let bc p i := Set.range (fun g => w.β p g i)
  have hac p i : (ac p i).Finite :=
    ((hw.lc_α hd p).comp (fun x => x i)).range_finite
  have hbc p i : (bc p i).Finite :=
    ((hw.lc_β hd p).comp (fun x => x i)).range_finite
  refine ⟨(⋃ i, R i) ∪ (⋃ p, ⋃ i, ac p i ∪ bc p i),
    (Set.finite_iUnion hR).union (Set.finite_iUnion fun _ =>
      Set.finite_iUnion fun _ => (hac ..).union (hbc ..)), ?_⟩
  intro L _ _ σ hσ h
  have hr' (i) : ∀ g j k, w.rho g i j k ∈ Set.range σ :=
    hr i σ.fieldRange hσ.isClosedEmbedding.isClosed_range
      (fun _ hx => h (Or.inl (Set.mem_iUnion.mpr ⟨i, hx⟩)))
  have hc (p i) : ac p i ∪ bc p i ⊆ Set.range σ :=
    fun _ hx => h (Or.inr (Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨i, hx⟩⟩))
  obtain ⟨v, hv⟩ := down (w := w) (σ := σ)
    (fun g i => hr' i g)
    (fun p g i => hc p i (Or.inl ⟨g, rfl⟩))
    (fun p g i => hc p i (Or.inr ⟨g, rfl⟩))
  exact ⟨v, Valid.of_map (hv.symm ▸ hw) hσ, hv⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.Wire
