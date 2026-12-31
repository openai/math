module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Sheets
public import OAI.NumberTheory.Langlands.CoinvAPI
public import OAI.NumberTheory.Langlands.IntegralAPI
public import OAI.NumberTheory.Langlands.RawAPI
import OAI.ArithmeticGeometry.Langlands.PlusSt.DescendRaw
import OAI.ArithmeticGeometry.Langlands.PEmbeddingSurjective

/-!
# Anchoring the period sheets in local WD theory
-/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open Analysis.Langlands ArithmeticGeometry.Langlands

open LocalWeil PlusSt WeilDegree LinearAlgebra.Langlands.Descend Module _root_.Filter

theorem moorAccess : MoorAccess :=
  fun _ _ _ _ => Moor.exists_of_surjective pEmbeddingRes_surjective

variable [FF.Theory]

/-- Check for a period sheet. -/
def rawCheck : LocalCheck where
  check p _ _ _ _ _ base f K _ _ _ d A Φ N :=
    ∃ _ : NormedAlgebra ℚ_[p] K, ∃ w : ℕ, ∃ F : BoxMat d K,
      F ^ f = Φ ∧ Nonempty (RawFrame w F N (fun g => base.galMap g) A)

variable [PeriodRings] [LocalWDData] [LocalWDIntegralAPI] [LocalWDRawAPI]

lemma rawHere
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {p : ℕ} [Fact p.Prime] {X : FRep (QpBar p) (AbsGal K)}
    (hX : X.LocalGeometric) (hk : (resChar K).val = p) (g : LocalWeil K) (hg : 0 < deg g)
    (w : ℕ) (ht : ∀ τ i, i ∈ X.localHT τ → i ∈ Set.Icc 0 (w : ℤ)) :
    Here rawCheck X hk g where
  integral _ := hX.norm_le_one_of_mem_localWD_roots (fun τ i h => (ht τ i h).1) hg.le
  frame {d} b c := by
    -- Comparison on an open subgroup containing g
    let base := pClosure K p hk
    obtain ⟨F,hF,hN,-⟩ := X.localWD.exists_frobRoot_matrix hk g hg c
    obtain ⟨H,hH,⟨x⟩⟩ :=
      hX.localWD_rawFrame b c w ht base (isometry_pClosure _ _ hk) g hg F hF hN
    obtain ⟨S,hS,hd⟩ := ((eventually_matrix F).and x.descend).exists
    filter_upwards [chosen_range H hH] with Z hZ
    refine ⟨S, fun R _ _ _ j hj hs A Φ N hA hΦ hN' => ?_⟩

    -- Comparison over R on the local extension
    let k : PEmbedding p R := ⟨j,hj⟩
    let := normedAlgebraOfIsometry _ (isometry_pClosure _ _ k.resChar_eq)
    let e := PEmbedding.algHomEquiv k
    obtain ⟨B,hB⟩ := hS R j hs
    have hb : j.mapMatrix B = F := hB
    refine ⟨inferInstance, w, B, ?_, ?_⟩
    · have inj : Function.Injective (j.mapMatrix (m := Fin d)) := Matrix.map_injective j.injective
      apply inj
      rw [map_pow, hb, hF, hΦ]
      rfl
    · have alg : (fun g => (Z.i.comp base).galMap g) =
          fun g => base.galMap (Z.i.galMap g) := funext fun _ => ClosureHom.comp_galMap_apply ..
      rw [alg]
      exact hd R e hs B N hB hN' _ (fun g => ⟨Z.i.galMap g, hZ ⟨g,rfl⟩⟩) A hA

lemma localInputs [LocalWDTheory] [LocalWDCoinvAPI] : LocalInputs rawCheck := by
  intro K _ _ _ p _ X hX
  refine ⟨hX.localWD_dim, rawHere hX, fun hk => ?_⟩
  obtain ⟨π,hπ,he,-⟩ := hX.isContinuous.exists_surjective_localWD_coinv hk
  exact ⟨π,hπ,he⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
