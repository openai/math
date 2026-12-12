module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.TensorFlags
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Convolution
import OAI.NumberTheory.Transcendence.Groups.Hodge.Tens
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Basic

/-!
# Tensoring flags: proofs

*Arithmetic estimates* L19590–3. Report the properties at the linear algebra level.
Cf. also OAI.NumberTheory.Transcendence.Groups.Hodge.Tens.
See Convolution for core and adaptations.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags

open Matrix
open scoped PowerSeries LaurentSeries

open Groups MatrixApprox
open scoped Kronecker

namespace ModuleFlag

variable {K : Type} [Field K] {m n p : Type}

lemma Good.sup {F G : ModuleFlag K m} (f : F.Good) (g : G.Good) :
    (F ⊔ G).Good where
  anti := fun _ _ h => sup_le_sup (f.anti h) (g.anti h)
  top := f.top.imp fun _ h => top_unique (h.ge.trans le_sup_left)
  bot := by
    obtain ⟨i,hi⟩ := f.bot
    obtain ⟨j,hj⟩ := g.bot
    exact ⟨max i j, bot_unique (sup_le ((f.anti (le_max_left ..)).trans hi.le)
      ((g.anti (le_max_right ..)).trans hj.le))⟩

lemma sup_tensor (F G : ModuleFlag K m) (H : ModuleFlag K n) :
    (F ⊔ G).tensor H = F.tensor H ⊔ G.tensor H := by
  funext
  simp only [tensor, convSub, Pi.sup_apply, Submodule.map₂_sup_left, iSup_sup_eq]

lemma tensor_sup (H : ModuleFlag K n) (F G : ModuleFlag K m) :
    H.tensor (F ⊔ G) = H.tensor F ⊔ H.tensor G := by
  funext
  simp only [tensor, convSub, Pi.sup_apply, Submodule.map₂_sup_right, iSup_sup_eq]

variable [Fintype m] [Fintype n]

lemma Good.tensor {F : ModuleFlag K m} {G : ModuleFlag K n} (f : F.Good) (g : G.Good) :
    (F.tensor G).Good where
  anti := antitone_convSub _ _ g.anti
  bot := by
    obtain ⟨i,hi⟩ := f.bot
    obtain ⟨j,hj⟩ := g.bot
    refine ⟨i+j, bot_unique (convSub_le fun a b e => ?_)⟩
    rcases le_total i a with k|k
    · rw [bot_unique ((f.anti k).trans hi.le)]
      simp
    · rw [bot_unique ((g.anti (show j ≤ b by omega)).trans hj.le)]
      simp
  top := by
    obtain ⟨i,hi⟩ := f.top
    obtain ⟨j,hj⟩ := g.top
    have h := le_convSub vecTensor F G (rfl (a := i+j))
    rw [hi, hj, map₂_top_of_isTensorProduct
      (isTensorProduct_vecTensor (R := K) (m := m) (n := n))] at h
    exact ⟨_, top_unique h⟩

variable (F : ModuleFlag K m) (G : ModuleFlag K n)

omit [Fintype n] in
private lemma basis_transfer (e : m ≃ n)
    (h : F.map (basisMap K e) = G) (i v) :
    v ∈ F i ↔ v ∘ e.symm ∈ G i := by
  rw [← h, mem_map]
  simp only [basisMap_mulVec_equiv, e.symm.surjective.injective_comp_right.eq_iff, exists_eq_right]

lemma tensor_swap_iff (i v) :
    v ∈ F.tensor G i ↔ (fun j => v j.swap) ∈ G.tensor F i :=
  basis_transfer _ _ _ (tensor_swap F G) i v

variable [Fintype p] (H : ModuleFlag K p)

private lemma plus_left (i v) :
    v ∈ (F.plus G).tensor H i ↔
      v ∘ (Equiv.sumProdDistrib _ _ _).symm ∈ (F.tensor H).plus (G.tensor H) i :=
  basis_transfer _ _ _ (tensor_plus F G H) i v

private lemma plus_right (i v) :
    v ∈ H.tensor (F.plus G) i ↔
      v ∘ (Equiv.prodSumDistrib _ _ _).symm ∈ (H.tensor F).plus (H.tensor G) i := by
  rw [tensor_swap_iff, plus_left, mem_plus, tensor_swap_iff F, tensor_swap_iff G]
  rfl

-- Dual version of comap_tensor_left; same argument.
lemma comap_tensor_right [DecidableEq p] {G : ModuleFlag K n} (h : G.Good)
    {J : Matrix n m K} (inj : Function.Injective J.mulVec) :
    (H.tensor G).comap ((1 : Matrix p p K) ⊗ₖ J) = H.tensor (G.comap J) := by
  classical
  apply le_antisymm
  · obtain ⟨R,e,le⟩ := retract h inj
    have : (H.tensor G).map ((1 : Matrix p p K) ⊗ₖ R) ≤ H.tensor (G.comap J) := by
      rw [map_tensor, map_one_mat]
      exact tensor_mono le_rfl le
    intro i v hv
    apply this
    exact mem_map.mpr ⟨_, mem_comap.mp hv, by rw [mulVec_mulVec, ← mul_kronecker_mul,
      e, Matrix.one_mul, one_kronecker_one, one_mulVec]⟩
  · rw [← map_le_iff, map_tensor, map_one_mat]
    exact tensor_mono le_rfl (map_le_iff.mpr le_rfl)

end ModuleFlag

open ModuleFlag

theorem TensorFlagIdentities.of_prerequisites : TensorFlagIdentities := by
  intro K _ p _ _ H h
  refine {
    tensor := fun f => ⟨f.tensor h, h.tensor f⟩
    sum := fun f g => ⟨f.plus g, plus_left _ _ _, plus_right _ _ _⟩
    steps := fun f g => ⟨f.sup g, sup_tensor .., tensor_sup ..⟩
    induce := ?_
  }
  intro m _ _ n _ _ M
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _; rw [kronecker_mulVec_vecTensor, one_mulVec]
  · intro _ _; rw [kronecker_mulVec_vecTensor, one_mulVec]
  · exact fun i => ⟨minj_kronecker i minj_one, minj_kronecker minj_one i,
      fun G g => ⟨g.comap i, (comap_tensor_left g H i).symm, (comap_tensor_right H g i).symm⟩⟩
  · exact fun s => ⟨msurj_kronecker s msurj_one, msurj_kronecker msurj_one s,
      fun F f => ⟨f.map s, by rw [map_tensor, map_one_mat], by rw [map_tensor, map_one_mat]⟩⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags
