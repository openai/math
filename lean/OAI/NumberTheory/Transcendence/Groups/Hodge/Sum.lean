module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.Action
public import OAI.NumberTheory.Transcendence.Groups.RSys.Biprod
public import OAI.NumberTheory.Transcendence.Groups.RSys.Sub

/-!
# Sums of mixed Hodge structures
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

variable {n m : Type}

def sumSub (S : Submodule ℂ (n → ℂ)) (T : Submodule ℂ (m → ℂ)) :
    Submodule ℂ (n ⊕ m → ℂ) :=
  (S.prod T).comap (vecSumEquiv n m ℂ).symm.toLinearMap

lemma mem_sumSub {S T} {x : n ⊕ m → ℂ} :
    x ∈ sumSub S T ↔ x ∘ Sum.inl ∈ S ∧ x ∘ Sum.inr ∈ T := Iff.rfl

variable (S : Submodule ℂ (n → ℂ)) (T : Submodule ℂ (m → ℂ))

lemma conjSub_sumSub :
    conjSub (sumSub S T) = sumSub (conjSub S) (conjSub T) :=
  Submodule.ext fun _ => Iff.rfl

lemma DefinedOver.sumSub {L : Type} [Field L] [Algebra L ℂ] {S : Submodule ℂ (n → ℂ)}
    {T : Submodule ℂ (m → ℂ)} (hs : DefinedOver L (SetLike.coe S))
    (ht : DefinedOver L (SetLike.coe T)) :
    DefinedOver L (SetLike.coe (sumSub S T)) :=
  fun σ hσ _ hx => ⟨hs σ hσ hx.1, ht σ hσ hx.2⟩


variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

lemma sumSub_inf :
    sumSub S T = S.comap (matFst n m ℂ).mulVecLin ⊓ T.comap (matSnd n m ℂ).mulVecLin := by
  ext
  simp only [mem_sumSub, Submodule.mem_inf, Submodule.mem_comap, mulVecLin_apply,
    matFst_mulVec, matSnd_mulVec]

lemma sumSub_sup :
    sumSub S T = S.map (matInl n m ℂ).mulVecLin ⊔ T.map (matInr n m ℂ).mulVecLin := by
  apply le_antisymm
  · intro v hv
    refine Submodule.mem_sup.mpr ⟨_, ⟨_, hv.1, rfl⟩, _, ⟨_, hv.2, rfl⟩, ?_⟩
    rw [mulVecLin_apply, mulVecLin_apply, matInl_mulVec, matInr_mulVec]
    simp only [LinearEquiv.coe_coe, vecSumEquiv_symm_apply]
    ext (_|_) <;> simp
  · refine sup_le ?_ ?_ <;> rintro _ ⟨x, hx, rfl⟩
    · rw [mem_sumSub, mulVecLin_apply, matInl_mulVec]
      exact ⟨hx, zero_mem T⟩
    · rw [mem_sumSub, mulVecLin_apply, matInr_mulVec]
      exact ⟨zero_mem S, hx⟩


lemma sumSub_iSup {ι : Sort*} (A : ι → Submodule ℂ (n → ℂ)) (B : ι → Submodule ℂ (m → ℂ)) :
    sumSub (⨆ i, A i) (⨆ i, B i) = ⨆ i, sumSub (A i) (B i) := by
  simp only [sumSub_sup, Submodule.map_iSup, iSup_sup_eq]

lemma hodgeSpace_sum (A : HT → GL n ℂ) (B : HT → GL m ℂ) (i) :
    hodgeSpace (fun t => glSum (A t, B t)) i = sumSub (hodgeSpace A i) (hodgeSpace B i) := by
  ext v
  obtain ⟨⟨x, y⟩, rfl⟩ := (vecSumEquiv n m ℂ).surjective v
  simp only [mem_sumSub, mem_hodgeSpace, glSum_val, fromBlocks_mulVec_vecSumEquiv,
    ← map_smul, (vecSumEquiv n m ℂ).injective.eq_iff, Prod.ext_iff, forall_and]
  rfl

namespace MHS

variable (M : MHS n) (N : MHS m)

/-- Direct sum of mixed Hodge structures. -/
@[simps]
def sum : MHS (n ⊕ m) where
  W w := sumSub (M.W w) (N.W w)
  F p := sumSub (M.F p) (N.F p)
  defined_W w := (M.defined_W w).sumSub (N.defined_W w)
  opposed := by
    simp only [conjSub_sumSub]
    exact (M.opposed.prod N.opposed).orderIso
      (Submodule.orderIsoMapComap (vecSumEquiv n m ℂ).symm).symm


lemma sum_piece (i) :
    (M.sum N).piece i = sumSub (M.piece i) (N.piece i) := by
  simp only [piece, sum, conjSub_sumSub]
  let e := (Submodule.orderIsoMapComap (vecSumEquiv n m ℂ).symm).symm
  have he (S T) : @sumSub n m S T = e (S.prod T) := rfl
  simp_rw [he]
  rw [← orderIso_delignePiece, delignePiece_prod]

lemma sum_action (t) : (M.sum N).action t = glSum (M.action t, N.action t) := by
  refine (M.sum N).action_eq fun i v hv => ?_
  rw [sum_piece, ← M.hodgeSpace_eq, ← N.hodgeSpace_eq, ← hodgeSpace_sum] at hv
  exact mem_hodgeSpace.mp hv t

lemma sum_sys : (M.sum N).sys = M.sys.sum N.sys :=
  RSys.ext (map_one glSum).symm (funext (M.sum_action N))

end MHS

namespace RSys

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable (X : RSys K I n) (Y : RSys K I m) (h : HT → I)

lemma sum_dRSub (S T) :
    (X.sum Y).dRSub (sumSub S T) = sumSub (X.dRSub S) (Y.dRSub T) := by
  rw [sumSub_inf, sumSub_inf, dRSub_eq_glSub, map_inf, ← dRSub_eq_glSub, ← dRSub_eq_glSub,
    dRSub_comap _ X, dRSub_comap _ Y, dR_matFst, dR_matSnd]


lemma sum_hodgePiece (i) :
    (X.sum Y).hodgePiece h i = sumSub (X.hodgePiece h i) (Y.hodgePiece h i) :=
  hodgeSpace_sum ..

lemma sum_W (w) : (X.sum Y).W h w = sumSub (X.W h w) (Y.W h w) := by
  simp only [W, sum_hodgePiece, sumSub_iSup]

lemma sum_F (p) : (X.sum Y).F h p = sumSub (X.F h p) (Y.F h p) := by
  simp only [F, sum_hodgePiece, sumSub_iSup]

lemma sum_FdR (p) : (X.sum Y).FdR h p = sumSub (X.FdR h p) (Y.FdR h p) := by
  rw [FdR, sum_F, sum_dRSub]
  rfl

variable {X Y S T h}

lemma IsSub.sum (hS : X.IsSub S) (hT : Y.IsSub T) :
    (X.sum Y).IsSub (sumSub S T) := by
  rw [sumSub_inf]
  exact (hS.comap (X.isHom_matFst Y)).inf (hT.comap (X.isHom_matSnd Y))

lemma HasMHS.sum {M N} (hx : X.HasMHS h M) (hy : Y.HasMHS h N) :
    (X.sum Y).HasMHS h (M.sum N) where
  act t := by rw [sum_T, hx.act, hy.act, MHS.sum_action]
  defined p := by
    rw [MHS.sum_F, sum_dRSub]
    exact (hx.defined p).sumSub (hy.defined p)

lemma IsMHS.sum (hx : X.IsMHS h) (hy : Y.IsMHS h) : (X.sum Y).IsMHS h :=
  (hx.hasMHS.sum hy.hasMHS).isMHS

end RSys
end OAI.NumberTheory.Transcendence.Groups
