module

public import OAI.NumberTheory.Transcendence.Schanuel.JetBound.Codimension
public import OAI.NumberTheory.Transcendence.Schanuel.Specialization.Frame
public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Germ

/-!
# Two-step flags and jet preimages

The flag is constant, equal to a chosen subspace, below a degree threshold. From the
threshold onward it is the whole space. For preimages of jet spaces, the construction is
compatible with pullback and scalar extension.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.JetBound

open PolyAction Matrix Groups Module Specialization MovingFlags
open Fintype (card)

variable {I J K F : Type*} [Fintype I] [Fintype J] [Field K] [Field F]
  [DecidableEq I] [DecidableEq J]

/-- Frame for a single crease jumping up to ⊤ at depth m. -/
structure TwoStep (S : Submodule K (I → K)) (m : ℕ) (A : Frame I K) : Prop where
  levels : ∀ i, A.degree i = 0 ∨ A.degree i = m
  size : (Finset.univ.filter (fun i => A.degree i = 0)).card = finrank K S
  atZero : ∀ v, A.Mem 0 v ↔ v ∈ S

variable {m : ℕ} {A : Frame I K} {S : Submodule K (I → K)}

lemma exists_twoStep (S : Submodule K (I → K)) (hm : 0 < m) :
    ∃ A, TwoStep S m A := by
  obtain ⟨s,-,hs⟩ := Finset.exists_subset_card_eq
    (show finrank K S ≤ (Finset.univ : Finset I).card by simpa using S.finrank_le)
  let T := Submodule.span K (Pi.basisFun K I '' (s : Set I))
  have he : finrank K S = finrank K T := by
    rw [← hs]; unfold T; rw [Set.image_eq_range,finrank_span_eq_card]
    · simp
    exact (Pi.basisFun K I).linearIndependent.comp _ Subtype.val_injective
  obtain ⟨f⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq he
  obtain ⟨g,hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  obtain ⟨M,hM⟩ := GeneralLinearGroup.toLin.surjective (LinearMap.GeneralLinearGroup.ofLinearEquiv g)
  refine ⟨⟨fun i => if i ∈ s then 0 else m, M⁻¹⟩,
    (by intro i; by_cases h : i ∈ s <;> simp [h]), ?_, ?_⟩
  · simp [hm.ne',hs]
  intro v
  have hgv : M.val *ᵥ v = g v := by
    change _ = (LinearMap.GeneralLinearGroup.ofLinearEquiv g).val v
    rw [← hM]; rfl
  change (∀ i, 0 < (if i ∈ s then 0 else m) → ((M⁻¹)⁻¹.val *ᵥ v) i = 0) ↔ _
  rw [inv_inv,hgv]
  have hc : v ∈ S ↔ g v ∈ T := by
    constructor
    · exact fun hv => show g (⟨v,hv⟩ : S).val ∈ T from (hg _).symm ▸ (f _).prop
    · intro hv
      obtain ⟨x,hx⟩ := f.surjective ⟨g v,hv⟩
      have e := hg x
      rw [hx] at e
      rw [g.injective e]
      exact x.prop
  rw [hc,Basis.mem_span_image]
  simp [Set.subset_def]
  exact forall_congr' fun i => by by_cases h : i ∈ s <;> simp [h,hm]

lemma TwoStep.le (h : TwoStep S m A) (i : I) : A.degree i ≤ m := by
  rcases h.levels i with e|e <;> simp [e]

lemma TwoStep.map (h : TwoStep S m A) (σ : K →+* F) :
    TwoStep (vecSpan σ S) m (A.map σ) := by
  refine ⟨h.levels, h.size.trans (finrank_vecSpan σ S).symm, ?_⟩
  let I' := {i // 0 < A.degree i}
  let C := A.coor.submatrix (fun i : I' => i.val) id
  have e : S = C.mulVecLin.ker := by
    ext v
    rw [← h.atZero]
    exact ⟨fun p => funext fun i => p i i.prop, fun p i b => congrFun p ⟨i,b⟩⟩
  rw [e,vecSpan_ker]
  intro v
  exact ⟨fun p => funext fun i => p i i.prop, fun p i b => congrFun p ⟨i,b⟩⟩

lemma TwoStep.arrow_into (h : TwoStep S m A) {B : Frame J K}
    {P : Matrix I J K} (good : ∀ l, l < m → ∀ v, B.Mem l v → P *ᵥ v ∈ S) :
    B.Arrow A P := by
  intro i j hlt
  dsimp only at hlt
  have hm := h.le i
  have b : B.Mem (B.degree j) (B.mat *ᵥ Pi.single j 1) := by
    intro k hk
    rw [mulVec_mulVec,B.coor_mul_mat,one_mulVec, Pi.single_eq_of_ne]
    exact ne_of_apply_ne _ hk.ne'
  have w := (h.atZero _).mpr (good _ (by omega) _ b) i (by omega)
  rw [mulVec_mulVec,mulVec_mulVec,mulVec_single_one] at w
  exact w

lemma TwoStep.mem (h : TwoStep S m A) {v l} (lt : l < m) (hv : A.Mem l v) :
    v ∈ S := by
  rw [← h.atZero]
  intro i hi
  apply hv
  rcases h.levels i with e|e <;> omega

private lemma crease_retract {V X : Type*} [AddCommGroup V] [AddCommGroup X]
    [Module K V] [Module K X] (S : Submodule K X) (f : V →ₗ[K] X)
    (inj : Function.Injective f) :
    ∃ r : X →ₗ[K] V, r ∘ₗ f = LinearMap.id ∧ ∀ x ∈ S, f (r x) ∈ S := by
  obtain ⟨W,disjoint,sup⟩ := IsModularLattice.exists_disjoint_and_sup_eq
    (show f.range ⊓ S ≤ S from inf_le_right)
  have sub : W ≤ S := le_sup_right.trans sup.le
  have ker : (W.mkQ ∘ₗ f).ker = ⊥ := by
    refine bot_unique fun v hv => ?_
    have hw : f v ∈ W := Submodule.Quotient.mk_eq_zero _ |>.mp hv
    have hzero := Submodule.disjoint_def.mp disjoint _ ⟨⟨_,rfl⟩, sub hw⟩ hw
    exact show v = 0 from inj (hzero.trans (map_zero f).symm)
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective _ ker
  refine ⟨g ∘ₗ W.mkQ,hg,fun x hx => ?_⟩
  rw [← sup] at hx
  obtain ⟨_,⟨⟨v,rfl⟩,h⟩,w,hw,rfl⟩ := Submodule.mem_sup.mp hx
  rw [LinearMap.comp_apply,map_add, show W.mkQ w = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hw,
    add_zero, show g (W.mkQ (f v)) = v from LinearMap.congr_fun hg v]
  exact h

lemma TwoStep.inj (h : TwoStep S m A) {B : Frame J K} {P : Matrix I J K}
    (inj : Function.Injective P.mulVecLin)
    (src : TwoStep (S.comap P.mulVecLin) m B) :
    B.Inj A P := by
  obtain ⟨r,e,g⟩ := crease_retract S P.mulVecLin inj
  refine ⟨h.arrow_into (fun _ lt _ hv => src.mem lt hv),
    LinearMap.toMatrix' r, src.arrow_into (fun _ lt x hx => ?_), ?_⟩
  · rw [LinearMap.toMatrix'_mulVec]
    exact g x (h.mem lt hx)
  · apply Matrix.toLin'.injective
    rw [toLin'_mul,toLin'_toMatrix',toLin'_one]
    exact e

variable [CharZero K] {y z : I → K} {τ : K} {d : ℕ}

def jetPreimage (y z : I → K) (τ : K) (d m : ℕ) : Submodule K (Mon I d → K) :=
  sectionJet (jet d y z m) z (τ • 1)

lemma native_base (i : K →+* F) :
    vecSpan i (jetPreimage y z τ d m) = planeJet i y z ((i τ) • 1) d m := by
  rw [jetPreimage,sectionJet,vecSpan_comap,map_affMat,
    show (τ • (1 : Matrix I I K)).map i = i τ • 1 by
      ext; simp [Matrix.one_apply,apply_ite i]]
  rfl

omit [DecidableEq J] in
lemma native_pull (i : K →+* F) (Q : Matrix I J F) {c : F} (c0 : c ≠ 0) :
    (vecSpan i (jetPreimage y z τ d m)).comap (c • affMat d Q 0).mulVecLin =
      planeJet i y z ((i τ) • Q) d m := by
  rw [native_base]
  ext v
  simp only [planeJet,sectionJet,Submodule.mem_comap,mulVecLin_apply,
    smul_mulVec,mulVec_smul,mulVec_mulVec]
  rw [affMat_mul,mulVec_zero,zero_add,Matrix.smul_mul,Matrix.one_mul]
  exact Submodule.smul_mem_iff _ c0

/-- The width gap for a list of degrees. Used on the source, where
we need a fixed positive fraction of frame columns at the expensive step. -/
def TopDegreeBound (t m : ℕ) {D : Type*} [Fintype D] (s : D → ℕ) : Prop :=
  (∀ i, s i ≤ m) ∧ card D ≤ t * (Finset.univ.filter (fun i => s i = m)).card

lemma twoStep_gap [CharZero F] (i : K →+* F) (τ0 : τ ≠ 0)
    (tr : Algebra.trdeg ℚ K < card I)
    (Q : Matrix I J F)
    (N : Matrix J I F) (left : N * Q = 1)
    (sup : Q.mulVecLin.range ⊔ LinearMap.range (omega (vecMap i y) (vecMap i z)) = ⊤)
    (M : ℕ) (hM : 0 < M) (hd : d = degree (card I) M) (hm : m = M*d)
    {c : F} (c0 : c ≠ 0) :
    ∃ (U : Frame (Mon I d) K) (V : Frame (Mon J d) F),
      TwoStep (jetPreimage y z τ d m) m U ∧
      TopDegreeBound (mulGap (card I)) m V.degree ∧
      V.Inj (U.map i) (c • affMat d Q 0) := by
  have mp : 0 < m := by rw [hm,hd]; exact Nat.mul_pos hM (degree_pos ..)
  obtain ⟨U,hU⟩ := exists_twoStep (jetPreimage y z τ d m) mp
  obtain ⟨V,hV⟩ := exists_twoStep (planeJet i y z (i τ • Q) d m) mp
  refine ⟨U,V,hU,⟨hV.le,?_⟩,(hU.map i).inj ?_ (by rwa [native_pull i Q c0])⟩
  · have width : (Finset.univ.filter (fun j => V.degree j = m)).card =
        card (Mon J d) - finrank F (planeJet i y z (i τ • Q) d m) := by
      rw [← hV.size, ← Finset.card_compl]
      congr 1
      ext j; rcases hV.levels j with e|e <;> simp [e,mp.ne,mp.ne']
    rw [width]
    have t0 := i.injective.ne τ0
    rw [map_zero] at t0
    subst d m
    apply jet_gap i y z tr
    · intro v w e
      rw [mulVecLin_apply,mulVecLin_apply,smul_mulVec,smul_mulVec] at e
      simpa [mulVec_mulVec,left] using congrArg (N.mulVec) (smul_right_injective _ t0 e)
    · rw [show (i τ • Q).mulVecLin = i τ • Q.mulVecLin from map_smul toLin' _ _,
        LinearMap.range_smul _ _ t0]
      exact sup
  · intro v w e
    rw [mulVecLin_apply,mulVecLin_apply,smul_mulVec,smul_mulVec] at e
    exact aff_inj _ N left (smul_right_injective _ c0 e)

variable {D : Type*} {u : Ultrafilter D} {k : LogScale u}

/-- The frame U over K supervises the pointwise active flag X over ℂ:
identity respects flags from X to U at the fixed embedding.
At the predicting embedding it still respects them up to tiny errors. -/
lemma override (h : K →+* ℂ) (X : Frame (Mon I d) ℂ)
    (good : ∀ v, X.Mem m v → v ∈ planeJet h y z ((h τ) • 1) d m)
    (U : Frame (Mon I d) K) (hU : TwoStep (jetPreimage y z τ d m) m U)
    (f : K →+* UltraGerm u ℂ)
    (close : ∀ a, k.Tiny (f a - constGerm u (h a)))
    (i j) (inv : X.degree j < U.degree i) :
    k.Tiny (Frame.Twist (X.map (constGerm u)) (U.map f) 1 i j) := by
  have ok : X.Arrow (U.map h) 1 := by
    apply (hU.map h).arrow_into
    rw [native_base]
    intro l lt v hv
    rw [one_mulVec]
    exact good v (fun a ha => hv a (lt.trans ha))
  have van : Frame.Twist X (U.map h) 1 i j = 0 := ok (by
    change -((U.degree i : ℕ) : ℤ) - -(X.degree j : ℤ) < 0
    omega)
  have small : k.All .tiny ((U.map f).coor - (U.map h).coor.map (constGerm u)) :=
    fun p q => close _
  have bound := small.tiny_mul (LogScale.All.constGerm X.mat).toMild i j
  rw [Frame.Twist,Matrix.mul_one] at van ⊢
  rw [Matrix.sub_mul, ← Matrix.map_mul, Matrix.sub_apply, Matrix.map_apply,
    van,map_zero,sub_zero] at bound
  exact bound

end OAI.NumberTheory.Transcendence.Schanuel.JetBound
