module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.Level
public import OAI.NumberTheory.Transcendence.Geo.Theta.Spec
import OAI.NumberTheory.Transcendence.Groups.RSys.PureMHS
import OAI.NumberTheory.Transcendence.Groups.RSys.Polarization
import OAI.NumberTheory.Transcendence.Groups.Hodge.Sub
import OAI.NumberTheory.Transcendence.Exponential.CM.PosDef

/-! # Level-one structures yield polarizable complex structures -/

public section
noncomputable section

open Function Matrix
open scoped ComplexOrder

namespace OAI.NumberTheory.Transcendence.MixedTate.AVType

open Groups

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  {X : HSys n} {Y : HSys m}

lemma subquotient (hx : AVType X) (hy : Y.Subquotient X) : AVType Y where
  mhs := hx.mhs.subquotient hy
  wt := hx.wt.subquotient hy
  pol := hx.pol.subquotient hy
  van := by
    obtain ⟨f,hf,inj⟩ := hx.pol.subquotient_iff_mono.mp hy
    have := hf.map_F_le id 1
    rw [hx.van, le_bot_iff] at this
    exact Submodule.map_injective_of_injective (f := f.mulVecLin) inj (this.trans (Submodule.map_bot _).symm)

abbrev weil (X : HSys n) := (X.T weilParam).val

lemma F_weil_le (h : AVType X) :
    X.F id 0 ≤ Module.End.eigenspace (weil X).mulVecLin Complex.I := by
  apply iSup₂_le
  rintro ⟨p,q⟩ hi
  change 0 ≤ p at hi
  by_cases hw : -1 = p + q
  · rcases hi.eq_or_lt with rfl|hlt
    · obtain rfl : q = -1 := by omega
      intro x hx
      rw [Module.End.mem_eigenspace_iff, mulVecLin_apply]
      have e := RSys.mem_hodgePiece.mp hx weilParam
      simpa [weil, hodgeChar_apply, weilParam] using e
    · exact le_trans (X.hodgePiece_le_F id (p,q))
        ((X.anti_F id (show 1 ≤ p from by omega)).trans (h.van.trans_le bot_le))
  · rw [h.wt.hodgePiece_eq_bot hw]
    exact bot_le

lemma weil_sq (h : AVType X) : weil X * weil X = -1 := by
  have e := h.mhs.exhausts.mul weilParam weilParam
  have u : weilParam * weilParam = (-1,-1) := by ext <;> simp [weilParam]
  rw [u, h.wt] at e
  have := congrArg Units.val e.symm
  rw [gl_smul_val] at this
  simpa using this

private lemma skew_aux {J B : Matrix n n ℝ}
    (sq : J * J = -1) (pos : (B * J).PosDef) :
    ((B - Bᵀ) * J).PosDef := by
  have inj : Injective J.mulVec := by
    refine LeftInverse.injective (g := (-J).mulVec) fun x => ?_
    rw [mulVec_mulVec, Matrix.neg_mul, sq, neg_neg, one_mulVec]
  have hp := pos.conjTranspose_mul_mul_same inj
  rw [← pos.isHermitian.eq, conjTranspose_mul,
    ← Matrix.mul_assoc Jᴴ Jᴴ, ← conjTranspose_mul, sq] at hp
  rw [Matrix.sub_mul, sub_eq_add_neg]
  exact pos.add (by simpa using hp)


lemma riemann (h : AVType X) :
    ∃ (J : Matrix n n ℝ) (F : Matrix n n ℚ), J * J = -1 ∧ Fᵀ = -F ∧
      (F.map Rat.cast * J).PosDef ∧ J.map Complex.ofReal = -weil X := by
  let C := (weil X).map Complex.re
  have e : C.map Complex.ofRealHom = weil X := by
    apply Matrix.ext
    intro i j
    exact Complex.conj_eq_iff_re.mp
      (congrArg (fun u => u.val i j) (h.wt.twist_weil h.mhs))
  have sq : C * C = -1 := by
    apply Matrix.map_injective Complex.ofRealHom.injective
    beta_reduce
    rw [Matrix.map_mul, e, h.weil_sq]
    ext; simp [one_apply, apply_ite Complex.ofReal]
  obtain ⟨B,hB⟩ := h.pol
  obtain ⟨F,b⟩ := isRationalPoint_matrix_iff_range.mp hB.isHom.rat
  have pos : (F.map Rat.cast * C).PosDef := by
    apply (Exponential.posDef_map_ofReal_iff _).mp
    rw [show Complex.ofReal = ⇑Complex.ofRealHom from rfl, Matrix.map_mul, e,
      show (F.map Rat.cast).map Complex.ofRealHom = B from by rw [← b]; ext; simp]
    exact hB.posDef
  refine ⟨-C,Fᵀ-F,by simp [sq],by simp,?_,?_⟩
  · have eq : (Fᵀ-F).map Rat.cast = -(F.map Rat.cast - (F.map Rat.cast)ᵀ : Matrix n n ℝ) := by
      ext; simp
    rw [eq, neg_mul_neg]
    exact skew_aux sq pos
  · rw [Matrix.map_neg _ (by simp)]
    exact congrArg _ e

open AlgebraicGeometry in
/-- Uniformization by an abelian variety, the Hodge filtration in the
kernel of projection to the Lie algebra. -/
lemma uniformize [Theta.Polarized] (h : AVType X) :
    ∃ (A : AGp (Sp ℂ)) (μ : A.Mark (Sp.pt (.id ℂ)) n),
      A.AbVar ∧ X.F id 0 ≤ μ.period.ker := by
  obtain ⟨J,F,sq,alt,pos,hJ⟩ := h.riemann
  obtain ⟨A,μ,av,rfl⟩ := Theta.Polarized.realize J F sq alt pos
  refine ⟨A, μ, av, fun v hv => μ.period_eq_zero_iff.mpr ?_⟩
  rw [hJ, neg_mulVec, neg_smul]
  exact congrArg Neg.neg (Module.End.mem_eigenspace_iff.mp (h.F_weil_le hv))

end OAI.NumberTheory.Transcendence.MixedTate.AVType
