module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.ExtensionMatrix
public import OAI.NumberTheory.Transcendence.Groups.Hodge.BoundsProj
import OAI.NumberTheory.Transcendence.Groups.RSys.Subquotient
import OAI.NumberTheory.Transcendence.Groups.RationalPoint

/-!
# Pull-push extension in coordinates

A fragment of long exact sequence

    A → B → C

and a quotient h : A → V descending to the image in B,
and an invariant vector c of C that lifts to B.
Construct the extension of 1 by V via pullback along c and pushout.
Calculate the regulator vector of that extension.

We work with systems over ℚ; this exploits rationality properties for the
jump by complex conjugation (real Frobenius).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix
open Function (Surjective)

lemma exists_mat_inner_inverse {K m n : Type} [Field K] [Fintype m] [Fintype n]
    (a : Matrix m n K) : ∃ b : Matrix n m K, a * b * a = a := by
  classical
  let f := a.mulVecLin
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    f.range_rangeRestrict
  obtain ⟨l,hl⟩ := g.exists_extend
  refine ⟨LinearMap.toMatrix' l, Matrix.mulVec_injective (funext fun x => ?_)⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
  have e := LinearMap.congr_fun (hg.symm.trans (congrArg (f.rangeRestrict.comp) hl.symm))
    (f.rangeRestrict x)
  exact (congrArg Subtype.val e).symm

lemma IsRationalPoint.exists_inner_inverse {K m n : Type} [Field K] [Algebra K ℂ]
    [Fintype m] [Fintype n] {a : Matrix m n ℂ}
    (ha : IsRationalPoint K a) :
    ∃ b : Matrix n m ℂ, IsRationalPoint K b ∧ a * b * a = a := by
  obtain ⟨a,rfl⟩ := isRationalPoint_matrix_iff_range.mp ha
  obtain ⟨b,e⟩ := exists_mat_inner_inverse a
  refine ⟨_, isRationalPoint_matrix_iff_range.mpr ⟨b,rfl⟩, ?_⟩
  rw [← Matrix.map_mul, ← Matrix.map_mul, e]

namespace RSys

namespace RegEdge

abbrev ccGal : GalC := Complex.conjAe.toRingEquiv

abbrev JumpGen (I : Type*) (σ : GalC) : Gen ⊥ I :=
  .inr ⟨σ, by rintro ⟨_,x,rfl⟩; exact Fixes.rat _ x⟩

end RegEdge

variable {I : Type*}
variable {a b c n : Type} [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
  [DecidableEq c] [Fintype c] [DecidableEq n] [Fintype n]
variable {A : RSys ⊥ I a} {B : RSys ⊥ I b} {C : RSys ⊥ I c} {V : RSys ⊥ I n}
variable {hod : HT → I}

variable (hod A B C V) in
structure RegEdge where
  f : Matrix b a ℂ
  g : Matrix c b ℂ
  h : Matrix n a ℂ
  top : c → ℂ
  hom_f : A.IsHom B f
  hom_g : B.IsHom C g
  hom_h : A.IsHom V h
  exactness : Function.Exact f.mulVec g.mulVec
  surj : Surjective h.mulVec
  kills_ker (x) : f *ᵥ x = 0 → h *ᵥ x = 0
  rat_top : IsRationalPoint ℚ top
  fixed (i) : (C.gen i).val *ᵥ top = top
  liftable : ∃ x, g *ᵥ x = top
  exhaust_A : A.Exhausts hod
  exhaust_B : B.Exhausts hod
  negative_A : A.F hod 0 = ⊥
  defined_B : DefinedOver (⊥ : IntermediateField ℚ ℂ) (SetLike.coe (B.FdR hod 0))
  real_B : IsRationalPoint ℚ (B.jump RegEdge.ccGal).val

lemma IsHom.gen_mulVec {K : IntermediateField ℚ ℂ}
    {X : RSys K I a} {Y : RSys K I b} {f}
    (hf : X.IsHom Y f) (i) (x : a → ℂ) :
    f *ᵥ ((X.gen i).val *ᵥ x) = (Y.gen i).val *ᵥ (f *ᵥ x) := by
  rw [mulVec_mulVec, (isHom_iff_gen.mp hf).2 i, mulVec_mulVec]

namespace RegEdge

variable (e : RegEdge A B C V hod)

lemma top_piece : e.top ∈ C.hodgePiece hod 0 :=
  mem_hodgePiece_zero_iff.mpr fun t => e.fixed (.inl (hod t))

lemma exists_flift : ∃ x ∈ B.hodgePiece hod 0, e.g *ᵥ x = e.top := by
  have h : e.top ∈ (B.hodgePiece hod 0).map e.g.mulVecLin := by
    rw [e.hom_g.strict_hodgePiece e.exhaust_B]
    exact ⟨e.top_piece, e.liftable⟩
  exact h

def flift : b → ℂ := e.exists_flift.choose
lemma g_flift : e.g *ᵥ e.flift = e.top := e.exists_flift.choose_spec.2
lemma flift_piece : e.flift ∈ B.hodgePiece hod 0 := e.exists_flift.choose_spec.1
lemma flift_mem : e.flift ∈ B.F hod 0 := B.hodgePiece_le_F hod 0 e.flift_piece

lemma flift_unique {x} (hx : x ∈ B.F hod 0) (hg : e.g *ᵥ x = e.top) : x = e.flift := by
  have h : x - e.flift ∈ (A.F hod 0).map e.f.mulVecLin := by
    rw [e.hom_f.strict_F e.exhaust_A]
    exact ⟨sub_mem hx e.flift_mem,
      (e.exactness _).mp (by rw [mulVec_sub, hg, e.g_flift, sub_self])⟩
  rwa [e.negative_A, Submodule.map_bot, Submodule.mem_bot, sub_eq_zero] at h

lemma flift_jump (σ : GalC) :
    (B.jump σ).val *ᵥ twist σ e.flift = e.flift := by
  let j : {σ : GalC // Fixes σ (⊥ : IntermediateField ℚ ℂ)} :=
    ⟨σ, by rintro ⟨_,x,rfl⟩; exact Fixes.rat _ x⟩
  apply e.flift_unique
  · have hmem : B.P.val *ᵥ e.flift ∈ B.FdR hod 0 := ⟨_, e.flift_mem, rfl⟩
    obtain ⟨x,hx,h⟩ := e.defined_B σ j.prop hmem
    have ex : x = (B.jump σ).val *ᵥ twist σ e.flift := by
      apply (mbij_gl B.P).injective
      rw [mulVec_mulVec, ← Units.val_mul, B.P_mul_jump]
      exact h.trans (twist_matrix_mulVec ..)
    exact ex ▸ hx
  · change e.g *ᵥ ((B.gen (.inr j)).val *ᵥ _) = _
    have hg : e.g *ᵥ twist σ e.flift = e.top := by
      simpa only [twist_matrix_mulVec, e.hom_g.rat σ (.rat _), e.rat_top σ (.rat _)]
        using congrArg (twist σ) e.g_flift
    rw [e.hom_g.gen_mulVec, hg, e.fixed]

include e in
lemma real_square : B.jump ccGal * B.jump ccGal = 1 := by
  have hr : twist ccGal (B.jump ccGal) = B.jump ccGal :=
    Units.ext (e.real_B ccGal (.rat _))
  have h := B.jump_trans ccGal ccGal
  rwa [hr, show ccGal.trans ccGal = RingEquiv.refl _ from
    RingEquiv.ext (fun _ => star_star _), jump_refl, eq_comm] at h

lemma exists_blift :
    ∃ x, e.g *ᵥ x = e.top ∧ IsRationalPoint ℚ x ∧ (B.jump ccGal).val *ᵥ x = x := by
  obtain ⟨r,hr,h⟩ := e.hom_g.rat.exists_inner_inverse
  let x := r *ᵥ e.top
  have gx : e.g *ᵥ x = e.top := by
    unfold x
    obtain ⟨_,hy⟩ := e.liftable
    rw [← hy, mulVec_mulVec, mulVec_mulVec, h]
  have rx : IsRationalPoint ℚ x := hr.mulVec e.rat_top
  have half : IsRationalPoint ℚ ((2 : ℂ)⁻¹) := by
    intro σ _
    change σ _ = _
    rw [map_inv₀, map_ofNat]
  refine ⟨(2 : ℂ)⁻¹ • (x + (B.jump ccGal).val *ᵥ x), ?_,
    ?_, ?_⟩
  · rw [mulVec_smul, mulVec_add]
    change _ • (_ + e.g *ᵥ ((B.gen (JumpGen I ccGal)).val *ᵥ x)) = _
    rw [e.hom_g.gen_mulVec, gx, e.fixed, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero]
  · intro σ hσ
    rw [twist_smul, (rx.add (e.real_B.mulVec rx)) σ hσ, half σ hσ]
  · rw [mulVec_smul, mulVec_add, mulVec_mulVec x, ← Units.val_mul,
      e.real_square, Units.val_one, one_mulVec, add_comm _ x]

def blift : b → ℂ := e.exists_blift.choose
lemma g_blift : e.g *ᵥ e.blift = e.top := e.exists_blift.choose_spec.1
lemma rat_blift : IsRationalPoint ℚ e.blift := e.exists_blift.choose_spec.2.1
lemma real_blift : (B.jump ccGal).val *ᵥ e.blift = e.blift := e.exists_blift.choose_spec.2.2

lemma exists_factor : ∃ z, IsRationalPoint ℚ z ∧ z * e.f = e.h := by
  obtain ⟨r,hr,h⟩ := e.hom_f.rat.exists_inner_inverse
  refine ⟨e.h * r, e.hom_h.rat.mat_mul hr, Matrix.mulVec_injective (funext fun x => ?_)⟩
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← sub_eq_zero, ← mulVec_sub]
  exact e.kills_ker _ (by rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, h, sub_self])

/-- Extension of h to B; equivariant on ker g where canonically defined. -/
def z : Matrix n b ℂ := e.exists_factor.choose

lemma rat_z : IsRationalPoint ℚ e.z := e.exists_factor.choose_spec.1
lemma z_f : e.z * e.f = e.h := e.exists_factor.choose_spec.2
lemma z_f_mulVec (x) : e.z *ᵥ (e.f *ᵥ x) = e.h *ᵥ x := by rw [mulVec_mulVec, z_f]

lemma z_equivariant {x} (hx : e.g *ᵥ x = 0) (i) :
    e.z *ᵥ ((B.gen i).val *ᵥ x) = (V.gen i).val *ᵥ (e.z *ᵥ x) := by
  obtain ⟨_,rfl⟩ := (e.exactness _).mp hx
  rw [← e.hom_f.gen_mulVec, e.z_f_mulVec, e.z_f_mulVec, e.hom_h.gen_mulVec]

def offset (i : Gen ⊥ I) : n → ℂ := e.z *ᵥ ((B.gen i).val *ᵥ e.blift - e.blift)

/-- Regulator vector. -/
def u : n → ℂ := e.z *ᵥ (e.flift - e.blift)

lemma offset_eq {x y} (hx : e.g *ᵥ x = e.top) {i} (hy : (B.gen i).val *ᵥ x = y) :
    e.offset i =
      e.z *ᵥ (y - e.blift) - (V.gen i).val *ᵥ (e.z *ᵥ (x - e.blift)) := by
  rw [← e.z_equivariant (by rw [mulVec_sub, hx, e.g_blift, sub_self]) i, mulVec_sub _ x,
    hy, ← mulVec_sub, sub_sub_sub_cancel_left]
  rfl

lemma offset_hod (t) :
    e.offset (.inl (hod t)) = e.u - (V.T (hod t)).val *ᵥ e.u :=
  e.offset_eq e.g_flift (mem_hodgePiece_zero_iff.mp e.flift_piece t)

lemma offset_jump (σ : GalC) :
    e.offset (JumpGen I σ) = e.u - (V.jump σ).val *ᵥ twist σ e.u := by
  have hx : e.g *ᵥ twist σ e.flift = e.top := by
    simpa only [twist_matrix_mulVec, e.hom_g.rat σ (.rat _), e.rat_top σ (.rat _)]
      using congrArg (twist σ) e.g_flift
  rw [u, twist_matrix_mulVec, twist_sub, e.rat_z σ (.rat _), e.rat_blift σ (.rat _)]
  exact e.offset_eq hx (e.flift_jump σ)

lemma real_u : e.u = (V.jump ccGal).val *ᵥ twist ccGal e.u := by
  rw [← sub_eq_zero, ← e.offset_jump]
  change e.z *ᵥ ((B.jump ccGal).val *ᵥ e.blift - e.blift) = _
  rw [e.real_blift, sub_self, mulVec_zero]

/-- Formula for computing the imaginary part. -/
lemma regulator {δ} (h : e.f *ᵥ δ = e.flift - twist ccGal e.flift) :
    e.h *ᵥ δ = e.u - twist ccGal e.u := by
  rw [u, twist_matrix_mulVec, twist_sub, e.rat_z ccGal (.rat _), e.rat_blift ccGal (.rat _),
    ← mulVec_sub, sub_sub_sub_cancel_right, ← h, z_f_mulVec]

def t (i : I) : n → ℂ := e.offset (.inl i)

/-- The induced extension. -/
def extension : RSys ⊥ I (n ⊕ Unit) := V.affineExtension e.u e.t

lemma extension_gen (i) :
    e.extension.gen i = glAffine (V.gen i) (e.offset i) := by
  rcases i with i|⟨σ,hσ⟩
  · rfl
  change e.extension.jump σ = glAffine (V.jump σ) (e.offset (JumpGen I σ))
  rw [extension, affineExtension_jump, e.offset_jump]

lemma extension_centered :
    e.extension.restrict ⊥ hod = (V.restrict ⊥ hod).centeredExtension e.u := by
  refine RSys.ext rfl (funext fun i => ?_)
  rw [restrict_T, centeredExtension_T, restrict_T, ← e.offset_hod]
  rfl

lemma extension_trivial {i : I} (hi : V.T i = 1)
    {x} (hx : e.g *ᵥ x = e.top)
    {δ} (hf : e.f *ᵥ δ = (B.T i).val *ᵥ x - x)
    (hh : e.h *ᵥ δ = 0) :
    e.extension.T i = 1 := by
  change e.extension.gen (.inl i) = _
  rw [e.extension_gen, e.offset_eq hx rfl, gen_inl, gen_inl, hi,
    Units.val_one, one_mulVec, ← mulVec_sub, sub_sub_sub_cancel_right, ← hf,
    e.z_f_mulVec, hh, glAffine_one]

/-- Relation exhibiting E as subquotient of B + unit. -/
private def rel : Submodule ℂ (((b ⊕ Unit) ⊕ (n ⊕ Unit)) → ℂ) where
  carrier := {w | ∃ x r, e.g *ᵥ x = 0 ∧
    w = Sum.elim (affVec (x + r • e.blift) r) (affVec (e.z *ᵥ x) r)}
  zero_mem' := by
    refine ⟨0, 0, mulVec_zero _, ?_⟩
    simp
  add_mem' := by
    rintro _ _ ⟨x,r,hx,rfl⟩ ⟨y,s,hy,rfl⟩
    refine ⟨x+y, r+s, by rw [mulVec_add,hx,hy,add_zero], ?_⟩
    rw [mulVec_add, add_smul, add_add_add_comm x y, ← affVec_add, ← affVec_add]
    exact funext fun i => by cases i <;> rfl
  smul_mem' := by
    rintro k _ ⟨x,r,hx,rfl⟩
    refine ⟨k • x, k*r, by rw [mulVec_smul,hx,smul_zero], ?_⟩
    rw [mulVec_smul, ← smul_smul, ← smul_add, ← affVec_smul, ← affVec_smul]
    exact funext fun i => by cases i <;> rfl

private lemma rel_sub : ((B.sum (unit _ _)).sum e.extension).IsSub e.rel := by
  rw [isSub_iff_gen]
  constructor
  · rintro σ hσ _ ⟨x,r,hx,rfl⟩
    refine ⟨twist σ x, σ r, ?_, ?_⟩
    · simpa only [twist_matrix_mulVec, e.hom_g.rat σ hσ, twist_zero] using congrArg (twist σ) hx
    have tw {i j : Type} (l : i → ℂ) (r : j → ℂ) :
        twist σ (Sum.elim l r) = Sum.elim (twist σ l) (twist σ r) :=
      funext fun i => by cases i <;> rfl
    rw [tw, twist_affVec, twist_affVec, twist_matrix_mulVec, e.rat_z σ hσ,
      twist_add, twist_smul, e.rat_blift σ hσ]
    rfl
  · rintro i _ ⟨x,r,hx,rfl⟩
    refine ⟨(B.gen i).val *ᵥ x + r • ((B.gen i).val *ᵥ e.blift - e.blift), r, ?_, ?_⟩
    · rw [mulVec_add, mulVec_smul, mulVec_sub, e.hom_g.gen_mulVec, e.hom_g.gen_mulVec, hx,
        e.g_blift, e.fixed, sub_self, smul_zero, add_zero, mulVec_zero]
    rw [sum_gen, sum_gen, unit_gen, ← glAffine_zero, e.extension_gen, glSum_val,
      fromBlocks_mulVec_sumElim_diag, glAffine_mulVec, glAffine_mulVec,
      mulVec_add, mulVec_smul, mulVec_add, mulVec_smul,
      e.z_equivariant hx, offset, smul_zero, add_zero]
    rw [add_assoc ((B.gen i).val *ᵥ x), ← smul_add, sub_add_cancel]

lemma subquotient : e.extension.Subquotient (B.sum (unit _ _)) := by
  refine subquotient_iff_relation.mpr ⟨_, e.rel_sub, ?_, top_unique ?_⟩
  · rintro _ ⟨x,r,-,rfl⟩ _ ⟨y,s,-,rfl⟩ h
    rw [matFst_mulVec, matFst_mulVec] at h
    obtain ⟨h,rfl⟩ := affVec_inj.mp h
    rw [add_right_cancel h]
  · intro y _
    obtain ⟨z,r,rfl⟩ := affVec_surj y
    obtain ⟨x,rfl⟩ := e.surj z
    refine ⟨_, ⟨e.f *ᵥ x, r, (e.exactness _).mpr ⟨x,rfl⟩, rfl⟩, ?_⟩
    rw [mulVecLin_apply, matSnd_mulVec, e.z_f_mulVec]
    rfl

/-- If the extension is invariant under commutator with parity, this kills
any action by translations. -/
lemma extension_trivial_of_commute {i j : I} (hi : V.T i = 1) (hj : V.T j = -1)
    (hc : Commute (e.extension.T i) (e.extension.T j)) :
    e.extension.T i = 1 := by
  simp only [Commute, SemiconjBy, extension, affineExtension_T, hi, hj, glAffine_mul,
    Units.val_one, Units.val_neg, neg_mulVec, one_mulVec, glAffine_inj] at hc
  have h : e.t i = -(e.t i) := add_left_cancel (hc.2.trans (add_comm ..))
  rw [extension, affineExtension_T, hi, neg_eq_self.mp h.symm, glAffine_one]

end RegEdge
end RSys
end OAI.NumberTheory.Transcendence.Groups
