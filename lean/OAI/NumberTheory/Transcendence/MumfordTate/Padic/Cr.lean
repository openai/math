module

public import OAI.NumberTheory.Transcendence.MumfordTate.Padic.CrDefs

import OAI.NumberTheory.Transcendence.Deep.Fontaine.Invariants
import OAI.NumberTheory.Transcendence.Deep.Fontaine.Slope

/-!
# Invariant periods and identification of Frobenius

The invariant-space tests below use the concrete vector-space model:
the tensor with a period algebra of a representation on column vectors
is again column vectors; diagonal action is coefficient action followed
by the representation matrix. Thus invariants give the ordinary
D_dR and (at unramified places) D_cris vector constructions.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.Groups.RSys

noncomputable section

open Arith.Local MumfordTate Deep Matrix

variable {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]
variable (X : Sys K n) (p : Nat.Primes) (ι : qbar →+* Qpbar p)

def localMatrix (B : Type) [CommRing B] [Algebra ℚ_[p] B]
    (g : localGal K ι) : Matrix n n B :=
  (X.rhoAdic p (resK K ι g)).val.map (algebraMap _ _)

def dInvariant (v : n → BD p) : Prop :=
  ∀ g : localGal K ι, X.localMatrix p ι _ g *ᵥ (BD.act g.val ∘ v) = v

def cInvariant (v : n → BC p) : Prop :=
  ∀ g : localGal K ι, X.localMatrix p ι _ g *ᵥ (BC.act g.val ∘ v) = v

lemma localMatrix_map {A B : Type} [CommRing A] [CommRing B]
    [Algebra ℚ_[p] A] [Algebra ℚ_[p] B] (f : A →ₐ[ℚ_[p]] B)
    (g : localGal K ι) :
    (X.localMatrix p ι _ g).map f = X.localMatrix p ι _ g := by
  ext; simp [localMatrix]

omit [DecidableEq n] in
private lemma alg_mulVec {A B : Type} [CommRing A] [CommRing B]
    [Algebra ℚ_[p] A] [Algebra ℚ_[p] B] (f : A →ₐ[ℚ_[p]] B)
    (M : Matrix n n A) (v) :
    f ∘ (M *ᵥ v) = M.map f *ᵥ (f ∘ v) :=
  funext (f.toRingHom.map_mulVec M v)

lemma cInvariant_iff (v : n → BC p) :
    X.cInvariant p ι v ↔ X.dInvariant p ι ((BC p).val ∘ v) := by
  apply forall_congr'
  intro g
  have hi : Function.Injective (BC p).val := Subtype.val_injective
  have eq : (BC p).val ∘ (BC.act g.val ∘ v) = BD.act g.val ∘ ((BC p).val ∘ v) :=
    funext fun _ => BC.coe_act _ _
  rw [← hi.comp_left.eq_iff]
  rw [alg_mulVec,localMatrix_map,eq]

variable {X p ι}

lemma cInvariant.φ {v} (h : X.cInvariant p ι v) :
    X.cInvariant p ι (BC.φ ∘ v) := by
  intro g
  have eq : BC.φ ∘ (BC.act g.val ∘ v) = BC.act g.val ∘ (BC.φ ∘ v) :=
    funext fun _ => BC.φ_act _ _
  have := congrArg (BC.φ ∘ ·) (h g)
  beta_reduce at this
  rwa [alg_mulVec,localMatrix_map,eq] at this

lemma cInvariant.φ_pow {v} (h : X.cInvariant p ι v) (r : ℕ) :
    X.cInvariant p ι ((BC.φ^r) ∘ v) := by
  induction r with
  | zero => rw [pow_zero]; exact h
  | succ r ih => rw [pow_succ']; exact ih.φ

private lemma left_inv {R : Type} [CommRing R] (P : GL n R) (v) :
    (P⁻¹).val *ᵥ (P.val *ᵥ v) = v := by
  rw [mulVec_mulVec, Units.inv_mul, one_mulVec]

namespace IsDeRham

lemma invariant_iff (hx : X.IsDeRham) (v) :
    X.dInvariant p ι v ↔
      ∀ g : localGal K ι, BD.act g.val ∘ ((X.ppD p ι).val *ᵥ v) =
        (X.ppD p ι).val *ᵥ v := by
  apply forall_congr'
  intro g
  let a := (BD.act g.val).toAlgHom
  have e : (X.ppD p ι).val.map a = (X.ppD p ι).val * X.localMatrix p ι _ g :=
    congrArg Units.val (hx.equivariant p ι g)
  have hi : Function.Injective (X.ppD p ι).val.mulVec :=
    Function.LeftInverse.injective (left_inv _)
  change _ ↔ a ∘ _ = _
  rw [alg_mulVec,e,← mulVec_mulVec, hi.eq_iff]
  rfl

variable [NumberField K]

lemma invariant_local (hx : X.IsDeRham) (v) :
    X.dInvariant p ι v ↔
      ∀ i, ∃ a : localField K ι, algebraMap _ (BD p) a = ((X.ppD p ι).val *ᵥ v) i := by
  rw [hx.invariant_iff]
  refine ⟨fun h i => BD.mem_local_of_fixed K ι _ (fun g => congrFun (h g) i),
    fun h g => funext fun i => ?_⟩
  obtain ⟨a,e⟩ := h i
  rw [Function.comp_apply,← e,BD.act_local]

/-- D_dR comparison in invariant-vector coordinates. -/
lemma ddR (hx : X.IsDeRham) (v) :
    X.dInvariant p ι v ↔
      ∃ a : n → localField K ι, v = ((X.ppD p ι)⁻¹).val *ᵥ (algebraMap _ _ ∘ a) := by
  rw [hx.invariant_local]
  constructor
  · intro h
    choose a ha using h
    exact ⟨a, by rw [show algebraMap _ (BD p) ∘ a = _ from funext ha,left_inv]⟩
  · rintro ⟨a,rfl⟩
    rw [mulVec_mulVec,Units.mul_inv,one_mulVec]
    exact fun i => ⟨a i,rfl⟩

end IsDeRham

namespace InverseCrystalline

variable [NumberField K]

lemma column_invariant (h : X.InverseCrystalline p ι) (hx : X.IsDeRham) (j : n) :
    X.cInvariant p ι (fun i => X.pci p ι i j) := by
  rw [cInvariant_iff, hx.ddR]
  refine ⟨Pi.single j 1,?_⟩
  have e : algebraMap (localField K ι) (BD p) ∘ Pi.single j 1 = Pi.single j 1 := by
    funext i
    simp only [Function.comp_apply,Pi.single_apply]
    split <;> simp
  rw [e,mulVec_single_one,← h.pci_val hx]
  rfl

/-- D_cris vector-space comparison at unramified places. -/
lemma dcris (h : X.InverseCrystalline p ι) (hx : X.IsDeRham)
    (hu : localField K ι ≤ unram p) (v) :
    X.cInvariant p ι v ↔
      ∃ a : n → localField K ι, v = X.pci p ι *ᵥ (BC.scalar hu ∘ a) := by
  rw [cInvariant_iff,hx.ddR]
  apply exists_congr
  intro a
  have hi : Function.Injective (BC p).val := Subtype.val_injective
  have e : (BC p).val ∘ (BC.scalar hu ∘ a) = algebraMap _ _ ∘ a :=
    funext fun i => BC.coe_scalar hu (a i)
  rw [← e,← h.pci_val hx,← alg_mulVec,hi.comp_left.eq_iff]

lemma crD_local_entry (h : X.InverseCrystalline p ι) (hx : X.IsDeRham) (i j : n) :
    ∃ a : localField K ι, algebraMap _ (BD p) a = X.crD p ι i j := by
  have t := (h.column_invariant hx j).φ_pow (resDeg K ι)
  rw [cInvariant_iff,hx.invariant_local] at t
  rw [crD_def]
  exact t i

end InverseCrystalline

lemma Crystalline.pci_unit (h : X.Crystalline p ι) : IsUnit (X.pci p ι) := by
  choose w hw using fun i j => (crSubring_mem ..).mp (h.forward i j)
  let W : Matrix n n (BC p) := Matrix.of w
  have he : W.map (crEmbed p ι) = (X.pp p ι).val := Matrix.ext hw
  refine ⟨⟨_,W,?_,?_⟩,rfl⟩
  all_goals
    apply Matrix.map_injective (crEmbed_inj p ι)
    beta_reduce
    rw [Matrix.map_mul,h.inverse.pci_emb,he,
      Matrix.map_one _ (map_zero _) (map_one _)]
  · exact Units.inv_mul _
  · exact Units.mul_inv _

variable (X p ι)

/-- Frobenius iterate over the local field, in dR coordinates. -/
def crLocal : Matrix n n (localField K ι) :=
  (X.crD p ι).map (Function.invFun (algebraMap _ (BD p)))

variable {X p ι}

namespace InverseCrystalline

variable [NumberField K]

lemma crLocal_D (h : X.InverseCrystalline p ι) (hx : X.IsDeRham) :
    (X.crLocal p ι).map (algebraMap _ _) = X.crD p ι := by
  ext i j
  exact Function.invFun_eq (h.crD_local_entry hx i j)

lemma crLocal_emb (h : X.InverseCrystalline p ι) (hx : X.IsDeRham) :
    (X.crLocal p ι).map (localEmb K ι) = (X.cr pPhi p ι).val := by
  rw [← h.crD_emb hx,← h.crLocal_D hx]
  rfl

lemma crLocal_unit (h : X.InverseCrystalline p ι) (hx : X.IsDeRham) :
    IsUnit (X.crLocal p ι) := by
  rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero,
    ← map_ne_zero (localEmb K ι),(localEmb K ι).map_det]
  change ((X.crLocal p ι).map (localEmb K ι)).det ≠ 0
  rw [h.crLocal_emb hx,
    ← isUnit_iff_ne_zero,← isUnit_iff_isUnit_det]
  exact Units.isUnit _

lemma pci_frob (h : X.InverseCrystalline p ι) (hx : X.IsDeRham)
    (hu : localField K ι ≤ unram p) :
    (X.pci p ι).map (BC.φ ^ resDeg K ι) =
      X.pci p ι * (X.crLocal p ι).map (BC.scalar hu) := by
  rw [← h.cr_eq_iff,← h.crLocal_emb hx]
  ext
  exact (crEmbed_scalar hu _).symm

lemma dcris_frob (h : X.InverseCrystalline p ι) (hx : X.IsDeRham)
    (hu : localField K ι ≤ unram p) (v) :
    (BC.φ ^ resDeg K ι) ∘ (X.pci p ι *ᵥ (BC.scalar hu ∘ v)) =
      X.pci p ι *ᵥ (BC.scalar hu ∘ (X.crLocal p ι *ᵥ v)) := by
  rw [alg_mulVec,h.pci_frob hx hu,alg_mulVec,mulVec_mulVec]
  congr 1
  exact funext fun i => BC.φ_pow_scalar hu (v i)

lemma cr_fixed (h : X.InverseCrystalline p ι) (hx : X.IsDeRham)
    (hu : localField K ι ≤ unram p) :
    twist (pPhi.over K p ι) (X.cr pPhi p ι) = X.cr pPhi p ι := by
  apply Units.ext
  ext i j
  change pPhi.over K p ι ((X.cr pPhi p ι).val i j) = _
  rw [← h.crLocal_emb hx,Matrix.map_apply,pPhi_over_fixed p hu]

end InverseCrystalline

open Filter

theorem IsDeRham.crFixed [NumberField K] (hx : X.IsDeRham)
    (h : ∀ᶠ p in cofinite, ∀ ι, X.InverseCrystalline p ι) :
    X.CrFixed pPhi := by
  filter_upwards [h,eventually_localField_le_unram K] with p hp hu ι
  exact (hp ι).cr_fixed hx (hu ι)

section Q

variable {Z : Sys ⊥ n}

lemma InverseCrystalline.crD_qp (h : Z.InverseCrystalline p ι) (hx : Z.IsDeRham) :
    ∃ A : Matrix n n ℚ_[p], A.map (algebraMap _ _) = Z.crD p ι := by
  have e (i j) := h.crD_local_entry hx i j
  rw [localField_bot] at e
  choose x hx using e
  choose y hy using fun i j => (show ∃ y, algebraMap ℚ_[p] (Qpbar p) y = x i j from
    (x i j).property)
  exact ⟨Matrix.of y, Matrix.ext fun i j => by
    rw [Matrix.map_apply,of_apply,IsScalarTower.algebraMap_apply _ (Qpbar p),hy]
    exact hx i j⟩

lemma InverseCrystalline.cr_qp (h : Z.InverseCrystalline p ι) (hx : Z.IsDeRham) :
    ∃ A : Matrix n n ℚ_[p],
      A.map ((pEmbed p ι).comp (algebraMap _ _)) = (Z.cr pPhi p ι).val := by
  obtain ⟨A,e⟩ := h.crD_qp hx
  exact ⟨A,by rw [← h.crD_emb hx,← e]; rfl⟩

end Q

lemma fdR_type_zero (ht : ∀ x, X.T (.hod x) = 1) :
    X.FdR RI.hod 0 = ⊤ ∧ X.FdR RI.hod 1 = ⊥ := by
  constructor
  · have h (v) : v ∈ X.F RI.hod 0 :=
      X.hodgePiece_le_F _ (0,0) (mem_hodgePiece.mpr (by
        intro t
        rw [ht,Units.val_one,one_mulVec]
        simp [hodgeChar]))
    refine top_unique fun v _ => Submodule.mem_map.mpr ⟨_, h ((X.P⁻¹).val *ᵥ v), ?_⟩
    rw [mulVecLin_apply,mulVec_mulVec,Units.mul_inv,one_mulVec]
  · have h : X.F RI.hod 1 = ⊥ := by
      refine bot_unique (iSup₂_le fun i hi v hv => ?_)
      let t : HT := (Units.mk0 2 (by norm_num), 1)
      have e := mem_hodgePiece.mp hv t
      rw [ht,Units.val_one,one_mulVec] at e
      have hz : hodgeChar i t ≠ 1 := by
        intro eq
        have := congrArg norm eq
        simp [hodgeChar,t] at this
        exact (one_lt_zpow₀ (by norm_num : (1:ℝ)<2) (by omega : 0 < i.1)).ne' this
      change v = 0
      by_contra hn
      exact hz (smul_left_injective ℂ hn (by beta_reduce; rw [one_smul,← e]))
    rw [FdR,h,dRSub,Submodule.map_bot]

section Q

variable {Z : Sys ⊥ n}

lemma InverseCrystalline.cr_integral (h : Z.InverseCrystalline p ι) (hx : Z.IsDeRham)
    (ht : ∀ x, Z.T (.hod x) = 1) (f : Polynomial ℚ)
    (hf : (Z.cr pPhi p ι).val.charpoly = f.map (algebraMap ℚ ℂ)) (j) :
    ‖(f.coeff j : ℚ_[p])‖ ≤ 1 := by
  obtain ⟨A,hA⟩ := h.cr_qp hx
  let e := (pEmbed p ι).comp (algebraMap ℚ_[p] _)
  have hc : A.charpoly.coeff j = (f.coeff j : ℚ_[p]) := by
    apply e.injective
    rw [← Polynomial.coeff_map,← charpoly_map,hA,hf,Polynomial.coeff_map,map_ratCast]
    rfl
  obtain ⟨top,bot⟩ := fdR_type_zero ht
  rw [← hc]
  refine BC.slope_matrix (Z.pci p ι) (Z.ppD p ι).val A ?_ ?_ ?_ ?_ j
  · intro a b
    change ((Z.pci p ι).map (BC p).val) a b ∈ _
    rw [h.pci_val hx]
    exact (hx.filtered p ι).col_mem 0 a b (by rw [top]; trivial)
  · exact fun a b => (hx.filtered p ι).row_mem 0 a b (by simp [bot])
  · rw [h.pci_val hx,Units.mul_inv]
  · rw [← pow_one BC.φ, ← resDeg_bot ι,← h.cr_eq_iff,← hA]
    ext
    simp only [Matrix.map_apply,crEmbed_apply,Subalgebra.coe_algebraMap,RingHom.comp_apply]

theorem IsDeRham.crIntegral (hx : Z.IsDeRham)
    (h : ∀ᶠ p in cofinite, ∀ ι, Z.InverseCrystalline p ι) :
    Z.CrIntegral pPhi := by
  intro ht
  filter_upwards [h] with p hp ι
  exact (hp ι).cr_integral hx ht

end Q

end
end OAI.NumberTheory.Transcendence.Groups.RSys
