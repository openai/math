module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMaps
public import OAI.NumberTheory.Transcendence.Groups.RSys.Biprod
public import OAI.NumberTheory.Transcendence.Groups.RSys.RectField

/-!
# More maps

Elementary compatible maps: linear operations, biproducts, tensor
and dual. Uses/adapts in particular Groups.RSys.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open Groups Matrix
open scoped Kronecker

section

variable {A B i j k l : Type} [CommRing A] [CommRing B] (φ : A →+* B)

/-- Cf OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Twist.Basic. -/
lemma map_kron (M : Matrix i j A) (N : Matrix k l A) :
    (M ⊗ₖ N).map φ = M.map φ ⊗ₖ N.map φ := by
  ext; exact map_mul φ _ _

lemma map_scale [Algebra ℚ A] [Algebra ℚ B] (q : ℚ) (M : Matrix i j A) :
    (q • M).map φ = q • M.map φ := by
  ext; exact map_rat_smul φ q _

lemma map_plus (M N : Matrix i j A) :
    (M + N).map φ = M.map φ + N.map φ := Matrix.map_add φ φ.map_add _ _

lemma map_minus (M : Matrix i j A) :
    (-M).map φ = -M.map φ := Matrix.map_neg φ φ.map_neg _

lemma map_sumBlock (M : Matrix i j A) (N : Matrix k l A) :
    (fromBlocks M 0 0 N).map φ = fromBlocks (M.map φ) 0 0 (N.map φ) := by
  simp [fromBlocks_map]

end

variable {p : ℕ} [Fact p.Prime] {H J : Hall}
  {n m k l : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  [DecidableEq k] [Fintype k] [DecidableEq l] [Fintype l]

namespace HodgeSystem.Map

variable {X : HodgeSystem p H n} {Y : HodgeSystem p H m} {Z : HodgeSystem p H k} {W : HodgeSystem p H l}

instance : Zero (X.Map Y) := ⟨{
  β := 0
  ar _ _ _ := by simp
  morph _ := isHom_of_intertwine _ (fun _ => by simp)
}⟩

instance : Add (X.Map Y) := ⟨fun f g => {
  β := f.β + g.β
  ar _ _ _ := by rw [map_plus, Matrix.add_mul, Matrix.mul_add, f.ar, g.ar]
  morph s := isHom_of_intertwine _ (fun _ => by
    rw [map_plus, Matrix.add_mul, Matrix.mul_add, (f.morph s).comm, (g.morph s).comm])
}⟩

instance : Neg (X.Map Y) := ⟨fun f => {
  β := -f.β
  ar _ _ _ := by rw [map_minus, Matrix.neg_mul, Matrix.mul_neg, f.ar]
  morph s := isHom_of_intertwine _ (fun _ => by
    rw [map_minus, Matrix.neg_mul, Matrix.mul_neg, (f.morph s).comm])
}⟩

instance : SMul ℚ (X.Map Y) := ⟨fun q f => {
  β := q • f.β
  ar _ _ _ := by rw [map_scale, Matrix.smul_mul, Matrix.mul_smul, f.ar]
  morph s := isHom_of_intertwine _ (fun _ => by
    rw [map_scale, Matrix.smul_mul, Matrix.mul_smul, (f.morph s).comm])
}⟩

def pair (f : X.Map Y) (g : X.Map Z) : X.Map (Y.sum Z) where
  β := fromRows f.β g.β
  ar s t r := by
    simp only [fromRows_map, HodgeSystem.sum_toRod, ArithmeticSystem.sum_tr]
    exact (msq_fromRows (f.ar s t r).symm (g.ar s t r).symm).symm
  morph s := isHom_of_intertwine _ (fun u => by
    simp only [fromRows_map, HodgeSystem.sum_fiber, MHS.sum_action]
    exact msq_fromRows ((f.morph s).comm u) ((g.morph s).comm u))

def copair (f : X.Map Y) (g : Z.Map Y) : (X.sum Z).Map Y where
  β := fromCols f.β g.β
  ar s t r := by
    simp only [fromCols_map, HodgeSystem.sum_toRod, ArithmeticSystem.sum_tr]
    exact (msq_fromCols (f.ar s t r).symm (g.ar s t r).symm).symm
  morph s := isHom_of_intertwine _ (fun u => by
    simp only [fromCols_map, HodgeSystem.sum_fiber, MHS.sum_action]
    exact msq_fromCols ((f.morph s).comm u) ((g.morph s).comm u))

def sum (f : X.Map Y) (g : Z.Map W) : (X.sum Z).Map (Y.sum W) where
  β := fromBlocks f.β 0 0 g.β
  ar s t r := by
    simp only [map_sumBlock, HodgeSystem.sum_toRod, ArithmeticSystem.sum_tr]
    exact (msq_sum (f.ar s t r).symm (g.ar s t r).symm).symm
  morph s := isHom_of_intertwine _ (fun u => by
    simp only [map_sumBlock, HodgeSystem.sum_fiber, MHS.sum_action]
    exact msq_sum ((f.morph s).comm u) ((g.morph s).comm u))

def tensor (f : X.Map Y) (g : Z.Map W) : (X.tensor Z).Map (Y.tensor W) where
  β := f.β ⊗ₖ g.β
  ar s t r := by
    simp only [map_kron, HodgeSystem.tensor_toArithmeticSystem, ArithmeticSystem.tensor_tr]
    exact (msq_tens (f.ar s t r).symm (g.ar s t r).symm).symm
  morph s := isHom_of_intertwine _ (fun u => by
    simp only [map_kron, HodgeSystem.tensor_fiber, MHS.tens_action]
    exact msq_tens ((f.morph s).comm u) ((g.morph s).comm u))

def dual (f : X.Map Y) : Y.dual.Map X.dual where
  β := f.βᵀ
  ar s t r := by
    simp only [transpose_map, HodgeSystem.dual_toArithmeticSystem, ArithmeticSystem.dual_tr]
    exact (msq_dual (f.ar s t r).symm).symm
  morph s := isHom_of_intertwine _ (fun u => by
    simp only [transpose_map, HodgeSystem.dual_fiber, MHS.dual_action]
    exact msq_dual ((f.morph s).comm u))

section
variable (X Y)

def inl : X.Map (X.sum Y) := pair (.id X) 0
def inr : Y.Map (X.sum Y) := pair 0 (.id Y)
def fst : (X.sum Y).Map X := copair (.id X) 0
def snd : (X.sum Y).Map Y := copair 0 (.id Y)

end

@[simp] lemma zero_β : (0 : X.Map Y).β = 0 := rfl
@[simp] lemma add_β (f g : X.Map Y) : (f + g).β = f.β + g.β := rfl
@[simp] lemma neg_β (f : X.Map Y) : (-f).β = -f.β := rfl
@[simp] lemma smul_β (q : ℚ) (f : X.Map Y) : (q • f).β = q • f.β := rfl
@[simp] lemma pair_β (f : X.Map Y) (g : X.Map Z) :
    (pair f g).β = fromRows f.β g.β := rfl
@[simp] lemma copair_β (f : X.Map Y) (g : Z.Map Y) :
    (copair f g).β = fromCols f.β g.β := rfl
@[simp] lemma sum_β (f : X.Map Y) (g : Z.Map W) :
    (sum f g).β = fromBlocks f.β 0 0 g.β := rfl
@[simp] lemma tensor_β (f : X.Map Y) (g : Z.Map W) :
    (tensor f g).β = f.β ⊗ₖ g.β := rfl
@[simp] lemma dual_β (f : X.Map Y) :
    (dual f).β = f.βᵀ := rfl
@[simp] lemma inl_β : (inl X Y).β = matInl n m ℚ := rfl
@[simp] lemma inr_β : (inr X Y).β = matInr n m ℚ := rfl
@[simp] lemma fst_β : (fst X Y).β = matFst n m ℚ := rfl
@[simp] lemma snd_β : (snd X Y).β = matSnd n m ℚ := rfl

variable {f : X.Map Y} {g : Z.Map W}

@[simp] lemma mono_dual : f.dual.Mono ↔ f.Epi := minj_transpose
@[simp] lemma epi_dual : f.dual.Epi ↔ f.Mono := msurj_transpose

lemma mono_sum (hf : f.Mono) (hg : g.Mono) : (f.sum g).Mono := minj_sum hf hg
lemma epi_sum (hf : f.Epi) (hg : g.Epi) : (f.sum g).Epi := msurj_sum hf hg

lemma mono_tensor (hf : f.Mono) (hg : g.Mono) : (f.tensor g).Mono := minj_kronecker hf hg
lemma epi_tensor (hf : f.Epi) (hg : g.Epi) : (f.tensor g).Epi := msurj_kronecker hf hg

@[simp] lemma mono_inl : (inl X Y).Mono := minj_matInl
@[simp] lemma mono_inr : (inr X Y).Mono := minj_matInr
@[simp] lemma epi_fst : (fst X Y).Epi := msurj_matFst
@[simp] lemma epi_snd : (snd X Y).Epi := msurj_matSnd

end HodgeSystem.Map

namespace Panel.Map

variable {X : Panel p H n} {Y : Panel p H m} {Z : Panel p H k} {W : Panel p H l}

instance : Zero (X.Map Y) := ⟨{
  toMap := 0
  dR := 0
  comm _ := by simp
}⟩

instance : Add (X.Map Y) := ⟨fun f g => {
  toMap := f.toMap + g.toMap
  dR := f.dR + g.dR
  comm _ := by
    rw [map_plus, HodgeSystem.Map.add_β, map_plus, Matrix.add_mul, Matrix.mul_add, f.comm, g.comm]
}⟩

instance : Neg (X.Map Y) := ⟨fun f => {
  toMap := -f.toMap
  dR := -f.dR
  comm _ := by
    rw [map_minus, HodgeSystem.Map.neg_β, map_minus, Matrix.neg_mul, Matrix.mul_neg, f.comm]
}⟩

instance : SMul ℚ (X.Map Y) := ⟨fun q f => {
  toMap := q • f.toMap
  dR := q • f.dR
  comm _ := by
    rw [map_scale, HodgeSystem.Map.smul_β, map_scale, Matrix.smul_mul, Matrix.mul_smul, f.comm]
}⟩

def pair (f : X.Map Y) (g : X.Map Z) : X.Map (Y.sum Z) where
  toMap := .pair f.toMap g.toMap
  dR := fromRows f.dR g.dR
  comm s := by
    simp only [Panel.sum_toRail, HodgeSystem.Map.pair_β, fromRows_map, Panel.sum_P]
    exact (msq_fromRows (f.comm s).symm (g.comm s).symm).symm

def copair (f : X.Map Y) (g : Z.Map Y) : (X.sum Z).Map Y where
  toMap := .copair f.toMap g.toMap
  dR := fromCols f.dR g.dR
  comm s := by
    simp only [Panel.sum_toRail, HodgeSystem.Map.copair_β, fromCols_map, Panel.sum_P]
    exact (msq_fromCols (f.comm s).symm (g.comm s).symm).symm

def sum (f : X.Map Y) (g : Z.Map W) : (X.sum Z).Map (Y.sum W) where
  toMap := .sum f.toMap g.toMap
  dR := fromBlocks f.dR 0 0 g.dR
  comm s := by
    simp only [Panel.sum_toRail, HodgeSystem.Map.sum_β, map_sumBlock, Panel.sum_P]
    exact (msq_sum (f.comm s).symm (g.comm s).symm).symm

def tensor (f : X.Map Y) (g : Z.Map W) : (X.tensor Z).Map (Y.tensor W) where
  toMap := .tensor f.toMap g.toMap
  dR := f.dR ⊗ₖ g.dR
  comm s := by
    simp only [Panel.tensor_toRail, HodgeSystem.Map.tensor_β, map_kron, Panel.tensor_P]
    exact (msq_tens (f.comm s).symm (g.comm s).symm).symm

def dual (f : X.Map Y) : Y.dual.Map X.dual where
  toMap := .dual f.toMap
  dR := f.dRᵀ
  comm s := by
    simp only [Panel.dual_toRail, HodgeSystem.Map.dual_β, transpose_map, Panel.dual_P]
    exact (msq_dual (f.comm s).symm).symm

section
variable (X Y)

def inl : X.Map (X.sum Y) := pair (.id X) 0
def inr : Y.Map (X.sum Y) := pair 0 (.id Y)
def fst : (X.sum Y).Map X := copair (.id X) 0
def snd : (X.sum Y).Map Y := copair 0 (.id Y)

end

@[simp] lemma zero_β : (0 : X.Map Y).β = 0 := rfl
@[simp] lemma add_β (f g : X.Map Y) : (f + g).β = f.β + g.β := rfl
@[simp] lemma neg_β (f : X.Map Y) : (-f).β = -f.β := rfl
@[simp] lemma smul_β (q : ℚ) (f : X.Map Y) : (q • f).β = q • f.β := rfl
@[simp] lemma pair_β (f : X.Map Y) (g : X.Map Z) :
    (pair f g).β = fromRows f.β g.β := rfl
@[simp] lemma copair_β (f : X.Map Y) (g : Z.Map Y) :
    (copair f g).β = fromCols f.β g.β := rfl
@[simp] lemma sum_β (f : X.Map Y) (g : Z.Map W) :
    (sum f g).β = fromBlocks f.β 0 0 g.β := rfl
@[simp] lemma tensor_β (f : X.Map Y) (g : Z.Map W) :
    (tensor f g).β = f.β ⊗ₖ g.β := rfl
@[simp] lemma dual_β (f : X.Map Y) :
    (dual f).β = f.βᵀ := rfl
@[simp] lemma inl_β : (inl X Y).β = matInl n m ℚ := rfl
@[simp] lemma inr_β : (inr X Y).β = matInr n m ℚ := rfl
@[simp] lemma fst_β : (fst X Y).β = matFst n m ℚ := rfl
@[simp] lemma snd_β : (snd X Y).β = matSnd n m ℚ := rfl

@[simp] lemma zero_dR : (0 : X.Map Y).dR = 0 := rfl
@[simp] lemma add_dR (f g : X.Map Y) : (f + g).dR = f.dR + g.dR := rfl
@[simp] lemma neg_dR (f : X.Map Y) : (-f).dR = -f.dR := rfl
@[simp] lemma smul_dR (q : ℚ) (f : X.Map Y) : (q • f).dR = q • f.dR := rfl
@[simp] lemma pair_dR (f : X.Map Y) (g : X.Map Z) :
    (pair f g).dR = fromRows f.dR g.dR := rfl
@[simp] lemma copair_dR (f : X.Map Y) (g : Z.Map Y) :
    (copair f g).dR = fromCols f.dR g.dR := rfl
@[simp] lemma sum_dR (f : X.Map Y) (g : Z.Map W) :
    (sum f g).dR = fromBlocks f.dR 0 0 g.dR := rfl
@[simp] lemma tensor_dR (f : X.Map Y) (g : Z.Map W) :
    (tensor f g).dR = f.dR ⊗ₖ g.dR := rfl
@[simp] lemma dual_dR (f : X.Map Y) :
    (dual f).dR = f.dRᵀ := rfl
@[simp] lemma inl_dR : (inl X Y).dR = matInl n m H.A := rfl
@[simp] lemma inr_dR : (inr X Y).dR = matInr n m H.A := rfl
@[simp] lemma fst_dR : (fst X Y).dR = matFst n m H.A := rfl
@[simp] lemma snd_dR : (snd X Y).dR = matSnd n m H.A := rfl

variable {f : X.Map Y} {g : Z.Map W}

@[simp] lemma mono_dual : f.dual.Mono ↔ f.Epi := minj_transpose
@[simp] lemma epi_dual : f.dual.Epi ↔ f.Mono := msurj_transpose

lemma mono_sum (hf : f.Mono) (hg : g.Mono) : (f.sum g).Mono := minj_sum hf hg
lemma epi_sum (hf : f.Epi) (hg : g.Epi) : (f.sum g).Epi := msurj_sum hf hg

lemma mono_tensor (hf : f.Mono) (hg : g.Mono) : (f.tensor g).Mono := minj_kronecker hf hg
lemma epi_tensor (hf : f.Epi) (hg : g.Epi) : (f.tensor g).Epi := msurj_kronecker hf hg

@[simp] lemma mono_inl : (inl X Y).Mono := minj_matInl
@[simp] lemma mono_inr : (inr X Y).Mono := minj_matInr
@[simp] lemma epi_fst : (fst X Y).Epi := msurj_matFst
@[simp] lemma epi_snd : (snd X Y).Epi := msurj_matSnd

end Panel.Map

namespace HodgeSystem.Map

variable {X : HodgeSystem p H n} {Y : HodgeSystem p H m} {Z : HodgeSystem p H k}

lemma Mono.map {f : X.Map Y} (h : f.Mono) {L : Type} [Field L] (i : ℚ →+* L) :
    Function.Injective (f.β.map i).mulVec := (injective_mulVec_map_iff ..).mpr h

lemma Epi.map {f : X.Map Y} (h : f.Epi) {L : Type} [Field L] (i : ℚ →+* L) :
    Function.Surjective (f.β.map i).mulVec := (surjective_mulVec_map_iff ..).mpr h

theorem lift_mono (g : Y.Map Z) (h : g.Mono) (f : X.Map Z)
    (a : Matrix m n ℚ) (e : g.β * a = f.β) : ∃ u : X.Map Y, u.β = a :=
  ⟨{ β := a
     ar s t r := by
       symm
       apply msq_cancel_left (g.ar s t r).symm (h.map _)
       rw [← Matrix.map_mul, e]; exact (f.ar ..).symm
     morph s := isHom_of_intertwine _ fun v => by
       apply msq_cancel_left ((g.morph s).comm v) (h.map _)
       rw [← Matrix.map_mul, e]; exact (f.morph _).comm _
   }, rfl⟩

theorem desc_epi (g : X.Map Y) (h : g.Epi) (f : X.Map Z)
    (a : Matrix k m ℚ) (e : a * g.β = f.β) : ∃ u : Y.Map Z, u.β = a :=
  ⟨{ β := a
     ar s t r := by
       symm
       apply msq_cancel_right (g.ar s t r).symm (h.map _)
       rw [← Matrix.map_mul, e]; exact (f.ar ..).symm
     morph s := isHom_of_intertwine _ fun v => by
       apply msq_cancel_right ((g.morph s).comm v) (h.map _)
       rw [← Matrix.map_mul, e]; exact (f.morph _).comm _
   }, rfl⟩

end HodgeSystem.Map

namespace Panel.Map

variable [Clarity] {X : Panel p H n} {Y : Panel p H m} {Z : Panel p H k}

theorem eq_iff (a b : X.Map Y) : a = b ↔ a.β = b.β :=
  ⟨by rintro rfl; rfl, a.rankFacts.ext b⟩

theorem lift_mono (g : Y.Map Z) (h : g.Mono) (f : X.Map Z)
    (a : Matrix m n ℚ) (e : g.β * a = f.β) : ∃ u : X.Map Y, u.β = a := by
  obtain ⟨u,rfl⟩ := g.toMap.lift_mono h f.toMap a e
  obtain ⟨G,hG⟩ := g.rankFacts.left h
  refine ⟨⟨u, G * f.dR, fun s => ?_⟩, rfl⟩
  rw [Matrix.map_mul, ← eq_gl_inv_mul, (eq_gl_inv_mul.mpr (f.comm s)), ← e, Matrix.map_mul,
    Matrix.mul_assoc (g.β.map _), ← Matrix.mul_assoc ((Z.P s)⁻¹).val, ← msq_inv (g.comm s).symm,
    Matrix.mul_assoc (g.dR.map _), ← Matrix.mul_assoc, ← Matrix.map_mul, hG]
  simp

theorem desc_epi (g : X.Map Y) (h : g.Epi) (f : X.Map Z)
    (a : Matrix k m ℚ) (e : a * g.β = f.β) : ∃ u : Y.Map Z, u.β = a := by
  obtain ⟨u,rfl⟩ := g.toMap.desc_epi h f.toMap a e
  obtain ⟨G,hG⟩ := g.rankFacts.right h
  refine ⟨⟨u, f.dR * G, fun s => ?_⟩, rfl⟩
  rw [Matrix.map_mul, ← Matrix.mul_assoc, f.comm, ← e, Matrix.map_mul, Matrix.mul_assoc
    (u.β.map _) (g.β.map _), ← g.comm, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.map_mul, hG]
  simp

theorem exists_lift (g : Y.Map Z) (h : g.Mono) (f : X.Map Z)
    (le : f.β.mulVecLin.range ≤ g.β.mulVecLin.range) :
    ∃ u : X.Map Y, g.comp u = f := by
  obtain ⟨a,e⟩ := mat_range_lift le
  obtain ⟨u,rfl⟩ := g.lift_mono h f a e
  exact ⟨u,(eq_iff ..).mpr e⟩

theorem exists_desc (g : X.Map Y) (h : g.Epi) (f : X.Map Z)
    (le : g.β.mulVecLin.ker ≤ f.β.mulVecLin.ker) :
    ∃ u : Y.Map Z, u.comp g = f := by
  obtain ⟨a,e⟩ := mat_ker_desc h le
  obtain ⟨u,rfl⟩ := g.desc_epi h f a e
  exact ⟨u,(eq_iff ..).mpr e⟩

theorem exists_inverse (f : X.Map Y) (h : f.Mono) (k : f.Epi) :
    ∃ g : Y.Map X, g.comp f = .id X ∧ f.comp g = .id Y ∧ g.Mono ∧ g.Epi := by
  obtain ⟨a,l,r⟩ := exists_mat_inverse ⟨h,k⟩
  obtain ⟨g,rfl⟩ := f.lift_mono h (.id _) a r
  exact ⟨g,(eq_iff ..).mpr l, (eq_iff ..).mpr r, minj_of_leftInverse r,
    msurj_of_rightInverse l⟩

end Panel.Map

namespace Panel.SQ

variable {X : Panel p H n} {Y : Panel p H m} {Z : Panel p H k} {W : Panel p H l}

theorem sum (h : X.SQ Y) (k : Z.SQ W) : (X.sum Z).SQ (Y.sum W) := by
  obtain ⟨_,_,_,_,i,j,hi,hj⟩ := h
  obtain ⟨_,_,_,_,m,n,hm,hn⟩ := k
  exact ⟨_,_,_,_,i.sum m,j.sum n,Map.mono_sum hi hm,Map.epi_sum hj hn⟩

theorem tensor (h : X.SQ Y) (k : Z.SQ W) : (X.tensor Z).SQ (Y.tensor W) := by
  obtain ⟨_,_,_,_,i,j,hi,hj⟩ := h
  obtain ⟨_,_,_,_,m,n,hm,hn⟩ := k
  exact ⟨_,_,_,_,i.tensor m,j.tensor n,Map.mono_tensor hi hm,Map.epi_tensor hj hn⟩

end Panel.SQ

/-! ## Permuting indices -/

open MatrixApprox

section
variable {R a b c : Type} {A : Matrix a a R} {B : Matrix b b R} {C : Matrix c c R}
  {e : a ≃ b} {d : b ≃ c}

/-- Same entries under index permutation. -/
def ReindexedEntries (e : a ≃ b) (A : Matrix a a R) (B : Matrix b b R) : Prop :=
  ∀ i j, A i j = B (e i) (e j)

namespace ReindexedEntries

lemma symm (h : ReindexedEntries e A B) : ReindexedEntries e.symm B A := by
  intro i j
  rw [h, e.apply_symm_apply, e.apply_symm_apply]

lemma trans (h : ReindexedEntries e A B) (k : ReindexedEntries d B C) :
    ReindexedEntries (e.trans d) A C := fun i j => (h i j).trans (k _ _)

variable [CommRing R]

lemma square [Fintype a] [Fintype b] (h : ReindexedEntries e A B) :
    basisMap R e * A = B * basisMap R e := by
  have : reindex e e A = B := by
    ext i j; exact (h.symm i j).symm
  rw [msq_basisMap e e, this]

variable (A B C)

lemma assoc : ReindexedEntries (Equiv.prodAssoc ..) ((A ⊗ₖ B) ⊗ₖ C) (A ⊗ₖ (B ⊗ₖ C)) :=
  fun _ _ => mul_assoc _ _ _

lemma swap : ReindexedEntries (Equiv.prodComm ..) (A ⊗ₖ B) (B ⊗ₖ A) :=
  fun _ _ => mul_comm _ _

lemma unit :
    ReindexedEntries (Equiv.punitProd _) ((1 : Matrix Unit Unit R) ⊗ₖ A) A := by
  rintro ⟨⟨⟩,_⟩ _; simp

lemma distribute :
    ReindexedEntries (Equiv.sumProdDistrib ..) ((fromBlocks A 0 0 B) ⊗ₖ C)
      (fromBlocks (A ⊗ₖ C) 0 0 (B ⊗ₖ C)) := by
  rintro ⟨_|_, _⟩ ⟨_|_, _⟩
  · rfl
  · exact zero_mul _
  · exact zero_mul _
  · rfl

lemma distribute' :
    ReindexedEntries (Equiv.prodSumDistrib ..) (A ⊗ₖ (fromBlocks B 0 0 C))
      (fromBlocks (A ⊗ₖ B) 0 0 (A ⊗ₖ C)) := by
  rintro ⟨_, _|_⟩ ⟨_, _|_⟩
  · rfl
  · exact mul_zero _
  · exact mul_zero _
  · rfl

variable (a b c) in
lemma tate [DecidableEq a] [DecidableEq b] [DecidableEq c]
    {x y z : R} (h : x * y = z) (e : (a × b) ≃ c) :
    ReindexedEntries e ((x • (1 : Matrix a a R)) ⊗ₖ (y • (1 : Matrix b b R)))
      (z • (1 : Matrix c c R)) := by
  rintro ⟨i,j⟩ ⟨k,l⟩
  by_cases u : i = k <;> by_cases v : j = l <;> simp [one_apply, u, v, h]

end ReindexedEntries
end

lemma scalarPadic_val (x : ℤ_[p]ˣ) :
    (scalarPadic n x).val = (algebraMap ℤ_[p] ℚ_[p] x.val) • 1 := by
  change (GeneralLinearGroup.scalar n x).val.map (algebraMap ℤ_[p] ℚ_[p]) = _
  rw [scalar_val]
  ext i j
  by_cases h : i = j <;> simp [one_apply, h]

namespace HodgeSystem

structure ReindexedSystem (X : HodgeSystem p H n) (Y : HodgeSystem p H m) (e : n ≃ m) : Prop where
  tr (s t r) : ReindexedEntries e (X.tr s t r).val (Y.tr s t r).val
  action (s u) : ReindexedEntries e ((X.fiber s).action u).val ((Y.fiber s).action u).val

namespace ReindexedSystem

variable {X : HodgeSystem p H n} {Y : HodgeSystem p H m} {Z : HodgeSystem p H k}
  {e : n ≃ m} {d : m ≃ k}

lemma symm (h : X.ReindexedSystem Y e) : Y.ReindexedSystem X e.symm :=
  ⟨fun _ _ _ => (h.tr _ _ _).symm, fun _ _ => (h.action _ _).symm⟩

lemma trans (h : X.ReindexedSystem Y e) (g : Y.ReindexedSystem Z d) :
    X.ReindexedSystem Z (e.trans d) :=
  ⟨fun _ _ _ => (h.tr _ _ _).trans (g.tr _ _ _), fun _ _ => (h.action _ _).trans (g.action _ _)⟩

def map (h : X.ReindexedSystem Y e) : X.Map Y where
  β := basisMap ℚ e
  ar _ _ _ := by
    rw [basisMap_map]
    exact (h.tr _ _ _).square.symm
  morph _ := isHom_of_intertwine _ fun _ => by
    rw [basisMap_map]
    exact (h.action _ _).square

@[simp] lemma map_β (h : X.ReindexedSystem Y e) : h.map.β = basisMap ℚ e := rfl
lemma mono (h : X.ReindexedSystem Y e) : h.map.Mono := (mbij_basisMap _).1
lemma epi (h : X.ReindexedSystem Y e) : h.map.Epi := (mbij_basisMap _).2

variable (X Y Z)

lemma assoc :
    ((X.tensor Y).tensor Z).ReindexedSystem (X.tensor (Y.tensor Z)) (Equiv.prodAssoc ..) where
  tr _ _ _ := by
    simp only [tensor_toArithmeticSystem, ArithmeticSystem.tensor_tr]
    exact ReindexedEntries.assoc _ _ _
  action _ _ := by
    simp only [tensor_fiber, MHS.tens_action]
    exact ReindexedEntries.assoc _ _ _

lemma swap :
    (X.tensor Y).ReindexedSystem (Y.tensor X) (Equiv.prodComm ..) where
  tr _ _ _ := by
    simp only [tensor_toArithmeticSystem, ArithmeticSystem.tensor_tr]
    exact ReindexedEntries.swap _ _
  action _ _ := by
    simp only [tensor_fiber, MHS.tens_action]
    exact ReindexedEntries.swap _ _

lemma distribute :
    ((X.sum Y).tensor Z).ReindexedSystem ((X.tensor Z).sum (Y.tensor Z)) (Equiv.sumProdDistrib ..) where
  tr _ _ _ := by
    simp only [tensor_toArithmeticSystem, ArithmeticSystem.tensor_tr, sum_toRod, ArithmeticSystem.sum_tr]
    exact ReindexedEntries.distribute _ _ _
  action _ _ := by
    simp only [tensor_fiber, MHS.tens_action, sum_fiber, MHS.sum_action]
    exact ReindexedEntries.distribute _ _ _

lemma distribute' :
    (X.tensor (Y.sum Z)).ReindexedSystem ((X.tensor Y).sum (X.tensor Z)) (Equiv.prodSumDistrib ..) where
  tr _ _ _ := by
    simp only [tensor_toArithmeticSystem, ArithmeticSystem.tensor_tr, sum_toRod, ArithmeticSystem.sum_tr]
    exact ReindexedEntries.distribute' _ _ _
  action _ _ := by
    simp only [tensor_fiber, MHS.tens_action, sum_fiber, MHS.sum_action]
    exact ReindexedEntries.distribute' _ _ _

lemma unit :
    ((tate p H 0).tensor X).ReindexedSystem X (Equiv.punitProd _) where
  tr _ _ _ := by
    simp only [tensor_toArithmeticSystem, tate, powers_toRod, ArithmeticSystem.tensor_tr, ArithmeticSystem.powers_tr, zpow_zero,
      map_one, glTens_val, Units.val_one]
    exact ReindexedEntries.unit _
  action _ _ := by
    simp only [tensor_fiber, tate, powers_fiber, MHS.tens_action, glTens_val, MHS.step_action,
      neg_zero, show ((0,0) : ℤ × ℤ) = 0 from rfl, hodgeChar_zero, one_smul]
    exact ReindexedEntries.unit _

variable (p H) in
lemma powers (i j : ℤ) (c : (n × m) ≃ k) :
    ((HodgeSystem.powers p H n i).tensor (HodgeSystem.powers p H m j)).ReindexedSystem
      (HodgeSystem.powers p H k (i+j)) c where
  tr _ _ _ := by
    simp only [tensor_toArithmeticSystem, powers_toRod, ArithmeticSystem.tensor_tr, ArithmeticSystem.powers_tr, glTens_val,
      scalarPadic_val]
    exact ReindexedEntries.tate _ _ _ (by rw [zpow_add, Units.val_mul, map_mul]) _
  action _ _ := by
    simp only [tensor_fiber, powers_fiber, MHS.tens_action, glTens_val, MHS.step_action]
    exact ReindexedEntries.tate _ _ _ (by rw [← hodgeChar_add, neg_add]; rfl) _

end ReindexedSystem
end HodgeSystem

namespace Panel

structure ReindexedSystem (X : Panel p H n) (Y : Panel p H m) (e : n ≃ m) : Prop where
  rail : X.toHodgeSystem.ReindexedSystem Y.toHodgeSystem e
  period (s) : ReindexedEntries e (X.P s).val (Y.P s).val

namespace ReindexedSystem

variable {X : Panel p H n} {Y : Panel p H m} {Z : Panel p H k}
  {e : n ≃ m} {d : m ≃ k}

lemma symm (h : X.ReindexedSystem Y e) : Y.ReindexedSystem X e.symm :=
  ⟨h.rail.symm, fun _ => (h.period _).symm⟩

lemma trans (h : X.ReindexedSystem Y e) (g : Y.ReindexedSystem Z d) :
    X.ReindexedSystem Z (e.trans d) :=
  ⟨h.rail.trans g.rail, fun _ => (h.period _).trans (g.period _)⟩

def map (h : X.ReindexedSystem Y e) : X.Map Y where
  toMap := h.rail.map
  dR := basisMap H.A e
  comm _ := by
    rw [h.rail.map_β, basisMap_map, basisMap_map]
    exact (h.period _).square.symm

@[simp] lemma map_dR (h : X.ReindexedSystem Y e) : h.map.dR = basisMap H.A e := rfl

@[simp] lemma map_β (h : X.ReindexedSystem Y e) : h.map.β = basisMap ℚ e := rfl
lemma mono (h : X.ReindexedSystem Y e) : h.map.Mono := (mbij_basisMap _).1
lemma epi (h : X.ReindexedSystem Y e) : h.map.Epi := (mbij_basisMap _).2

variable (X Y Z)

lemma assoc :
    ((X.tensor Y).tensor Z).ReindexedSystem (X.tensor (Y.tensor Z)) (Equiv.prodAssoc ..) where
  rail := .assoc _ _ _
  period _ := by
    simp only [tensor_P]
    exact ReindexedEntries.assoc _ _ _

lemma swap :
    (X.tensor Y).ReindexedSystem (Y.tensor X) (Equiv.prodComm ..) where
  rail := .swap _ _
  period _ := by
    simp only [tensor_P]
    exact ReindexedEntries.swap _ _

lemma distribute :
    ((X.sum Y).tensor Z).ReindexedSystem ((X.tensor Z).sum (Y.tensor Z)) (Equiv.sumProdDistrib ..) where
  rail := .distribute _ _ _
  period _ := by
    simp only [tensor_P, sum_P]
    exact ReindexedEntries.distribute _ _ _

lemma distribute' :
    (X.tensor (Y.sum Z)).ReindexedSystem ((X.tensor Y).sum (X.tensor Z)) (Equiv.prodSumDistrib ..) where
  rail := .distribute' _ _ _
  period _ := by
    simp only [tensor_P, sum_P]
    exact ReindexedEntries.distribute' _ _ _

lemma unit :
    ((tate p H 0).tensor X).ReindexedSystem X (Equiv.punitProd _) where
  rail := .unit _
  period _ := by
    simp only [tensor_P, tate, powers_P, neg_zero, zpow_zero, map_one, glTens_val, Units.val_one]
    exact ReindexedEntries.unit _

variable (p H) in
lemma powers (i j : ℤ) (c : (n × m) ≃ k) :
    ((Panel.powers p H n i).tensor (Panel.powers p H m j)).ReindexedSystem
      (Panel.powers p H k (i+j)) c where
  rail := .powers _ _ _ _ _
  period _ := by
    simp only [tensor_P, powers_P, glTens_val, scalar_val]
    exact ReindexedEntries.tate _ _ _ (by rw [neg_add, zpow_add, Units.val_mul]) _

end ReindexedSystem
end Panel

section

omit [DecidableEq n] [DecidableEq m] [DecidableEq k]

variable {F L : Type} [Field F] [Field L]
  (j : F →+* L) (A : Matrix m n F) (B : Matrix k m F)

-- Ports OAI.NumberTheory.Transcendence.PeriodRelations.QObj.Tags (lighter imports).
omit [Fintype k] in
lemma mat_exact_rank :
    Function.Exact A.mulVec B.mulVec ↔
      B * A = 0 ∧ B.rank + A.rank = Fintype.card m := by
  have h := B.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at h
  rw [mat_exact_iff, ← mat_range_le_ker, ← h,
    show B.rank = Module.finrank _ B.mulVecLin.range from rfl,
    add_right_inj, show A.rank = Module.finrank _ A.mulVecLin.range from rfl]
  exact ⟨fun e => ⟨e.ge, by rw [e]⟩, fun h => (Submodule.eq_of_le_of_finrank_eq h.1 h.2).symm⟩

lemma mat_exact_scalar :
    Function.Exact (A.map j).mulVec (B.map j).mulVec ↔
      Function.Exact A.mulVec B.mulVec := by
  rw [mat_exact_rank, mat_exact_rank, rank_map, rank_map, ← Matrix.map_mul,
    ← Matrix.map_zero j, (Matrix.map_injective j.injective).eq_iff]
  exact map_zero _

end

namespace Panel.Map

variable [Clarity] {X : Panel p H n} {Y : Panel p H m} {Z : Panel p H k}
  {F : Type} [Field F] (x : H.A →+* F)

lemma eq_dR_iff (f g : X.Map Y) :
    f.dR.map x = g.dR.map x ↔ f = g :=
  ⟨f.rankFacts.ext_dR x g, by rintro rfl; rfl⟩

theorem exact_dR (f : X.Map Y) (g : Y.Map Z) :
    Function.Exact (f.dR.map x).mulVec (g.dR.map x).mulVec ↔
    Function.Exact f.β.mulVec g.β.mulVec := by
  rw [mat_exact_rank, mat_exact_rank,
    ← Matrix.map_mul, ← comp_dR, ← comp_β, ← zero_β (X := X) (Y := Z), ← eq_iff]
  have e : (0 : Matrix k n F) = (0 : X.Map Z).dR.map x := by simp
  rw [e, eq_dR_iff, f.rankFacts.rank, g.rankFacts.rank]

theorem range_dR (f : X.Map Z) (g : Y.Map Z) :
    (f.dR.map x).mulVecLin.range ≤ (g.dR.map x).mulVecLin.range ↔
    f.β.mulVecLin.range ≤ g.β.mulVecLin.range := by
  rw [range_le_iff_rank, range_le_iff_rank,
    ← fromCols_map, ← copair_dR, (f.copair g).rankFacts.rank, copair_β, g.rankFacts.rank]

theorem ker_dR (f : X.Map Y) (g : X.Map Z) :
    (f.dR.map x).mulVecLin.ker ≤ (g.dR.map x).mulVecLin.ker ↔
    f.β.mulVecLin.ker ≤ g.β.mulVecLin.ker := by
  rw [← dotPerp_le_iff, dotPerp_ker, dotPerp_ker,
    ← transpose_map, ← transpose_map, ← dual_dR, ← dual_dR, range_dR,
    dual_β, dual_β, ← dotPerp_ker, ← dotPerp_ker, dotPerp_le_iff]

theorem lift_dR (g : Y.Map Z) (h : g.Mono) (f : X.Map Z)
    (w : Matrix m n F) (e : g.dR.map x * w = f.dR.map x) :
    ∃ u : X.Map Y, u.dR.map x = w := by
  have le : f.β.mulVecLin.range ≤ g.β.mulVecLin.range := by
    rw [← range_dR x, ← e]; exact mat_range_mul_le ..
  obtain ⟨u,hu⟩ := g.exists_lift h f le
  refine ⟨u,mat_cancel_left ((g.dR_inj x).mp h) ?_⟩
  rw [e, ← Matrix.map_mul, ← comp_dR, hu]

theorem desc_dR (g : X.Map Y) (h : g.Epi) (f : X.Map Z)
    (w : Matrix k m F) (e : w * g.dR.map x = f.dR.map x) :
    ∃ u : Y.Map Z, u.dR.map x = w := by
  have le : g.β.mulVecLin.ker ≤ f.β.mulVecLin.ker := by
    rw [← ker_dR x, ← e]; exact mat_le_ker_mul ..
  obtain ⟨u,hu⟩ := g.exists_desc h f le
  refine ⟨u,mat_cancel_right ((g.dR_surj x).mp h) ?_⟩
  rw [e, ← Matrix.map_mul, ← comp_dR, hu]

end Panel.Map

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
