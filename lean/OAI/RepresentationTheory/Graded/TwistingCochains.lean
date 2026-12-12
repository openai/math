import OAI.RepresentationTheory.Graded.CommutingActions

/-!
Compatible graded actions and twisting cochains on tensor products of complexes.
-/

/-! Perturbing differentials by a twisting cochain. -/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

namespace DilationGroup
variable {N : Type} [Group N] {R : DilationGroup N}
  {U V W : Type}
  [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {C : Complex ℂ U} {D : Complex ℂ V} {E : Complex ℂ W}
  {α : RationalRep R.O U} {ρ : RationalRep R.O V} {σ : RationalRep R.O W}
  {ι : Type} [Fintype ι]

/-- Compatible action commuting with the differential. -/
structure CompatibleAction (R : DilationGroup N) (D : Complex ℂ V) (ρ : RationalRep R.O V) :
    Prop where
  compat : R.Compat D.toGrading ρ
  d : ρ.Intertwines ρ D.d

namespace CompatibleAction

theorem trivial (R : DilationGroup N) (D : Complex ℂ V) :
    R.CompatibleAction D (RationalRep.trivial R.O V) :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩

theorem tensor (h : R.CompatibleAction D ρ) (h' : R.CompatibleAction E σ) :
    R.CompatibleAction (tensorCx D E) (ρ.tensor σ) where
  compat := h.compat.tensor h'.compat
  d := by
    intro g t
    induction t with
    | add => simp only [map_add, *]
    | tmul => simp [tensor_d, h.d g, h'.d g, h.compat.flipSign]

theorem intertwinesAlong {M : Type} [Group M] {S : DilationGroup M} {p : M →* N}
    (h : R.CompatibleAction D ρ) (hp : S.DilationMap R p) :
    S.CompatibleAction D (ρ.along p hp.reg) :=
  ⟨hp.compat h.compat, fun _ => h.d _⟩

end CompatibleAction

/-- A cochain acting on the right (converted to acting on the left via parity). -/
structure TwistingAction (R : DilationGroup N) (D : Complex ℂ V) (ρ : RationalRep R.O V) where
  compatibleAction : R.CompatibleAction D ρ
  t : R.O →ₗ[ℂ] V →ₗ[ℂ] V
  grade : Graded₂ R.shifted D.toGrading D.toGrading t
  one : t 1 = 0
  maps (f : R.O) : ρ.Intertwines ρ (t f)
  d {ι : Type} [Fintype ι] {f : R.O} {c e : ι → R.O} (h : CoproductExpansion f c e) (v : V) :
    D.d (t f v) = -t f (D.d v) - ∑ i, t (e i) (t (c i) v)

namespace TwistingAction
variable (s : R.TwistingAction D ρ)

theorem flip (f : R.O) (v : V) :
    flipSign D.toGrading (s.t f v) = -s.t f (flipSign D.toGrading v) := by
  rw [flipSign, graded₂_iff.mp s.grade, shifted, scale_shiftGrading,
    show scale _ minus f = f from R.flip f, character_minus, sign_step,
    neg_one_smul, map_neg, LinearMap.neg_apply]

def twistedDiff : V →ₗ[ℂ] V :=
  D.d + TensorProduct.lift s.t ∘ₗ ρ.coact

theorem twistedDiff_row {v : V} {c : ι → R.O} {w : ι → V} (h : ρ.OrbitExpansion v c w) :
    s.twistedDiff v = D.d v + ∑ i, s.t (c i) (w i) := by
  simp [twistedDiff, h.coact]

theorem twistedDiff_zero (v : V) : s.twistedDiff (s.twistedDiff v) = 0 := by
  obtain ⟨ι, _, c, w, e, h, hc, hw⟩ := ρ.matrixCoefficients v
  rw [s.twistedDiff_row h, map_add, map_sum, s.twistedDiff_row (h.push s.compatibleAction.d),
      D.d_sq, zero_add]
  have ht (i) := s.twistedDiff_row ((hw i).push (s.maps (c i)))
  simp only [ht, s.d (hc _), Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [Finset.sum_comm (f := fun i j => s.t (e j i) (s.t (c j) (w i)))]
  abel

theorem twistedDiff_shift : Shift D.toGrading D.toGrading step s.twistedDiff := by
  intro k v hv
  obtain ⟨ι, _, c, w, h, hd⟩ := s.compatibleAction.compat.homogeneous_coaction hv
  rw [s.twistedDiff_row h]
  refine Submodule.add_mem _ (D.d_mem hv) (Submodule.sum_mem _ fun i _ => ?_)
  obtain ⟨n, hc, hw, _⟩ := hd i
  rw [show k + step = loopDegree n + step + (k-loopDegree n) by abel]
  exact s.grade (mem_shiftGrading_add.mpr hc) hw

def cx : Complex ℂ V where
  toGrading := D.toGrading
  d := s.twistedDiff
  d_mem := s.twistedDiff_shift
  d_sq := s.twistedDiff_zero

theorem cx_levels : s.cx.toGrading = D.toGrading := rfl

theorem d_row {v : V} {c : ι → R.O} {w : ι → V} (h : ρ.OrbitExpansion v c w) :
    s.cx.d v = D.d v + ∑ i, s.t (c i) (w i) :=
  s.twistedDiff_row h

theorem d_inv {v : V} (hv : v ∈ ρ.invariants) : s.cx.d v = D.d v := by
  have h : ρ.OrbitExpansion v (fun _ : Unit => 1) (fun _ => v) :=
    (Expansion.const R.O v).congr fun g => (hv g).symm
  rw [s.d_row h]; simp [s.one]

variable {M : Type} [Group M] {S : DilationGroup M}

/-- Functoriality, allowing change of group. -/
theorem chainCompatible {σ : RationalRep S.O W} (s' : S.TwistingAction E σ) {l : V →ₗ[ℂ] W}
    (hl : ChainCompatible D E l) {p : M → N} (r : IsRegular S.O R.O p)
    (he : ∀ g v, l (ρ (p g) v) = σ g (l v))
    (ht : ∀ f v, l (s.t f v) = s'.t (r.pull f) (l v)) :
    ChainCompatible s.cx s'.cx l where
  grade := hl.grade
  d v := by
    obtain ⟨ι, _, c, w, h⟩ := ρ.orbitExpansion v
    have h' : σ.OrbitExpansion (l v) (fun i => r.pull (c i)) (fun i => l (w i)) :=
      ((h.comp r).map l).congr (fun g => he g v)
    rw [s.d_row h, s'.d_row h']
    simp [hl.d, ht]

theorem pair (s₀ : R.TwistingAction C α) (s' : R.TwistingAction E σ)
    (hn : R.Normalized True s'.t)
    {b : U →ₗ[ℂ] V →ₗ[ℂ] W} (hb : IsChainPairing C D E b)
    (he : ∀ g u v, b (α g u) (ρ g v) = σ g (b u v))
    (hl : ∀ f u v, b (s₀.t f u) v = s'.t f (b u v))
    (hr : ∀ f u v, b (flipSign C.toGrading u) (s.t f v) = s'.t f (b u v)) :
    IsChainPairing s₀.cx s.cx s'.cx b where
  grade := hb.grade
  d u v := by
    obtain ⟨ι, _, c, x, h⟩ := α.orbitExpansion u
    obtain ⟨κ, _, e, y, h'⟩ := ρ.orbitExpansion v
    have row : σ.OrbitExpansion (b u v) (fun ij : ι × κ => c ij.1 * e ij.2)
        (fun ij => b (x ij.1) (y ij.2)) :=
      (h.bilinear h' b).congr fun g => he g u v
    rw [s₀.d_row h, s.d_row h', s'.d_row row, hb.d, s₀.cx_levels]
    have hle := hn.leibniz trivial h.counit h'.counit b LinearMap.id
    simp only [LinearMap.id_apply] at hle
    simp only [hle, map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply, hl, hr]
    abel

def tensor (s : R.TwistingAction D ρ) (h : R.CompatibleAction E σ) :
    R.TwistingAction (tensorCx D E) (ρ.tensor σ) where
  compatibleAction := s.compatibleAction.tensor h
  t := LinearMap.rTensorHom W ∘ₗ s.t
  grade := by
    intro i j f t hf ht
    refine on_tmul ht ?_ ?_ ?_
    · simp
    · intro _ _ ht ht'
      rw [map_add]; exact Submodule.add_mem _ ht ht'
    · rintro a b rfl x hx y hy
      rw [← add_assoc]
      simpa using! degree_tmul (s.grade hf hx) hy
  one := by simp [s.one]
  maps f g v := by
    induction v with
    | add => simp only [map_add, *]
    | tmul => simp [s.maps f g]
  d hc v := by
    induction v with
    | add =>
      simp only [map_add, *, Finset.sum_add_distrib]
      abel
    | tmul =>
      simp [tensor_d, s.flip, s.d hc, TensorProduct.sub_tmul, TensorProduct.sum_tmul,
        TensorProduct.neg_tmul]
      abel

end TwistingAction

variable {A : Type} [Ring A] [_root_.Algebra ℂ A] {B : DGAlgebra ℂ A}

namespace TwistingCochain

/-- Sign-twisted right multiplication. -/
def right (B : DGAlgebra ℂ A) : A →ₗ[ℂ] A →ₗ[ℂ] A :=
  ((LinearMap.mul ℂ A) ∘ₗ flipSign B.toGrading).flip

variable {l : R.O →ₗ[ℂ] A}

def twistingAction (t : R.TwistingCochain B l) :
    R.TwistingAction B.toComplex (RationalRep.trivial R.O A) where
  compatibleAction := CompatibleAction.trivial ..
  t := right B ∘ₗ l
  grade := by
    intro i j f a hf ha
    rw [add_comm]
    exact (underlyingGrading B).mul (scale_graded _ minus ha) (t.graded hf)
  one := by simp [t.one]
  maps _ _ _ := rfl
  d {ι _ f c e} h a := by
    change B.d (flipSign B.toGrading a * l f) =
      -(flipSign B.toGrading (B.d a) * l f) -
      ∑ i, flipSign B.toGrading (flipSign B.toGrading a * l (c i)) * l (e i)
    have flip (g) :
        flipSign B.toGrading (flipSign B.toGrading a * l g) = -(a * l g) := by
      have h := (underlyingGrading B).scale_mul minus (flipSign B.toGrading a) (l g)
      change flipSign B.toGrading _ =
        flipSign B.toGrading (flipSign B.toGrading a) * flipSign B.toGrading (l g) at h
      rw [h, flipSign_flipSign, t.flip, mul_neg]
    rw [d_mul, t.d h, flipSign_flipSign, flipSign_d]
    simp [flip, Finset.mul_sum, mul_assoc]

/-- `TwistingAction` of the twisted tensor differential. -/
def cup (t : R.TwistingCochain B l) (h : R.CompatibleAction D ρ) :
    R.TwistingAction (tensorCx B.toComplex D) ((RationalRep.trivial R.O A).tensor ρ) :=
  t.twistingAction.tensor h

theorem cup_tmul (t : R.TwistingCochain B l) (h : R.CompatibleAction D ρ) (f : R.O) (a : A)
    (v : V) :
    (t.cup h).t f (a ⊗ₜ[ℂ] v) = (flipSign B.toGrading a * l f) ⊗ₜ[ℂ] v :=
  rfl

/-- Twisted tensor complex with coefficients. -/
def cx (t : R.TwistingCochain B l) (h : R.CompatibleAction D ρ) :
    Complex ℂ (A ⊗[ℂ] V) := (t.cup h).cx

variable (t : R.TwistingCochain B l) (h : R.CompatibleAction D ρ)

theorem levels : (t.cx h).toGrading = tensorL B.toGrading D.toGrading := rfl

theorem d_tmul (a : A) {v : V} {c : ι → R.O} {w : ι → V} (hv : ρ.OrbitExpansion v c w) :
    (t.cx h).d (a ⊗ₜ[ℂ] v) =
      B.d a ⊗ₜ[ℂ] v + flipSign B.toGrading a ⊗ₜ[ℂ] D.d v +
        ∑ i, (flipSign B.toGrading a * l (c i)) ⊗ₜ[ℂ] w i := by
  have maps : ρ.Intertwines ((RationalRep.trivial R.O A).tensor ρ) (TensorProduct.mk ℂ A V a) := by
    intro g x; simp [RationalRep.trivial]
  simpa [tensor_d, cup_tmul, cx] using! (t.cup h).d_row (hv.push maps)

theorem d_tmul_inv (a : A) {v : V} (hv : v ∈ ρ.invariants) :
    (t.cx h).d (a ⊗ₜ[ℂ] v) =
      B.d a ⊗ₜ[ℂ] v + flipSign B.toGrading a ⊗ₜ[ℂ] D.d v := by
  rw [cx, (t.cup h).d_inv, tensor_d]
  intro g; simp [RationalRep.trivial, hv g]

theorem chainCompatible
    {M A' : Type} [Group M] [Ring A'] [_root_.Algebra ℂ A'] {S : DilationGroup M}
    {B' : DGAlgebra ℂ A'} {l' : S.O →ₗ[ℂ] A'} {σ : RationalRep S.O W}
    (t' : S.TwistingCochain B' l') (h' : S.CompatibleAction E σ)
    {f : A →ₐ[ℂ] A'} (hf : IsDGMap B B' f)
    {g : V →ₗ[ℂ] W} (hg : ChainCompatible D E g)
    {p : M → N} (r : IsRegular S.O R.O p)
    (he : ∀ x v, g (ρ (p x) v) = σ x (g v))
    (ht : ∀ c, f (l c) = l' (r.pull c)) :
    ChainCompatible (t.cx h) (t'.cx h') (TensorProduct.map f.toLinearMap g) := by
  refine (t.cup h).chainCompatible (t'.cup h') (hf.chainCompatible.tensor hg) r ?_ ?_
  · intro x a
    induction a with
    | add => simp only [map_add, *]
    | tmul => simp [RationalRep.trivial, he]
  · have flip (a) : f (flipSign B.toGrading a) = flipSign B'.toGrading (f a) :=
      hf.graded.scale _ _
    intro c a
    induction a with
    | add => simp only [map_add, *]
    | tmul => simp [cup_tmul,ht,flip]

theorem chainCompatible_coeff (h' : R.CompatibleAction E σ)
    {g : V →ₗ[ℂ] W} (hg : ChainCompatible D E g) (he : ρ.Intertwines σ g) :
    ChainCompatible (t.cx h) (t.cx h') (TensorProduct.map LinearMap.id g) :=
  t.chainCompatible h t h' (IsDGMap.id B) hg IsRegular.id he (fun _ => rfl)

end TwistingCochain
end DilationGroup

end

end OAI.RepresentationTheory.Graded

/-! Products and algebras on twisted tensors. -/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

namespace DilationGroup
variable {N : Type} [Group N] {R : DilationGroup N}
  {U V W : Type}
  [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {C : Complex ℂ U} {D : Complex ℂ V} {E : Complex ℂ W}
  {α : RationalRep R.O U} {ρ : RationalRep R.O V} {σ : RationalRep R.O W}
  {ι : Type} [Fintype ι]

theorem ν_signElement (R : DilationGroup N) (i : Degree) (x : N) : R.ν (signElement i) x = x := by
  unfold ν
  have : (signElement i).2.val ^ 2 = 1 := by
    simpa [pow_two, -signElement_sq] using congrArg (fun z : GradingTorus => z.2.val)
      (signElement_sq i)
  rw [this, dilate_one]

theorem Compat.signElement_scale {L : Grading ℂ V} (h : R.Compat L ρ)
    (i : Degree) (x : N) (v : V) :
    scale L (signElement i) (ρ x v) = ρ x (scale L (signElement i) v) := by
  simpa [ν_signElement] using h (signElement i) x v

namespace TwistingAction

theorem t_signElement (s : R.TwistingAction D ρ) (i : Degree) (f : R.O) (v : V) :
    scale D.toGrading (signElement i) (s.t f v) =
      sign ℂ i • s.t f (scale D.toGrading (signElement i) v) := by
  have hf : scale R.levels (signElement i) f = f :=
    ev_ext fun x => by rw [ev_scale,ν_signElement]
  rw [graded₂_iff.mp s.grade, shifted, scale_shiftGrading, hf, character_step, signElement_val,
    map_smul, LinearMap.smul_apply]

variable {X Y Z : Type}
  [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z]
  {F : Complex ℂ X} {G : Complex ℂ Y} {H : Complex ℂ Z}
  {η : RationalRep R.O X} {θ : RationalRep R.O Y} {ιZ : RationalRep R.O Z}

@[simp] theorem tensor_tmul (s : R.TwistingAction D ρ) (h : R.CompatibleAction F η)
    (f : R.O) (v : V) (x : X) :
    (s.tensor h).t f (v ⊗ₜ[ℂ] x) = s.t f v ⊗ₜ[ℂ] x := rfl

theorem tensor_normalized (s : R.TwistingAction D ρ) (h : R.CompatibleAction F η)
    {p : Prop} (hn : R.Normalized p s.t) :
    R.Normalized (V := V ⊗[ℂ] X →ₗ[ℂ] V ⊗[ℂ] X) p (s.tensor h).t := by
  have := hn.post (W := V ⊗[ℂ] X →ₗ[ℂ] V ⊗[ℂ] X) (LinearMap.rTensorHom X)
  exact this

theorem tensor_pair
    (s₁ : R.TwistingAction C (RationalRep.trivial R.O U))
    (s₂ : R.TwistingAction D (RationalRep.trivial R.O V))
    (s₃ : R.TwistingAction E (RationalRep.trivial R.O W))
    (h : R.CompatibleAction F η) (h' : R.CompatibleAction G θ) (h'' : R.CompatibleAction H ιZ)
    (hn : R.Normalized True s₃.t)
    {b : U →ₗ[ℂ] V →ₗ[ℂ] W} {c : X →ₗ[ℂ] Y →ₗ[ℂ] Z}
    (hb : IsChainPairing C D E b) (hc : IsChainPairing F G H c)
    (he : ∀ g x y, c (η g x) (θ g y) = ιZ g (c x y))
    (hl : ∀ f u v, b (s₁.t f u) v = s₃.t f (b u v))
    (hr : ∀ f u v, b (flipSign C.toGrading u) (s₂.t f v) = s₃.t f (b u v)) :
    IsChainPairing (s₁.tensor h).cx (s₂.tensor h').cx (s₃.tensor h'').cx
      (tensorPair F.toGrading D.toGrading b c) := by
  refine pair _ _ _ (s₃.tensor_normalized h'' hn) (hb.tensorPair hc) ?_ ?_ ?_
  · intro g x y
    induction y using tensor_ind_left D.toGrading with
    | _zero => simp
    | add => simp only [map_add, *]
    | tmul i v y hv =>
      induction x with
      | add => simp only [map_add, LinearMap.add_apply, *]
      | tmul u x =>
        simp [RationalRep.trivial, tensor_right _ _ hv, h.compat.signElement_scale, he]
  · intro f x y
    induction x using tensor_ind_right F.toGrading with
    | _zero => simp
    | add => simp only [map_add, LinearMap.add_apply, *]
    | tmul i u x hx =>
      induction y with
      | add => simp only [map_add, *]
      | tmul v y =>
        rw [tensor_tmul, tensor_left _ _ hx, tensor_left _ _ hx, tensor_tmul, hl]
  · intro f x y
    induction x using tensor_ind_right F.toGrading with
    | _zero => simp
    | add => simp only [map_add, LinearMap.add_apply, *]
    | tmul i u x hx =>
      induction y with
      | add => simp only [map_add, *]
      | tmul v y =>
        rw [tensorCx_levels, tensor_flip, tensor_tmul,
          tensor_left _ _ (scale_graded _ minus hx),
          tensor_left _ _ hx, tensor_tmul,
          t_signElement, map_smul, hr, flipSign_on hx, map_smul, LinearMap.smul_apply,
          TensorProduct.smul_tmul, smul_smul, sign_sq, one_smul]

end TwistingAction

variable {A B : Type} [Ring A] [_root_.Algebra ℂ A] [Ring B] [_root_.Algebra ℂ B]

/-- Compatible action on a DGA. -/
structure EquivariantAlgebra (R : DilationGroup N) (F : DGAlgebra ℂ A) (η : RationalRep R.O A) :
    Prop where
  compatibleAction : R.CompatibleAction F.toComplex η
  acts : MultiplicativeAction η

/-- Twist compatible with products. -/
structure CentralTwistingCochain (R : DilationGroup N) (F : DGAlgebra ℂ A) (l : R.O →ₗ[ℂ] A) :
    Prop where
  twistingCochain : R.TwistingCochain F l
  normalized : R.Normalized True l
  through (f : R.O) (a : A) : l f * a = flipSign F.toGrading a * l f

theorem centralTwistingCochain_tau (R : DilationGroup N) :
    R.CentralTwistingCochain (R.form True) (R.tau True) :=
  ⟨R.twistingCochain_tau True, R.normalized_tau True, R.tau_signElement True trivial⟩

namespace CentralTwistingCochain
variable {F : DGAlgebra ℂ A} {l : R.O →ₗ[ℂ] A} (s : R.CentralTwistingCochain F l)

theorem pair (s : R.CentralTwistingCochain F l)
    (h : R.CompatibleAction C α) (h' : R.CompatibleAction D ρ) (h'' : R.CompatibleAction E σ)
    {b : U →ₗ[ℂ] V →ₗ[ℂ] W} (hb : IsChainPairing C D E b)
    (he : ∀ g u v, b (α g u) (ρ g v) = σ g (b u v)) :
    IsChainPairing (s.twistingCochain.cx h) (s.twistingCochain.cx h') (s.twistingCochain.cx h'')
      (tensorPair C.toGrading F.toGrading (LinearMap.mul ℂ A) b) := by
  have flip (x y) : flipSign F.toGrading (x*y) =
      flipSign F.toGrading x * flipSign F.toGrading y :=
    (underlyingGrading F).scale_mul minus x y
  refine TwistingAction.tensor_pair s.twistingCochain.twistingAction
    s.twistingCochain.twistingAction s.twistingCochain.twistingAction h h' h'' ?_
    (pair_mul F) hb he ?_ ?_
  · have := s.normalized.post (W := A →ₗ[ℂ] A) (TwistingCochain.right F)
    exact this
  · intro f x y
    change (flipSign F.toGrading x * l f) * y = flipSign F.toGrading (x*y) * l f
    rw [mul_assoc, s.through, flip, mul_assoc]
  · intro f x y
    change flipSign F.toGrading x * (flipSign F.toGrading y * l f) =
      flipSign F.toGrading (x*y) * l f
    rw [flip, mul_assoc]

variable {G : DGAlgebra ℂ B} {η : RationalRep R.O B}

def gradedTensor (s : R.CentralTwistingCochain F l) (g : R.EquivariantAlgebra G η) :
    Complex ℂ (GradedTensor (underlyingGrading F) (underlyingGrading G)) :=
      s.twistingCochain.cx g.compatibleAction

theorem gradedTensor_pair (s : R.CentralTwistingCochain F l) (g : R.EquivariantAlgebra G η) :
    IsChainPairing (s.gradedTensor g) (s.gradedTensor g) (s.gradedTensor g)
      (LinearMap.mul ℂ _) := by
  rw [GradedTensor.mul_eq_tensor]
  have := s.pair g.compatibleAction g.compatibleAction g.compatibleAction (pair_mul G)
    (fun x u v => (g.acts.mul x u v).symm)
  exact this

def dg (s : R.CentralTwistingCochain F l) (g : R.EquivariantAlgebra G η) :
    DGAlgebra ℂ (GradedTensor (underlyingGrading F) (underlyingGrading G)) where
  toComplex := s.gradedTensor g
  one_mem := (GradedTensor.gra (underlyingGrading F) (underlyingGrading G)).unit
  mul_mem := (GradedTensor.gra (underlyingGrading F) (underlyingGrading G)).mul
  leibniz i x hx y := by
    have h := (s.gradedTensor_pair g).d x y
    rw [flipSign_on hx, map_smul (LinearMap.mul ℂ _)] at h
    exact h

theorem underlyingGrading_dg (s : R.CentralTwistingCochain F l) (g : R.EquivariantAlgebra G η) :
    underlyingGrading (s.dg g) = GradedTensor.gra (underlyingGrading F) (underlyingGrading G) := rfl

open GradedTensor

theorem left_dg (s : R.CentralTwistingCochain F l) (g : R.EquivariantAlgebra G η) :
    IsDGMap F (s.dg g) (left _ _) := by
  refine ⟨by rw [CentralTwistingCochain.underlyingGrading_dg]; exact left_grade _ _, fun a => ?_⟩
  have hi : (1 : B) ∈ η.invariants := g.acts.one
  have := s.twistingCochain.d_tmul_inv g.compatibleAction a hi
  simp only [show G.toComplex.d 1 = 0 from (derives_d G).unit,
    TensorProduct.tmul_zero, add_zero] at this
  exact this.symm

theorem d_right (s : R.CentralTwistingCochain F l) (g : R.EquivariantAlgebra G η)
    {v : B} {c : ι → R.O} {w : ι → B} (hv : η.OrbitExpansion v c w) :
    (s.dg g).d (right _ _ v) =
      right (underlyingGrading F) (underlyingGrading G) (G.d v) +
        ∑ i, left (underlyingGrading F) (underlyingGrading G) (l (c i)) *
          right (underlyingGrading F) (underlyingGrading G) (w i) := by
  simp only [left_right]
  have h := s.twistingCochain.d_tmul g.compatibleAction 1 hv
  rw [show F.d 1 = 0 from (derives_d F).unit,
    show flipSign F.toGrading 1 = 1 from (underlyingGrading F).scale_unit minus] at h
  simp only [TensorProduct.zero_tmul, zero_add, one_mul] at h
  exact h

end CentralTwistingCochain

end DilationGroup

variable {A B A' B' : Type} [Ring A] [Ring B] [Ring A'] [Ring B']
  [_root_.Algebra ℂ A] [_root_.Algebra ℂ B] [_root_.Algebra ℂ A'] [_root_.Algebra ℂ B']

theorem GradedTensor.bimap_eq_map
    {R : AlgebraGrading A} {P : AlgebraGrading B} {R' : AlgebraGrading A'} {P' : AlgebraGrading B'}
    (f : A →ₐ[ℂ] A') (g : B →ₐ[ℂ] B')
    (hf : PreservesParity R R' f) (hg : PreservesParity P P' g) :
    (bimap f g hf hg).toLinearMap = TensorProduct.map f.toLinearMap g.toLinearMap := by
  let m : GradedTensor R P →ₗ[ℂ] GradedTensor R' P' := TensorProduct.map f.toLinearMap g.toLinearMap
  apply LinearMap.ext; intro x
  change bimap f g hf hg x = m x
  induction x using GradedTensor.induction with
  | zero => simp
  | add => simp [*]
  | tmul a b => rw [bimap_tmul]; rfl

end

end OAI.RepresentationTheory.Graded

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

/-- Left dg module. -/
structure DgAction {A : Type} [Ring A] [_root_.Algebra ℂ A] (F : DGAlgebra ℂ A)
    {K : Type} [AddCommGroup K] [Module ℂ K] (D : Complex ℂ K) where
  action : A →ₗ[ℂ] K →ₗ[ℂ] K
  chainPairing : IsChainPairing F.toComplex D D action
  one (k : K) : action 1 k = k
  mul (a b : A) (k : K) : action (a*b) k = action a (action b k)

namespace DgAction

variable {A B : Type} [Ring A] [Ring B] [_root_.Algebra ℂ A] [_root_.Algebra ℂ B]
    {F : DGAlgebra ℂ A} {T : DGAlgebra ℂ B}
    {U K : Type} [AddCommGroup U] [AddCommGroup K] [Module ℂ U] [Module ℂ K]
    {C : Complex ℂ U} {D : Complex ℂ K}

def Carries (s : DgAction F C) (t : DgAction T D) (f : A → B) (l : U →ₗ[ℂ] K) : Prop :=
  ∀ (a : A) (u : U), l (s.action a u) = t.action (f a) (l u)

/-- Expand from generators. -/
def extend (s : DgAction F D) (l : U →ₗ[ℂ] K) : A ⊗[ℂ] U →ₗ[ℂ] K :=
  TensorProduct.lift s.action ∘ₗ l.lTensor A

@[simp] theorem extend_tmul (s : DgAction F D) (l : U →ₗ[ℂ] K) (a : A) (u : U) :
    s.extend l (a ⊗ₜ[ℂ] u) = s.action a (l u) := rfl

variable {N : Type} [Group N] {R : DilationGroup N} {ρ : RationalRep R.O U}

/-- Twisting condition. -/
structure TwistingIdentity (s : DgAction (R.form True) D) (_h : R.CompatibleAction C ρ)
    (l : U →ₗ[ℂ] K) :
    Prop where
  grade : Graded.PreservesDegree C.toGrading D.toGrading l
  d {ι : Type} [Fintype ι] {u : U} {c : ι → R.O} {w : ι → U} (row : ρ.OrbitExpansion u c w) :
    D.d (l u) = l (C.d u) + ∑ i, s.action (R.tau True (c i)) (l (w i))

/-- Exhibits U as the transpose T(K). -/
structure CofreeComparison (s : DgAction (R.form True) D) (h : R.CompatibleAction C ρ)
    (l : U →ₗ[ℂ] K)
    : Prop extends TwistingIdentity s h l where
  cofree_bijective : Function.Bijective (l.lTensor _ ∘ₗ ρ.coact)

end DgAction

end

end OAI.RepresentationTheory.Graded

/-! `TwistingIdentity` under pullback. -/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

namespace DgAction

variable {N M : Type} [Group N] [Group M] {R : DilationGroup N} {S : DilationGroup M}
variable
    {U V W : Type}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℂ U] [Module ℂ V] [Module ℂ W]
    {C : Complex ℂ U} {D : Complex ℂ V} {E : Complex ℂ W}

    {ρ : RationalRep R.O U} {h : R.CompatibleAction C ρ}
    {f : U →ₗ[ℂ] V} {g : V →ₗ[ℂ] W}
    {s : DgAction (R.form True) D} {t : DgAction (S.form True) E}

theorem TwistingIdentity.intertwinesAlong (p : s.TwistingIdentity h f)
    (n : DilationHom S R) (hg : ChainCompatible D E g) (carries : s.Carries t (n.forms True) g) :
    t.TwistingIdentity (h.intertwinesAlong n.arrow) (g ∘ₗ f) where
  grade := hg.grade.comp p.grade
  d {ι} _ {u c w} r := by
    obtain ⟨_, _, d, v, r'⟩ := ρ.orbitExpansion u
    have m : (ρ.along _ n.arrow.reg).OrbitExpansion u (fun i => n.pull (d i)) v :=
      fun y => r' (n.groupHom y)
    have e := congrArg
      (t.extend (g ∘ₗ f) ∘ₗ (S.tau True).rTensor U)
      (r.coact.symm.trans m.coact)
    simp at e
    simp only [LinearMap.comp_apply]
    rw [e, ← hg.d, p.d r', map_add, map_sum]
    simp [carries _, n.tau]

theorem TwistingIdentity.carry (p : s.TwistingIdentity h f)
    {t : DgAction (R.form True) E} (hg : ChainCompatible D E g) (carries : s.Carries t id g) :
    t.TwistingIdentity h (g ∘ₗ f) where
  grade := hg.grade.comp p.grade
  d r := by
    simp only [LinearMap.comp_apply]
    rw [← hg.d, p.d r, map_add, map_sum]
    simp [carries _]

theorem CofreeComparison.intertwinesAlong (p : s.CofreeComparison h f)
    (n : DilationHom S R) (hg : ChainCompatible D E g) (carries : s.Carries t (n.forms True) g)
    (bg : Function.Bijective g) (bn : Function.Bijective n.pull) :
    t.CofreeComparison (h.intertwinesAlong n.arrow) (g ∘ₗ f) where
  toTwistingIdentity := p.toTwistingIdentity.intertwinesAlong n hg carries
  cofree_bijective := by
    have e :
        (g ∘ₗ f).lTensor _ ∘ₗ (ρ.along _ n.arrow.reg).coact =
          TensorProduct.map n.pull.toLinearMap g ∘ₗ (f.lTensor _ ∘ₗ ρ.coact) := by
      ext u
      obtain ⟨_, _, d, v, r'⟩ := ρ.orbitExpansion u
      have m : (ρ.along _ n.arrow.reg).OrbitExpansion u (fun i => n.pull (d i)) v :=
        fun y => r' (n.groupHom y)
      simp [m.coact, r'.coact]
    rw [e]
    exact (TensorProduct.map_bijective (f := n.pull.toLinearMap) bn bg).comp p.cofree_bijective

end DgAction

end

end OAI.RepresentationTheory.Graded
