module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheory
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Mixed
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Tens
import OAI.NumberTheory.Transcendence.Geo.Deligne.WeightCross
import OAI.NumberTheory.Transcendence.Groups.RationalPoint

/-! # Matrix formulas and Hodge compatibility -/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory Matrix

namespace OAI.NumberTheory.Transcendence
open Groups Cell MumfordTate

variable {k l : Type} [Field k] [Field l] {u : k →+* l} {s : k →+* ℂ} {t : l →+* ℂ}
  {X Y : Cell (SchFT k)} {Z : Cell (SchFT l)} {i j d : ℤ}
  {m n r : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n] [Fintype r]

namespace Cell.Frames

lemma B_along (f : Along Z X (Sp.map u)) (h : t.comp u = s)
    (a : X.Frames s i m) (b : Z.Frames t i r) (v) :
    b.B (f.pullMat h a.b b.b *ᵥ v) = f.pullB ℂ i (Geo.hol_pt_comp h) (a.B v) := by
  rw [B_apply, ← (expresses_along ..).mulVec, B_apply, map_sum]
  simp only [map_smul]

lemma B_shift (h : d + j = i)
    (a : (X.shift d).Frames s i m) (b : X.Frames s j r) (v) :
    b.B (shiftMat s h a.b b.b *ᵥ v) = X.shiftB _ ℂ h (a.B v) := by
  rw [B_apply, ← (expresses_shift ..).mulVec, B_apply, map_sum]
  simp only [map_smul]

lemma B_cross (h : i+j=d)
    (a : X.Frames s i m) (b : Y.Frames s j n) (c : (X ⊗ Y).Frames s d r) (v w) :
    c.B (crossMat s h a.b b.b c.b *ᵥ vecTensor v w) =
      crossB _ ℂ h (a.B v) (b.B w) := by
  rw [B_apply, ← (expresses_cross ..).mulVec, Fintype.sum_prod_type, B_apply, B_apply]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [mul_comm]; rfl

private lemma map_convSub_le_of_mem {U V P Q : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q]
    (f : U →ₗ[ℂ] V →ₗ[ℂ] P) (g : P →ₗ[ℂ] Q)
    (A : ℤ → Submodule ℂ U) (B : ℤ → Submodule ℂ V) (C : ℤ → Submodule ℂ Q)
    (h : ∀ p q x y, x ∈ A p → y ∈ B q → g (f x y) ∈ C (p+q))
    (w : ℤ) : (convSub f A B w).map g ≤ C w :=
  Submodule.map_le_iff_le_comap.mpr <| convSub_le fun p q hpq =>
    Submodule.map₂_le.mpr fun x hx y hy => Submodule.mem_comap.mpr (hpq ▸ h p q x y hx hy)

variable [FrameMixed] [DecidableEq r]

lemma mhs_isHom (a : X.Frames s i m) (b : Z.Frames t j n)
    {f : X.HB (Sp.pt s) ℂ i →ₗ[ℂ] Z.HB (Sp.pt t) ℂ j} (hf : MapsHodge s t f)
    {A : Matrix n m ℂ} (hA : IsRationalPoint ℚ A)
    (h : ∀ v, b.B (A *ᵥ v) = f (a.B v)) :
    a.mhs.IsHom b.mhs A where
  rat := hA
  map_W w := by
    rintro _ ⟨v,hv,rfl⟩
    rw [mulVecLin_apply, mhs_W, mem_W, h]
    exact hf.mapW w ⟨_,hv,rfl⟩
  map_F p := by
    rintro _ ⟨v,hv,rfl⟩
    rw [mulVecLin_apply, mhs_F, mem_F, h]
    exact hf.mapF p ⟨_,hv,rfl⟩

lemma mhs_along (f : Along Z X (Sp.map u)) (h : t.comp u = s)
    (a : X.Frames s i m) (b : Z.Frames t i n) :
    a.mhs.IsHom b.mhs (f.pullMat h a.b b.b) :=
  mhs_isHom a b (f.mapsHodge_pullB i h)
    (isRationalPoint_matrix_iff_range.mpr ⟨_,rfl⟩) (B_along f h a b)

lemma mhs_shift (h : d + j = i)
    (a : (X.shift d).Frames s i m) (b : X.Frames s j n) :
    a.mhs.IsHom b.mhs (shiftMat s h a.b b.b) :=
  mhs_isHom a b (X.mapsHodge_shiftB s h)
    (isRationalPoint_matrix_iff_range.mpr ⟨_,rfl⟩) (B_shift h a b)

lemma mhs_cross (h : i+j=d)
    (hF : ∀ {p q x y}, x ∈ X.F s i p → y ∈ Y.F s j q →
      crossB _ ℂ h x y ∈ (X ⊗ Y).F s d (p+q))
    (a : X.Frames s i m) (b : Y.Frames s j n) (c : (X ⊗ Y).Frames s d r) :
    (a.mhs.tens b.mhs).IsHom c.mhs (crossMat s h a.b b.b c.b) := by
  let f := crossMat s h a.b b.b c.b
  have compare (x : m → ℂ) (y : n → ℂ) :
      c.B (f.mulVecLin (vecTensor x y)) = crossB _ ℂ h (a.B x) (b.B y) :=
    (congrArg (fun z => c.B z) (mulVecLin_apply f (vecTensor x y))).trans (B_cross h a b c x y)
  refine ⟨isRationalPoint_matrix_iff_range.mpr ⟨_, rfl⟩, ?_, ?_⟩
  · intro w
    refine map_convSub_le_of_mem vecTensor f.mulVecLin a.mhs.W b.mhs.W c.mhs.W ?_ w
    intro p q x y hx hy
    have hx' := (a.mem_W x p).mp ((congrArg (fun A => x ∈ A p) a.mhs_W).mp hx)
    have hy' := (b.mem_W y q).mp ((congrArg (fun B => y ∈ B q) b.mhs_W).mp hy)
    have hcross := (congrArg (fun z => z ∈ (X ⊗ Y).W s ℂ d (p+q)) (compare x y)).mpr
      (crossB_mem_W h hx' hy')
    exact (congrArg (fun C => f.mulVecLin (vecTensor x y) ∈ C (p+q)) c.mhs_W).mpr
      ((c.mem_W _ _).mpr hcross)
  · intro w
    refine map_convSub_le_of_mem vecTensor f.mulVecLin a.mhs.F b.mhs.F c.mhs.F ?_ w
    intro p q x y hx hy
    have hx' := (a.mem_F x p).mp ((congrArg (fun A => x ∈ A p) a.mhs_F).mp hx)
    have hy' := (b.mem_F y q).mp ((congrArg (fun B => y ∈ B q) b.mhs_F).mp hy)
    have hcross := (congrArg (fun z => z ∈ (X ⊗ Y).F s d (p+q)) (compare x y)).mpr
      (hF hx' hy')
    exact (congrArg (fun C => f.mulVecLin (vecTensor x y) ∈ C (p+q)) c.mhs_F).mpr
      ((c.mem_F _ _).mpr hcross)

end Cell.Frames
end OAI.NumberTheory.Transcendence
