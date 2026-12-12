module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.SystemsCategory
import OAI.NumberTheory.Transcendence.MumfordTate.G.EtStable


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H

open Groups Matrix Function Arith.Local

variable {K : IntermediateField ℚ ℂ} {P : Pred K}
variable {a b : Type} [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
variable {A : Sys K a} {B : Sys K b}

lemma Good.hom (g : Good P) (ha : P A) (hb : P B) {f : Matrix b a ℂ}
    (hr : IsRationalPoint ℚ f)
    (h : ∀ p σ, f * (A.rho p σ).val = (B.rho p σ).val * f) :
    A.IsHom B f :=
  ((g.compare (g.sum ha hb)).isHom_iff_et ⟨2, Nat.prime_two⟩).mpr ⟨hr, h _⟩

lemma Good.as_sub (g : Good P) (hb : P B)
    (M : Nat.Primes → GK K → Matrix a a ℂ) {f : Matrix b a ℂ}
    (hr : IsRationalPoint ℚ f) (hi : Injective f.mulVec)
    (h : ∀ p σ, f * M p σ = (B.rho p σ).val * f) :
    ∃ A : Sys K a, P A ∧ A.IsHom B f ∧ ∀ p σ, (A.rho p σ).val = M p σ := by
  have hs := (g.compare hb).isSub_of_et ⟨2, Nat.prime_two⟩ hr.definedOver_range
    (fun σ => matStable_range (h _ σ))
  obtain ⟨A, hf⟩ := hs.exists_domain hr hi
  exact ⟨A, g.toTensorClosed.mono hb hf hi, hf,
    fun p σ => mat_cancel_left hi ((hf.rho_comm p σ).trans (h p σ).symm)⟩

lemma Good.as_quotient (g : Good P) (ha : P A)
    (M : Nat.Primes → GK K → Matrix b b ℂ) {f : Matrix b a ℂ}
    (hr : IsRationalPoint ℚ f) (hs : Surjective f.mulVec)
    (h : ∀ p σ, f * (A.rho p σ).val = M p σ * f) :
    ∃ B : Sys K b, P B ∧ A.IsHom B f ∧ ∀ p σ, (B.rho p σ).val = M p σ := by
  have hk := (g.compare ha).isSub_of_et ⟨2, Nat.prime_two⟩ hr.definedOver_ker
    (fun σ => matStable_ker (h _ σ))
  obtain ⟨B, hf⟩ := hk.exists_codomain hr hs
  exact ⟨B, g.toTensorClosed.epi ha hf hs, hf,
    fun p σ => mat_cancel_right hs ((hf.rho_comm p σ).symm.trans (h p σ))⟩

/-- Space of (unnormalized) cochains: upper right blocks of the action,
simultaneously at all primes. -/
abbrev Cochains (K : IntermediateField ℚ ℂ) (b a : Type) :=
  Nat.Primes → GK K → Matrix b a ℂ

def Extension.cochain (x : Extension P A B) : Cochains K b a :=
  fun p σ => (x.X.rho p σ).val.toBlocks₁₂

@[simp] lemma Extension.forget_cochain (x : Extension (WithZ P) A B) :
    x.forget.cochain = x.cochain := rfl

lemma Extension.rho (x : Extension P A B) (p σ) :
    (x.X.rho p σ).val =
      fromBlocks (B.rho p σ).val (x.cochain p σ) 0 (A.rho p σ).val := by
  have hl := x.left.rho_comm p σ
  have hr := x.right.rho_comm p σ
  rw [← fromBlocks_toBlocks (x.X.rho p σ).val] at hl hr ⊢
  rw [fromRows_mul, fromBlocks_mul_fromRows] at hl
  rw [fromCols_mul_fromBlocks, mul_fromCols] at hr
  simp at hl hr
  exact fromBlocks_inj.mpr ⟨(fromRows_inj hl).1.symm, rfl, fromCols_inj hr⟩

/-- Cochain boundary. -/
def boundary (A : Sys K a) (B : Sys K b) : Matrix b a ℂ →ₗ[ℂ] Cochains K b a where
  toFun f p σ := (B.rho p σ).val * f - f * (A.rho p σ).val
  map_add' := by intros; funext p σ; simp [Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' := by intros; funext p σ; simp [smul_sub]

lemma boundary_apply (f p σ) :
    boundary A B f p σ = (B.rho p σ).val * f - f * (A.rho p σ).val := rfl

lemma Extension.equiv_iff (g : Good P) (x y : Extension P A B) {f}
    (hf : IsRationalPoint ℚ f) :
    x.X.IsHom y.X (fromBlocks 1 f 0 1) ↔ x.cochain - y.cochain = boundary A B f := by
  have key (p σ) :
      fromBlocks 1 f 0 1 * (x.X.rho p σ).val =
        (y.X.rho p σ).val * fromBlocks 1 f 0 1 ↔
      x.cochain p σ - y.cochain p σ = boundary A B f p σ := by
    rw [x.rho, y.rho, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj]
    simp [boundary_apply, sub_eq_sub_iff_add_eq_add]
  exact ⟨fun h => funext fun p => funext fun σ => (key p σ).mp (h.rho_comm p σ),
    fun h => g.hom x.mem y.mem (isRationalPoint_one.fromBlocks hf isRationalPoint_zero
      isRationalPoint_one) (fun p σ => (key p σ).mpr (congrFun (congrFun h p) σ))⟩

lemma Good.extension (g : Good P) (ha : P A) (hb : P B)
    {X : Sys K (b ⊕ a)} (hx : P X) {c : Cochains K b a}
    (h : ∀ p σ, (X.rho p σ).val =
      fromBlocks (B.rho p σ).val (c p σ) 0 (A.rho p σ).val) :
    ∃ x : Extension P A B, x.X = X ∧ x.cochain = c := by
  refine ⟨⟨X, hx, ?_, ?_⟩, rfl, funext fun p => funext fun σ => ?_⟩
  · refine g.hom hb hx (isRationalPoint_one.fromRows isRationalPoint_zero) fun p σ => ?_
    rw [h, fromBlocks_mul_fromRows, fromRows_mul]
    simp
  · refine g.hom hx ha (isRationalPoint_zero.fromCols isRationalPoint_one) fun p σ => ?_
    rw [h, fromCols_mul_fromBlocks, mul_fromCols]
    simp
  · change (X.rho p σ).val.toBlocks₁₂ = _
    rw [h, toBlocks_fromBlocks₁₂]

lemma Extension.zFrame_iff (x : Extension P A B) (h : x.X.Etale) (ha : A.Etale)
    (hb : B.Etale) (hza : A.ZFrame) (hzb : B.ZFrame) :
    x.X.ZFrame ↔ ∀ p σ, Over (Zp p) (x.cochain p σ) := by
  rw [H.zFrame_iff h]
  refine ⟨fun h p σ => (h p σ).submatrix Sum.inl Sum.inr, fun hc p σ => ?_⟩
  rw [x.rho]
  exact Over.blocks ((H.zFrame_iff hb).mp hzb p σ) (hc p σ) Over.zero
    ((H.zFrame_iff ha).mp hza p σ)

lemma shear_bijective (f : Matrix b a ℂ) :
    Bijective (fromBlocks 1 f 0 1 : Matrix (b ⊕ a) (b ⊕ a) ℂ).mulVec := by
  have e (x : Matrix b a ℂ) :
      (fromBlocks 1 (-x) 0 1 : Matrix (b ⊕ a) (b ⊕ a) ℂ) *
        (fromBlocks 1 x 0 1 : Matrix (b ⊕ a) (b ⊕ a) ℂ) = 1 := by
    simp [fromBlocks_multiply]
  exact ⟨minj_of_leftInverse (e f), msurj_of_rightInverse (by simpa using e (-f))⟩

lemma Good.boundary_extension (g : Good P) (ha : P A) (hb : P B)
    {f : Matrix b a ℂ} (hf : IsRationalPoint ℚ f) :
    ∃ x : Extension P A B, x.cochain = boundary A B f := by
  let M p σ := fromBlocks (B.rho p σ).val (boundary A B f p σ) 0 (A.rho p σ).val
  have hM (p σ) : fromBlocks 1 f 0 1 * M p σ =
      ((B.sum A).rho p σ).val * fromBlocks 1 f 0 1 := by
    simp [M, boundary_apply, fromBlocks_multiply]
  obtain ⟨X, hx, -, hX⟩ := g.as_sub (g.sum hb ha) M
    (isRationalPoint_one.fromBlocks hf isRationalPoint_zero isRationalPoint_one)
    (shear_bijective f).1 hM
  obtain ⟨x, -, he⟩ := g.extension ha hb hx hX
  exact ⟨x, he⟩

lemma Good.integral_boundary_extension (g : Good P) (ha : WithZ P A) (hb : WithZ P B)
    {f : Matrix b a ℂ} (hf : Over ⊥ f) :
    ∃ x : Extension (WithZ P) A B, x.cochain = boundary A B f := by
  obtain ⟨x, hx⟩ := g.boundary_extension ha.1 hb.1 hf.rational
  refine ⟨⟨x.X, ⟨x.mem, ?_⟩, x.left, x.right⟩, hx⟩
  rw [x.zFrame_iff (g.etale x.mem) (g.etale ha.1) (g.etale hb.1) ha.2 hb.2, hx]
  exact fun p σ =>
    (((zFrame_iff (g.etale hb.1)).mp hb.2 p σ).mul (hf.mono bot_le)).sub
      ((hf.mono bot_le).mul ((zFrame_iff (g.etale ha.1)).mp ha.2 p σ))

namespace Baer

def proj (a : Type) [DecidableEq a] (f : Matrix b (b ⊕ b) ℂ) :
    Matrix (b ⊕ a) ((b ⊕ b) ⊕ a) ℂ :=
  fromBlocks f 0 0 1

variable (a b) in
def embed : Matrix ((b ⊕ a) ⊕ (b ⊕ a)) ((b ⊕ b) ⊕ a) ℂ :=
  fromRows (proj a (fromCols 1 0)) (proj a (fromCols 0 1))

omit [DecidableEq b] [Fintype b] in
lemma proj_rat {f : Matrix b (b ⊕ b) ℂ} (hf : IsRationalPoint ℚ f) :
    IsRationalPoint ℚ (proj a f) :=
  hf.fromBlocks isRationalPoint_zero isRationalPoint_zero isRationalPoint_one

lemma embed_rat : IsRationalPoint ℚ (embed a b) :=
  (proj_rat (isRationalPoint_one.fromCols isRationalPoint_zero)).fromRows
    (proj_rat (isRationalPoint_zero.fromCols isRationalPoint_one))

lemma embed_inj : Injective (embed a b).mulVec := by
  intro x y e
  simp only [embed, proj, fromRows_mulVec, fromBlocks_mulVec, fromCols_mulVec,
    one_mulVec, zero_mulVec, add_zero, zero_add] at e
  apply funext
  rintro ((i|i)|i)
  · exact congrFun e (.inl (.inl i))
  · exact congrFun e (.inr (.inl i))
  · exact congrFun e (.inl (.inr i))

lemma proj_surj (f : Matrix b b ℂ) : Surjective (proj a (fromCols 1 f)).mulVec := by
  apply msurj_of_rightInverse (C := fromBlocks (fromRows 1 0) 0 0 1)
  simp [proj, fromBlocks_multiply, fromCols_mul_fromRows]

variable (x y : Extension P A B)

/-- Expected action on pullback. -/
def both (p : Nat.Primes) (σ : GK K) : Matrix ((b ⊕ b) ⊕ a) ((b ⊕ b) ⊕ a) ℂ :=
  fromBlocks (fromBlocks (B.rho p σ).val 0 0 (B.rho p σ).val)
    (fromRows (x.cochain p σ) (y.cochain p σ)) 0 (A.rho p σ).val

lemma embed_comm (p σ) :
    embed a b * both x y p σ =
    ((x.X.sum y.X).rho p σ).val * embed a b := by
  rw [RSys.sum_rho, glSum_val, x.rho, y.rho]
  simp [embed, both, proj, fromRows_mul, fromBlocks_mul_fromRows, fromBlocks_multiply,
    fromCols_mul_fromBlocks, mul_fromCols, fromCols_mul_fromRows]

lemma push_comm (r : ℂ) (p σ) :
    proj a (fromCols 1 (r • (1 : Matrix b b ℂ))) * both x y p σ =
      fromBlocks (B.rho p σ).val ((x.cochain + r • y.cochain) p σ) 0 (A.rho p σ).val *
        proj a (fromCols 1 (r • 1)) := by
  simp [both, proj, fromBlocks_multiply, fromCols_mul_fromBlocks, mul_fromCols,
    fromCols_mul_fromRows]

lemma fiber_rho {F : Sys K ((b ⊕ b) ⊕ a)}
    (hx : F.IsHom x.X (proj a (fromCols 1 0)))
    (hy : F.IsHom y.X (proj a (fromCols 0 1))) (p σ) :
    (F.rho p σ).val = both x y p σ :=
  mat_cancel_left embed_inj (((hx.fromRows hy).rho_comm p σ).trans (embed_comm x y p σ).symm)

end Baer

open Baer

lemma IsBaer.cochain {x y z : Extension P A B} {r} (h : IsBaer x y z r) :
    z.cochain = x.cochain + r • y.cochain := by
  obtain ⟨F, -, hx, hy, hz⟩ := h
  funext p σ
  have e : (z.X.rho p σ).val =
      fromBlocks (B.rho p σ).val ((x.cochain + r • y.cochain) p σ) 0 (A.rho p σ).val := by
    have k := hz.rho_comm p σ
    rw [fiber_rho x y hx hy] at k
    exact mat_cancel_right (proj_surj _) (k.symm.trans (push_comm x y r p σ))
  exact congrArg toBlocks₁₂ e

lemma Good.baer (g : Good P) (ha : P A) (hb : P B) (x y : Extension P A B)
    {r : ℂ} (hr : IsRationalPoint ℚ r) : ∃ z, IsBaer x y z r := by
  obtain ⟨F, hF, hf, he⟩ := g.as_sub (g.sum x.mem y.mem) (both x y)
    embed_rat embed_inj (embed_comm x y)
  obtain ⟨hx, hy⟩ := RSys.isHom_fromRows_iff.mp hf
  let M p σ :=
    fromBlocks (B.rho p σ).val ((x.cochain + r • y.cochain) p σ) 0 (A.rho p σ).val
  obtain ⟨Z, hZ, hz, heZ⟩ := g.as_quotient hF M
    (proj_rat (isRationalPoint_one.fromCols (hr.csmul isRationalPoint_one)))
    (proj_surj _) (fun p σ => by rw [he]; exact push_comm ..)
  obtain ⟨z, rfl, -⟩ := g.extension ha hb hZ heZ
  exact ⟨z, F, hF, hx, hy, hz⟩

lemma Extension.over (x : Extension (WithZ P) A B) (h : x.X.Etale) (p σ) :
    Over (Zp p) (x.cochain p σ) :=
  ((H.zFrame_iff h).mp x.mem.2 p σ).submatrix Sum.inl Sum.inr

lemma Good.integral_baer (g : Good P) (ha : WithZ P A) (hb : WithZ P B)
    (x y : Extension (WithZ P) A B) (r : ℤ) :
    ∃ z, IsBaer x y z r := by
  have hr : IsRationalPoint ℚ (r : ℂ) := isRationalPoint_iff.mpr ⟨r, by simp⟩
  obtain ⟨z, h⟩ := g.baer ha.1 hb.1 x.forget y.forget hr
  have he := h.cochain
  have ox := x.over (g.etale x.mem.1)
  have oy := y.over (g.etale y.mem.1)
  have oz : z.X.ZFrame := by
    rw [z.zFrame_iff (g.etale z.mem) (g.etale ha.1) (g.etale hb.1) ha.2 hb.2, he]
    exact fun p σ => (ox p σ).add (Over.csmul (intCast_mem _ _) (oy p σ))
  obtain ⟨F, hF, hx, hy, hz⟩ := h
  refine ⟨⟨z.X, ⟨z.mem, oz⟩, z.left, z.right⟩, F, ⟨hF, ?_⟩, hx, hy, hz⟩
  refine (zFrame_iff (g.etale hF)).mpr fun p σ => ?_
  rw [fiber_rho x.forget y.forget hx hy]
  have oa := (zFrame_iff (g.etale ha.1)).mp ha.2 p σ
  have ob := (zFrame_iff (g.etale hb.1)).mp hb.2 p σ
  refine Over.blocks (ob.blocks Over.zero Over.zero ob) ?_ Over.zero oa
  rintro (i|i) j
  · exact ox p σ i j
  · exact oy p σ i j

/-! ## Zero class and splittings -/

def Extension.split (hab : P (B.sum A)) : Extension P A B :=
  ⟨_, hab, B.isHom_matInl A, B.isHom_matSnd A⟩

namespace IsExt

variable {R : Type} [CommRing R] [Algebra R ℂ]
  {M : Type} [AddCommGroup M] [Module R M] {cls : Extension P A B → M}

lemma split (h : IsExt R cls) (hab : P (B.sum A)) (habb : P ((B.sum B).sum A)) :
    cls (.split hab) = 0 := by
  let x : Extension P A B := .split hab
  have he : IsBaer x x x (algebraMap R ℂ 1) := by
    rw [map_one]
    refine ⟨_, habb, ?_, ?_, ?_⟩ <;>
      simp [x, Extension.split, RSys.isHom_fromBlocks_iff, RSys.isHom_fromCols_iff,
        RSys.isHom_id, RSys.isHom_zero]
  simpa using (h.baer x x x 1 he).symm

lemma zero_iff (h : IsExt R cls) (hab : P (B.sum A)) (habb : P ((B.sum B).sum A))
    (x : Extension P A B) :
    cls x = 0 ↔ ∃ f : Matrix b a R, A.IsHom x.X (fromRows (f.map (algebraMap R ℂ)) 1) := by
  rw [← h.split hab habb, eq_comm, h.eq_iff]
  refine exists_congr fun f => ?_
  change (B.sum A).IsHom _ _ ↔ _
  rw [← fromCols_fromRows_eq_fromBlocks, RSys.isHom_fromCols_iff, and_iff_right x.left]

end IsExt

lemma WithZ.sum (ha : WithZ P A) (hb : WithZ P B) (ha' : A.Etale) (hb' : B.Etale)
    (h : RSys.Pred.TensorClosed P) :
    WithZ P (A.sum B) := by
  refine ⟨h.sum ha.1 hb.1, (zFrame_iff (ha'.sum hb')).mpr fun p σ => ?_⟩
  exact (((zFrame_iff ha').mp ha.2 p σ)).blocks Over.zero Over.zero
    ((zFrame_iff hb').mp hb.2 p σ)

lemma IntegralData.zero_iff {ℓ : Nat.Primes} {S : Ramification K}
    (d : IntegralData P ℓ S A B) (hp : RSys.Pred.TensorClosed P)
    (ha : TI P ℓ S A) (hb : TI P ℓ S B) (ha' : A.Etale) (hb' : B.Etale)
    (x : Extension (TI P ℓ S) A B) :
    d.cls x = 0 ↔ ∃ f : Matrix b a ℤ, A.IsHom x.X (fromRows (f.map (algebraMap ℤ ℂ)) 1) :=
  let h := tensorClosed_T hp ℓ S
  d.isExt.zero_iff (WithZ.sum hb ha hb' ha' h)
    (WithZ.sum (WithZ.sum hb hb hb' hb' h) ha (hb'.sum hb') ha' h) x

/-! ## Adic realization -/

def embM (p : Nat.Primes) {m n : Type} :
    Matrix m n ℚ_[p] →ₛₗ[stdEmb p.val] Matrix m n ℂ where
  toFun x := x.map (stdEmb p.val)
  map_add' := Matrix.map_add _ (map_add _)
  map_smul' := by intro r x; ext; simp

section

omit [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]

lemma embM_inj (p : Nat.Primes) : Injective (embM p (m := b) (n := a)) :=
  Matrix.map_injective (stdEmb p.val).injective

lemma embM_over (p : Nat.Primes) (x : Matrix b a ℚ_[p]) :
    Over (Zp p) (embM p x) ↔ ∀ i j, ‖x i j‖ ≤ 1 :=
  forall_congr' fun _ => forall_congr' fun _ => mem_Zp _ _

lemma over_Zp {p : Nat.Primes} {x : Matrix b a ℂ} (h : Over (Zp p) x) :
    ∃ y : Matrix b a ℤ_[p], y.map (stdEmbInt p.val) = x := by
  choose y hy using show ∀ i j, ∃ z, stdEmbInt p.val z = x i j from h
  exact ⟨of y, Matrix.ext hy⟩

lemma embM_mul {p : Nat.Primes} {n : Type} [Fintype n]
    (x : Matrix b n ℚ_[p]) (y : Matrix n a ℚ_[p]) :
    embM p (x * y) = embM p x * embM p y := Matrix.map_mul

end

lemma embM_rho (h : A.Etale) (p σ) :
    embM p (A.rhoAdic p σ).val = (A.rho p σ).val := h.map_val_rhoAdic _ _

lemma embM_rho_inv (h : A.Etale) (p σ) :
    embM p ((A.rhoAdic p σ)⁻¹).val = ((A.rho p σ)⁻¹).val := by
  rw [← h.map_rhoAdic, ← map_inv]
  rfl

lemma embM_etAct (ha : A.Etale) (hb : B.Etale) (p σ f) :
    embM p (etAct A B p σ f) = (B.rho p σ).val * embM p f * ((A.rho p σ)⁻¹).val := by
  rw [etAct, embM_mul, embM_mul, embM_rho hb, embM_rho_inv ha]

namespace Extension

variable (x : Extension P A B)

lemma embM_cocycle (ha : A.Etale) (hx : x.X.Etale) (p σ) :
    embM p (x.cocycle p σ) = x.cochain p σ * ((A.rho p σ)⁻¹).val := by
  rw [cocycle, embM_mul, embM_rho_inv ha, cochain, ← embM_rho hx]
  rfl

lemma crossed_cochain (hx : x.X.Etale) (p σ τ) :
    x.cochain p (σ * τ) =
      (B.rho p σ).val * x.cochain p τ + x.cochain p σ * (A.rho p τ).val := by
  rw [cochain, hx.map_mul, Units.val_mul, x.rho, x.rho, fromBlocks_multiply]
  rfl

lemma crossed (ha : A.Etale) (hb : B.Etale) (hx : x.X.Etale) (p σ τ) :
    x.cocycle p (σ * τ) = x.cocycle p σ + etAct A B p σ (x.cocycle p τ) := by
  apply embM_inj
  rw [map_add, embM_etAct ha hb]
  simp only [x.embM_cocycle ha hx, x.crossed_cochain hx, ha.map_mul, _root_.mul_inv_rev,
    Units.val_mul, Matrix.add_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (A.rho p τ).val, Units.mul_inv, Matrix.one_mul, add_comm]

lemma continuous_cocycle (ha : A.Etale) (hx : x.X.Etale) (p) : Continuous (x.cocycle p) :=
  .matrix_mul
    (continuous_matrix fun i j => (Units.continuous_val.comp
      (hx.continuous_rhoAdic p)).matrix_elem (.inl i) (.inr j))
    (Units.continuous_val.comp (ha.continuous_rhoAdic p).inv)

lemma integral_cocycle (x : Extension (WithZ P) A B)
    (hz : A.ZFrame) (ha : A.Etale) (hx : x.X.Etale) (p σ) :
    ∀ i j, ‖x.cocycle p σ i j‖ ≤ 1 := by
  rw [← embM_over, x.embM_cocycle ha hx, ← rho_inv ha]
  exact (x.over hx p σ).mul ((H.zFrame_iff ha).mp hz p _)

lemma inertia_cocycle {ℓ : Nat.Primes} {S : Ramification K}
    (x : Extension (TI P ℓ S) A B) (σ) (hσ : σ ∈ S.inertia) :
    x.cocycle ℓ σ = 0 := by
  have : x.X.rhoAdic ℓ σ = 1 := x.X.rhoAdic_eq_of_map (by rw [map_one, x.mem.1.2 σ hσ])
  have mz : (1 : Matrix (b ⊕ a) (b ⊕ a) ℚ_[ℓ]).toBlocks₁₂ = 0 := by
    ext; simp [toBlocks₁₂]
  rw [cocycle, this, Units.val_one, mz, Matrix.zero_mul]

end Extension

/-- The coboundary criterion, expressed in cochains. -/
lemma coboundary_iff (ha : A.Etale) (hb : B.Etale) (p : Nat.Primes)
    {ι : Type} [Fintype ι] (x : ι → Extension P A B) (hx : ∀ i, (x i).X.Etale)
    (c : ι → ℤ_[p]) :
    (∃ f : Matrix b a ℚ_[p], (∀ k j, ‖f k j‖ ≤ 1) ∧
      ∀ σ, (∑ i, (c i : ℚ_[p]) • (x i).cocycle p σ) = etAct A B p σ f - f) ↔
    ∃ f : Matrix b a ℤ_[p], ∀ σ,
      (∑ i, stdEmbInt p.val (c i) • (x i).cochain p σ)
        = boundary A B (f.map (stdEmbInt p.val)) p σ := by
  have key (f : Matrix b a ℚ_[p]) (σ) :
      (∑ i, (c i : ℚ_[p]) • (x i).cocycle p σ) = etAct A B p σ f - f ↔
      (∑ i, stdEmbInt p.val (c i) • (x i).cochain p σ)
        = boundary A B (embM p f) p σ := by
    have inj : Injective (fun g : Matrix b a ℂ => g * (A.rho p σ).val) :=
      fun _ _ => mat_cancel_right (msurj_gl _)
    rw [← (embM_inj p).eq_iff, ← inj.eq_iff]
    simp only [map_sub, map_sum, map_smulₛₗ, embM_etAct ha hb, Matrix.sum_mul, Matrix.sub_mul,
      Extension.embM_cocycle _ ha (hx _), Matrix.smul_mul, Matrix.mul_assoc,
      Units.inv_mul, Matrix.mul_one]
    rfl
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨of (fun i j => ⟨_, hf i j⟩), fun σ => (key f σ).mp (h σ)⟩
  · rintro ⟨f, h⟩
    exact ⟨of (fun i j => (f i j : ℚ_[p])), fun i j => (f i j).property,
      fun σ => (key _ σ).mpr (h σ)⟩

end OAI.NumberTheory.Transcendence.MumfordTate.H
