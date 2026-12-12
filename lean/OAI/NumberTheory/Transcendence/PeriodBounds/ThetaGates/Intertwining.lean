module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.LabelChanges
import OAI.NumberTheory.Transcendence.Schanuel.ComplexGL.Basic
import OAI.Analysis.PermutationMatrix
public import OAI.Analysis.MatrixDerivatives
public import OAI.Analysis.MatrixCalculus
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Algebra.Group.Pi.Units

/-!
# Gate intertwining and monodromy

Basis change for two nested blocks, using `ctrl` lemmas. First block
`face_change` works in frequency basis; second yields the cocycle.
Also record unitary, character and differentiability facts used here.

We reuse the Schanuel conventions for unit groups and `Pmat`.
For Fourier see also *Reflection* there for dyadic; here directly
compute the translation and L actions on the explicit Fourier
matrix (in particular no need for separate Kronecker product). For
unitarity we will need a calculation intermediate in
`DigitPhase.Characters`, adapted here.
-/

@[expose] public section
noncomputable section

open Set
open scoped Matrix MatrixGroups UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open scoped Matrix.Norms.Elementwise
open OAI.Analysis

/-! ## Block algebra -/

section
variable {I J : Type} [DecidableEq I] [Fintype I]

open OAI.NumberTheory.Transcendence.Schanuel (ComplexGL)

lemma perm_unitary (e : Equiv.Perm I) : perm e ∈ unitary (Mat I) :=
  OAI.NumberTheory.Transcendence.Schanuel.ComplexGL.Uni.perm e

lemma unit_of_unitary {M : Mat I} (h : M ∈ unitary (Mat I)) : IsUnit M :=
  Unitary.isUnit_coe (U := ⟨M,h⟩)

lemma perm_apply (e : Equiv.Perm I) (i j) : perm e i j = if i = e j then 1 else 0 :=
  Equiv.pmat_apply' e i j

lemma perm_mul (e : Equiv.Perm I) (A : Mat I) (i j) :
    (perm e * A) i j = A (e.symm i) j :=
  congrArg (fun M => M i j) (Equiv.pmat_mul e A)

lemma mul_perm (A : Mat I) (e : Equiv.Perm I) (i j) :
    (A * perm e) i j = A i (e j) :=
  congrArg (fun M => M i j) (Equiv.mul_pmat A e)

variable [Fintype J]

lemma ctrl_diff {f : ℂ → I → Mat J} {z} (h : DifferentiableAt ℂ f z) :
    DifferentiableAt ℂ (fun x => ctrl (f x)) z := by
  refine differentiableAt_matrix_iff.mpr fun i j => ?_
  simp only [ctrl_apply]
  split
  · exact (differentiableAt_pi.mp h _).matrix_apply _ _
  · exact differentiableAt_const _

lemma ctrl_mul (A B : I → Mat J) :
    ctrl A * ctrl B = ctrl (fun i => A i * B i) := by
  simp only [ctrl, Matrix.blockDiagonal_mul, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

lemma ctrl_slide (A : I → Mat J) (e : Equiv.Perm I) [DecidableEq J] :
    ctrl A * perm (Equiv.prodCongr e (Equiv.refl _)) =
      perm (Equiv.prodCongr e (Equiv.refl _)) * ctrl (fun i => A (e i)) := by
  ext : 1
  rw [mul_perm,perm_mul,ctrl_apply,ctrl_apply]
  simp [Equiv.symm_apply_eq]

variable [DecidableEq J]

omit [Fintype I] [Fintype J] in
lemma ctrl_diagonal (A : I × J → ℂ) :
    Matrix.diagonal A = ctrl (fun i => Matrix.diagonal (fun j => A (i,j))) := by
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  simp [ctrl_apply,Matrix.diagonal_apply,ite_and]

lemma ctrl_unit {A : I → Mat J} (h : ∀ i, IsUnit (A i)) : IsUnit (ctrl A) :=
  (OAI.NumberTheory.Transcendence.Schanuel.ComplexGL.block (fun i => (h i).unit)).isUnit

lemma ctrl_unitary {A : I → Mat J} (h : ∀ i, A i ∈ unitary (Mat J)) :
    ctrl A ∈ unitary (Mat (I × J)) := by
  let g : I → ComplexGL J := fun i => (unit_of_unitary (h i)).unit
  exact OAI.NumberTheory.Transcendence.Schanuel.ComplexGL.Uni.block (g := g) h

lemma perm_fiber (e : Equiv.Perm I) (d : I → Equiv.Perm J) (p : Equiv.Perm (I × J))
    (h : ∀ i j, p (i,j) = (e i,d i j)) :
    perm p = perm (Equiv.prodCongr e (Equiv.refl _)) * ctrl (fun i => perm (d i)) := by
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  obtain ⟨i,rfl⟩ := e.surjective i
  rw [perm_apply,h,perm_mul,ctrl_apply]
  simp [ite_and,perm_apply]
  split
  · subst k; rfl
  · rfl

end

/-! ## Frequency characters -/

namespace Level

variable (l : Level)

def pulse (p : l.A) (σ : Bool) (a : l.A) : ℂ :=
  hue σ (digit a) (frac p)

lemma pulse_lift (p σ t) :
    l.pulse p σ (red _ t) = hue σ (inc t) (frac p) := by
  obtain ⟨u,h⟩ := red_eq_digit.mp (rfl : red l.N t = _)
  rw [pulse,h,hue_add_left]
  have scale (v w : Plane ℝ) (x : ℝ) : hue σ (x • v) w = hue σ v (x • w) := by
    simp only [hue,bracket,Pi.smul_apply,smul_eq_mul]
    ring_nf
  rw [scale, frac_scale, ← inc_token p,hue_int,mul_one]

def tone (p : l.A) (σ : Bool) : AddChar l.A ℂ where
  toFun := l.pulse p σ
  map_zero_eq_one' := by rw [← red_zero, pulse_lift]; simp [hue,inc_zero,bracket,e_zero]
  map_add_eq_mul' a b := by
    rw [← red_token a, ← red_token b, ← red_add,pulse_lift,pulse_lift,pulse_lift,
      inc_add,hue_add_left]

lemma tone_red (p σ t) :
    l.tone p σ (red _ t) = hue σ (inc t) (frac p) := l.pulse_lift ..

lemma tone_sep (σ) (p q : l.A) :
    l.tone p σ = l.tone q σ ↔ p = q := by
  refine ⟨fun h => ?_, by rintro rfl; rfl⟩
  funext i
  let s : ℤ := if σ then -1 else 1
  let t : Plane ℤ := fun j => if i = j then 0 else if i then s else -s
  have f (p : l.A) : l.tone p σ (red _ t) = ZMod.stdAddChar (p i) := by
    have h' : sign σ * bracket (inc t) (frac p) = frac p i := by
      cases σ <;> cases i <;> simp [sign,bracket,inc,t,s]
    rw [tone_red,hue,h',frac,Pi.smul_apply,smul_eq_mul,digit,ThetaGates.e]
    have h'' := ZMod.stdAddChar_coe (N := l.N) (p i).val
    push_cast at h'' ⊢
    rw [ZMod.natCast_zmod_val] at h''
    rw [h'']
    ring_nf
  apply ZMod.injective_stdAddChar
  rw [← f,← f,h]

lemma wave_apply (i j) :
    l.wave i j = if i.2 = j.2 then l.tone j.1 j.2 i.1 / l.N else 0 := rfl

lemma card_A : Fintype.card l.A = l.N * l.N := by simp [A,Plane,ZMod.card,pow_two]

-- Calculation from FlagTests.char_conj (here needing explicit matrix)
lemma wave_unitary : l.wave ∈ unitary (Mat l.Wire) := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  ext ⟨p,i⟩ ⟨q,j⟩ : 1
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp [wave_apply, mul_ite]
  by_cases h : j = i
  · subst j
    classical
    simp only [↓reduceIte,map_div₀,map_natCast,mul_comm _ ((l.tone q i) _ / _),
      div_mul_div_comm, ← Finset.sum_div, ← AddChar.map_neg_eq_conj, ← AddChar.sub_apply]
    rw [AddChar.sum_eq_ite]
    simp [sub_eq_zero,tone_sep,Matrix.one_apply,ite_div,pow_two,NeZero.ne,eq_comm]
  · simp [h,Ne.symm h]

lemma wave_translate (t) :
    perm (l.addA t) * l.wave = l.wave * Matrix.diagonal (l.frequency t) := by
  ext ⟨a,i⟩ ⟨p,j⟩ : 1
  rw [perm_mul,Matrix.mul_diagonal,wave_apply,wave_apply]
  rw [show (l.addA t).symm (a,i) = (a + -red l.N t,i) by simp [addA]]
  dsimp only
  split
  · have rn : red l.N (-t) = -red l.N t := by ext; simp [red]
    rw [AddChar.map_add_eq_mul, ← rn,tone_red,
      ← frequency_neg,neg_neg, mul_div_right_comm]
  · simp

lemma signed :
    Function.Bijective (fun i : l.Wire => (if i.2 then -i.1 else i.1, i.2)) :=
  Function.Involutive.bijective (by rintro ⟨a, _ | _⟩ <;> simp)

variable (γ : SL(2,ℤ))

lemma red_move (t : Plane ℤ) : red l.N (LPerm _ γ t) = LPerm _ γ (red l.N t) := by
  rw [← aspect_tilt (R := ZMod l.N), ← IntegralGridChange.red_tilt]
  rfl

lemma tone_move (p σ a) :
    l.tone (LPerm _ γ p) σ (LPerm _ γ a) = l.tone p σ a := by
  obtain ⟨t,ht⟩ := move_frac γ p
  rw [← red_token a, ← red_move,tone_red,tone_red,
    ← hue_move γ σ _ (frac p),move_inc,ht,hue_add_right,hue_int,mul_one]

def layout : Equiv.Perm l.Wire := Equiv.prodCongr (LPerm _ γ) (Equiv.refl _)

lemma wave_move : l.wave * perm (l.layout γ) = perm (l.layout γ) * l.wave := by
  ext i j : 1
  obtain ⟨i,rfl⟩ := (l.layout γ).surjective i
  rw [mul_perm,perm_mul,Equiv.symm_apply_apply,wave_apply,wave_apply]
  simp [layout,tone_move]

/-! ## Intertwining -/

lemma gate_unit (b w τ) : IsUnit (l.gate b w τ) :=
  Pi.isUnit_iff.mpr fun _ =>
    (unit_of_unitary l.wave_unitary).mul (ctrl_unit (l.block_unit _ _ _ _))

lemma total_unit (b w τ) : IsUnit (l.total b w τ) :=
  ctrl_unit (Pi.isUnit_iff.mp (l.gate_unit ..))

lemma gate_diff (b w) (τ : ℍ) :
    DifferentiableAt ℂ (l.gate b w ∘ UpperHalfPlane.ofComplex) τ :=
  differentiableAt_pi.mpr fun f =>
    (differentiableAt_const _).matrix_mul (ctrl_diff (differentiableAt_pi.mpr fun p =>
      differentiableAt_matrix_iff.mpr fun i j => l.block_diff b w f p i j τ))

lemma total_diff (b w) (τ : ℍ) :
    DifferentiableAt ℂ (l.total b w ∘ UpperHalfPlane.ofComplex) τ :=
  ctrl_diff (l.gate_diff b w τ)

def dress (e : Equiv.Perm l.Wire) (B : l.A → Mat Bool) : Mat l.Wire :=
  perm e * ctrl B

lemma dress_unitary {e} {B : l.A → Mat Bool} (hB : ∀ p, B p ∈ turns l.den) :
    l.dress e B ∈ unitary (Mat l.Wire) :=
  mul_mem (perm_unitary _) (ctrl_unitary fun p => (hB p).1)

lemma dress_slide (X Y B : l.A → Mat Bool) (t)
    (h : ∀ p, X (LPerm _ γ p) * B p =
      Matrix.diagonal (fun i => l.frequency t (LPerm _ γ p,i)) * Y p) :
    ctrl X * l.dress (l.layout γ) B =
      Matrix.diagonal (l.frequency t) * perm (l.layout γ) * ctrl Y := by
  rw [dress,layout, ← mul_assoc,ctrl_diagonal]
  simp only [ctrl_slide,mul_assoc,ctrl_mul,h]

variable {b b' : Frame}

lemma face_change (w) (c : l.Carry b b' γ) (τ f) (B : l.A → Mat Bool)
    (h : ∀ p, l.block w (γ • τ) (l.coord b' (c.e f)) (LPerm _ γ p) * B p =
      Matrix.diagonal (fun i => l.frequency (c.t f) (LPerm _ γ p,i)) *
      l.block w τ (l.coord b f) p) :
    l.gate b' w (γ • τ) (c.e f) * l.dress (l.layout γ) B =
      perm (c.d f) * l.gate b w τ f := by
  have d : c.d f = l.addA (c.t f) * l.layout γ :=
    Equiv.ext fun ⟨a,j⟩ => c.wire f a j
  rw [gate,gate,mul_assoc,l.dress_slide γ _ _ B _ h,
    ← mul_assoc, ← mul_assoc, ← l.wave_translate,mul_assoc _ l.wave,l.wave_move,d,map_mul]
  simp only [mul_assoc]

def convoy (e : Equiv.Perm l.F) (U : Mat l.Wire) : Mat l.GridCoordinate :=
  perm (Equiv.prodCongr e (Equiv.refl _)) * ctrl (fun _ => U)

lemma total_change (w) (c : l.Carry b b' γ) (τ U)
    (h : ∀ f, l.gate b' w (γ • τ) (c.e f) * U = perm (c.d f) * l.gate b w τ f) :
    l.total b' w (γ • τ) * l.convoy c.e U =
      perm (l.faceChange b b' γ) * l.total b w τ := by
  rw [total,total,perm_fiber _ _ _ c.pixel,convoy, ← mul_assoc,ctrl_slide]
  simp only [mul_assoc,ctrl_mul,h]

lemma input_eq (w) {A}
    (h : ∀ τ, l.total b' w (γ • τ) * A =
      perm (l.faceChange b b' γ) * l.total b w τ) :
    l.input b b' w γ = A := by
  rw [input,mul_assoc, ← h, ← mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (l.total_unit ..)),
    one_mul]

lemma turn_tune (w) (h : refract γ b = b') :
    ∃ T : l.Turn b b' w γ, ∀ p, FinitePhaseMatrix l.den (T.bit p) := by
  obtain ⟨c⟩ := l.carry b b' γ h
  choose B tune eq using l.slide_block γ w
  have m (p) := l.tune_turn (tune p)
  have eq' (τ f p) := eq p τ _ _ _ (c.eqn f)
  let U := l.dress (l.layout γ) B
  have fs (τ f) := l.face_change γ w c τ f B (eq' τ f)
  have ts (τ) := l.total_change γ w c τ U (fs τ)
  have i := l.input_eq γ w ts
  exact ⟨⟨c,U,l.dress_unitary m,fs,fun τ => i.symm ▸ ts τ,i,
    B,fun p => (m p).1,fun p => (m p).2.1,fun p => (m p).2.2,eq',rfl⟩,tune⟩

lemma turn (w) (h : refract γ b = b') : Nonempty (l.Turn b b' w γ) :=
  (l.turn_tune γ w h).nonempty

lemma input_one (b w) : l.input b b w 1 = 1 := by
  apply l.input_eq
  intro τ
  rw [one_smul, ← outMon_eq,map_one,map_one,mul_one,one_mul]

lemma face_mul (b b' b'' γ δ) :
    l.faceChange b b'' (γ * δ) = l.faceChange b' b'' γ * l.faceChange b b' δ :=
  Equiv.ext fun x => by simp [faceChange]; rfl

lemma input_mul (b b' b'' w γ δ)
    (hγ : refract γ b' = b'') (hδ : refract δ b = b') :
    l.input b b'' w (γ * δ) = l.input b' b'' w γ * l.input b b' w δ := by
  obtain ⟨s⟩ := l.turn γ w hγ
  obtain ⟨t⟩ := l.turn δ w hδ
  apply l.input_eq
  intro τ
  rw [mul_smul, ← mul_assoc,s.total_eq,mul_assoc,t.total_eq,
    face_mul l b b',map_mul,mul_assoc]

lemma finite_input (b b' w) :
    Set.Finite (l.input b b' w '' {γ | refract γ b = b'}) := by
  have f : Set.Finite {B : l.A → Mat Bool | ∀ p, B p ∈ turns l.den} :=
    Set.Finite.pi' fun _ => turns_finite l.den_pos.ne'
  refine (finite_univ.image2 l.convoy (finite_univ.image2 l.dress f)).subset ?_
  rintro _ ⟨γ,h,rfl⟩
  obtain ⟨s⟩ := l.turn γ w h
  exact ⟨s.e,trivial,s.U,
    ⟨l.layout γ,trivial,s.bit,
      fun p => ⟨s.bit_unitary p,s.bit_pauli p,s.bit_det p⟩,s.permute.symm⟩,s.separation.symm⟩

def innerMon (b : Frame) (w : l.Half) : CongruenceSubgroup.Gamma 3 →* Mat l.GridCoordinate where
  toFun γ := l.input b b w γ
  map_one' := l.input_one ..
  map_mul' γ δ := l.input_mul b b b w γ δ (refract_level _ γ.2 b) (refract_level _ δ.2 b)

lemma dark (b w) :
    ∃ S : Subgroup (CongruenceSubgroup.Gamma 3), S.FiniteIndex ∧ S.Normal ∧
      ∀ γ ∈ S, l.TrivialMonodromy b w γ.1 := by
  let f := (l.innerMon b w).toHomUnits
  let g := (l.outMon b).comp (CongruenceSubgroup.Gamma 3).subtype
  have : Finite f.range := by
    refine Set.Finite.to_subtype (Set.Finite.of_finite_image
      ((l.finite_input b b w).subset ?_) Units.val_injective.injOn)
    rintro _ ⟨_,⟨γ,rfl⟩,rfl⟩
    exact ⟨γ,refract_level _ γ.2 b,rfl⟩
  exact ⟨g.ker ⊓ f.ker, by infer_instance, by infer_instance, fun _ h =>
    ⟨h.1, congrArg Units.val (f.mem_ker.mp h.2)⟩⟩

lemma ctrl_inj {I J : Type} [DecidableEq I] :
    Function.Injective (ctrl (J := J) (I := I)) := by
  intro X Y h
  ext i j k
  simpa only [ctrl_apply,ite_true] using congrArg (fun M => M (i,j) (i,k)) h

lemma const_dark (b w) (γ : CongruenceSubgroup.Gamma 3)
    (h : l.TrivialMonodromy b w γ.1) (τ) : l.gate b w (γ.1 • τ) = l.gate b w τ := by
  obtain ⟨s⟩ := l.turn _ w (refract_level _ γ.2 b)
  have e := s.total_eq τ
  rw [← outMon_eq,h.1,h.2,map_one,mul_one,one_mul] at e
  exact ctrl_inj e

/-! ## The column-trimmed gate in cusp coordinates -/

open Metric Function.Periodic

lemma cusp_gate (b w f d) (hd : 0 < d) (hden : l.den ∣ d) :
    ∃ u : ℂ → Mat l.Wire, DifferentiableOn ℂ u (ball 0 1) ∧
      (∀ z ∈ ball (0:ℂ) 1, IsUnit (u z)) ∧
      ∀ τ : ℍ, u (qParam d τ) = l.gate b w τ f *
        Matrix.diagonal (fun i => e (-(τ:ℂ) * l.order b w f i.1 i.2)) := by
  choose v hv m eq using fun p => l.cusp b w f p d hd hden
  refine ⟨fun z => l.wave * ctrl (fun p => v p z), fun z hz =>
    ((differentiableAt_const _).matrix_mul (ctrl_diff (differentiableAt_pi.mpr fun p =>
      (hv p).differentiableAt (isOpen_ball.mem_nhds hz)))).differentiableWithinAt,
    fun z hz => (unit_of_unitary l.wave_unitary).mul (ctrl_unit (fun p => m p z hz)),
    fun τ => ?_⟩
  simp only [eq]
  rw [gate,ctrl_diagonal,mul_assoc,ctrl_mul]

lemma tail (b w) (γ : SL(2,ℤ))
    (d : ℕ) (hd : 0 < d) (hden : l.den ∣ d) (H : ℝ) :
    ∃ (s : l.Rates) (u : ℂ → l.Cloud), s.Charted b w γ ∧
      DifferentiableOn ℂ u (ball 0 1) ∧
      (∀ z ∈ ball (0:ℂ) 1, IsUnit (u z)) ∧
      ∀ τ : ℍ, u (qParam d τ) =
        l.gate b w (γ • τ) * fun f => s.U *
          Matrix.diagonal (fun i => Complex.exp ((-(τ:ℂ) * Complex.I - H) * s.r f i)) := by
  obtain ⟨b',hb⟩ := (refract γ).surjective b
  obtain ⟨t⟩ := l.turn γ w hb
  obtain ⟨s,hu,he,hr⟩ := l.orders b' w t.U t.unitaryU t.e
  have chart : s.Charted b w γ := ⟨_,t,hb,hu,he,he.symm ▸ hr⟩
  choose v hv m eq using fun f => l.cusp_gate b' w f d hd hden
  let A (f) := Matrix.diagonal (fun i => Complex.exp (-(H:ℂ) * s.r f i))
  have u (f) : IsUnit (A f) := (OAI.NumberTheory.Transcendence.Schanuel.ComplexGL.wave (fun i => -(H:ℂ) * s.r f i)).isUnit
  refine ⟨s,fun z f => perm (t.d (t.e.symm f)) * v (t.e.symm f) z * A f,chart,?_,?_,?_⟩
  · intro z hz
    exact (differentiableAt_pi.mpr fun f =>
      ((differentiableAt_const _).matrix_mul
        ((hv _).differentiableAt (isOpen_ball.mem_nhds hz))).matrix_mul
          (differentiableAt_const _)).differentiableWithinAt
  · exact fun _ hz => Pi.isUnit_iff.mpr fun _ =>
      ((unit_of_unitary (perm_unitary _)).mul (m _ _ hz)).mul (u _)
  · intro τ
    funext f
    obtain ⟨f,rfl⟩ := t.e.surjective f
    simp only [Pi.mul_apply]
    rw [Equiv.symm_apply_apply,eq, ← mul_assoc, ← mul_assoc,hu,t.face_eq,
      mul_assoc _ (Matrix.diagonal _)]
    unfold A
    rw [Matrix.diagonal_mul_diagonal]
    congr 2
    funext ⟨p,j⟩
    rw [hr,ThetaGates.e, ← Complex.exp_add]
    push_cast
    ring_nf

end Level

theorem coordinateActionLaws_holds : CoordinateActionLaws where
  finite_group := Level.tune_turn
  turn l _ _ w γ := l.turn_tune γ w
  half l w w' _ hp := by
    simpa only [Level.block, ite_eq_right hp] using
      l.change_tip w hp (l.half_add w' hp)
  inversion τ := by
    refine ⟨coe_S τ, eta_S τ, theta_S τ, fun z j => ?_⟩
    simp only [even_S,Finset.mul_sum,binary,Matrix.of_apply,Modularity.CM.Θ.rt]
    exact Finset.sum_congr rfl fun _ _ => by ring
  multiplier_S τ v :=
    ⟨(move_S v).1,(move_S v).2,Z_S ..,oddNorm_S ..,evenNorm_S τ v⟩
  multiplier_T τ v :=
    ⟨coe_T τ,(move_T v).1,(move_T v).2,Z_T ..,oddNorm_T ..,evenNorm_T τ v⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
