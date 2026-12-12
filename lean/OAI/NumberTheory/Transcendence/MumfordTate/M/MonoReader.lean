module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.Flag
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Reader linear algebra

Our input pair of spaces C, E are over a field; R is a pairing on
C × E. We have a writer W : C → E and a quotient map q : E → D
(D containing our quotient).

Under linear conditions here we obtain a splitting. A flag-adapted
basis of C, with indices U, F, T, gives coordinates on E indexed
by F, T. W is given by an invertible F × F matrix. The q-map factors
through an injection on T-coordinates. All these descriptions also
extend to larger coefficient fields.

Used for paper 1, premeasurement (§M).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open Matrix Module Function

/-- Reader-writer diagram. -/
structure Reader (K C E D : Type) [Field K]
    [AddCommGroup C] [Module K C]
    [AddCommGroup E] [Module K E]
    [AddCommGroup D] [Module K D] where
  R : C →ₗ[K] E →ₗ[K] K
  W : C →ₗ[K] E
  q : E →ₗ[K] D

namespace Reader

variable {K C E D U F T : Type} [Field K]
    [AddCommGroup C] [Module K C]
    [AddCommGroup E] [Module K E]
    [AddCommGroup D] [Module K D]
    (P : Reader K C E D)

/-- Geometric constraints: W lands in ker q, and the left kernel of
the pairing against ker q agrees with ker W. -/
structure Exact : Prop where
  q_W (c : C) : P.q (P.W c) = 0
  ker_W (c : C) : P.W c = 0 ↔ ∀ e : E, P.q e = 0 → P.R c e = 0

lemma Exact.le {P : Reader K C E D} (h : P.Exact) :
    LinearMap.ker P.R ≤ LinearMap.ker P.W := by
  intro c (hc : P.R c = 0)
  exact (h.ker_W c).mpr fun e _ => by rw [hc]; rfl

/-- Right kernel vanishes. This will be proved using monodromy. -/
def Separated : Prop :=
  ∀ e : E, (∀ c, P.R c e = 0) → e = 0

variable (b : Basis (U ⊕ F ⊕ T) K C)

/-- Coordinates on E (dual to reader vector). -/
def coord : E →ₗ[K] (F ⊕ T → K) :=
  LinearMap.pi fun i => P.R (b (.inr i))

lemma coord_apply (e) (i) : P.coord b e i = P.R (b (.inr i)) e := rfl

def tcoord : E →ₗ[K] (T → K) :=
  LinearMap.pi fun i => P.R (b (.inr (.inr i)))

lemma tcoord_apply (e) (i) : P.tcoord b e i = P.R (b (.inr (.inr i))) e := rfl

structure Adapted : Prop where
  spanR : Submodule.span K (Set.range (b ∘ Sum.inl)) = LinearMap.ker P.R
  spanW : LinearMap.ker P.R ⊔ Submodule.span K (Set.range (b ∘ Sum.inr ∘ Sum.inr))
    = LinearMap.ker P.W

variable [Fintype U] [Fintype F] [Fintype T]

def read : C →ₗ[K] (F ⊕ T → K) :=
  LinearMap.pi fun i => b.coord (.inr i)

def letter : C →ₗ[K] (F → K) :=
  LinearMap.pi fun i => b.coord (.inr (.inl i))

lemma read_def (c) : read b c = readVec (b.equivFun c) := rfl
lemma letter_def (c) : letter b c = fpart (b.equivFun c) := rfl

lemma read_surjective : Surjective (read b) := by
  intro x
  refine ⟨b.equivFun.symm (Sum.elim 0 x), ?_⟩
  rw [read_def, LinearEquiv.apply_symm_apply]; rfl

lemma letter_surjective : Surjective (letter b) := by
  intro x
  refine ⟨b.equivFun.symm (Sum.elim 0 (Sum.elim x 0)), ?_⟩
  rw [letter_def, LinearEquiv.apply_symm_apply]; rfl

lemma top_of_sep {ι : Type*} [Fintype ι] (M : Submodule K (ι → K))
    (h : ∀ x : ι → K, (∀ y ∈ M, x ⬝ᵥ y = 0) → x = 0) : M = ⊤ := by
  classical
  refine Submodule.dualAnnihilator_eq_bot_iff.mp (eq_bot_iff.mpr ?_)
  intro f hf
  obtain ⟨x, rfl⟩ := (dotProductEquiv K ι).surjective f
  rw [h x ((Submodule.mem_dualAnnihilator _).mp hf), map_zero]
  exact Submodule.zero_mem _

/-- The canonical splitting conditions. -/
structure Split [DecidableEq F] (B : GL F K) (Q : (T → K) →ₗ[K] D) : Prop where
  bij : Bijective (P.coord b)
  pair (c e) : P.R c e = read b c ⬝ᵥ P.coord b e
  write (c) : P.coord b (P.W c) = Sum.elim (B.val *ᵥ letter b c) 0
  inj : Injective Q
  factor (e) : P.q e = Q (P.tcoord b e)

omit [Fintype U] [Fintype F] [Fintype T] in
def gram : Matrix F F K :=
  .of fun i j => P.coord b (P.W (b (.inr (.inl j)))) (.inl i)

namespace Adapted

variable {P b} (a : P.Adapted b)
include a

section
omit [Fintype U] [Fintype F] [Fintype T]

lemma R_u (i) : P.R (b (.inl i)) = 0 := by
  rw [← LinearMap.mem_ker, ← a.spanR]
  exact Submodule.subset_span ⟨i, rfl⟩

lemma W_u (i) : P.W (b (.inl i)) = 0 := by
  rw [← LinearMap.mem_ker, ← a.spanW]
  exact Submodule.mem_sup_left (a.R_u i)

lemma W_t (i) : P.W (b (.inr (.inr i))) = 0 := by
  rw [← LinearMap.mem_ker, ← a.spanW]
  exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)

lemma zero_t (h : P.Exact) (e : E) (he : P.q e = 0) : P.tcoord b e = 0 :=
  funext fun i => (h.ker_W _).mp (a.W_t i) e he

end

lemma pair (c e) : P.R c e = read b c ⬝ᵥ P.coord b e := by
  nth_rw 1 [← b.sum_repr c]
  rw [Fintype.sum_sum_type]
  simp only [map_add, map_sum, map_smul, a.R_u, smul_zero, Finset.sum_const_zero,
    zero_add, LinearMap.sum_apply, LinearMap.smul_apply]
  rfl

omit [Fintype U] [Fintype F] [Fintype T] in
lemma ker_read : LinearMap.ker P.R ≤ LinearMap.ker (read b) := by
  classical
  rw [← a.spanR, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  show read b (b (.inl i)) = 0
  funext j
  change b.repr (b _) _ = 0
  simp

omit [Fintype U] [Fintype F] [Fintype T] in
lemma ker_letter : LinearMap.ker P.W ≤ LinearMap.ker (letter b) := by
  classical
  rw [← a.spanW, ← a.spanR, sup_le_iff, Submodule.span_le, Submodule.span_le]
  constructor <;> rintro _ ⟨i, rfl⟩ <;> apply LinearMap.mem_ker.mpr
  all_goals ext; simp [letter]

lemma bij (sep : P.Separated) : Bijective (P.coord b) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun e he => sep e fun c => ?_
    rw [a.pair, he, dotProduct_zero]
  · refine LinearMap.range_eq_top.mp (top_of_sep _ fun x hx => ?_)
    obtain ⟨c, rfl⟩ := read_surjective b x
    exact a.ker_read (show P.R c = 0 from LinearMap.ext fun e =>
      (a.pair c e).trans (hx _ ⟨e, rfl⟩))

lemma write (h : P.Exact) (c : C) :
    P.coord b (P.W c) = Sum.elim (P.gram b *ᵥ letter b c) 0 := by
  funext i
  cases i with
  | inr t => exact congrFun (a.zero_t h _ (h.q_W c)) t
  | inl i =>
    nth_rw 1 [← b.sum_repr c]
    simp only [Fintype.sum_sum_type, map_add, map_sum, map_smul, a.W_u, a.W_t, smul_zero,
      Finset.sum_const_zero, zero_add, add_zero, Finset.sum_apply, Sum.elim_inl]
    rw [mulVec, dotProduct_comm]
    rfl

variable (h : P.Exact) (sep : P.Separated)
include h sep

lemma unit [DecidableEq F] : IsUnit (P.gram b) := by
  rw [← mulVec_injective_iff_isUnit]
  change Injective (P.gram b).mulVecLin
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨c, rfl⟩ := letter_surjective b x
  refine a.ker_letter ((a.bij sep).1 ?_)
  rw [a.write h, show P.gram b *ᵥ letter b c = 0 from hx, map_zero]
  funext i; cases i <;> rfl

lemma ker_tcoord : LinearMap.ker (P.tcoord b) ≤ LinearMap.ker P.q := by
  classical
  intro e (he : P.tcoord b e = 0)
  obtain ⟨x, hx⟩ := mulVec_surjective_iff_isUnit.mpr (a.unit h sep) (P.coord b e ∘ Sum.inl)
  obtain ⟨c, rfl⟩ := letter_surjective b x
  have : P.W c = e := by
    apply (a.bij sep).1
    rw [a.write h, hx]
    funext i
    cases i with
    | inl => rfl
    | inr t => exact congrFun he.symm t
  rw [← this]
  exact h.q_W c

end Adapted

omit [Fintype U] [Fintype F] [Fintype T] in
lemma tcoord_surj (s : Surjective (P.coord b)) : Surjective (P.tcoord b) := by
  intro x
  obtain ⟨e, he⟩ := s (Sum.elim 0 x)
  exact ⟨e, funext fun i => congrFun he (.inr i)⟩

variable [DecidableEq F]

lemma Adapted.split {P : Reader K C E D} {b : Basis (U ⊕ F ⊕ T) K C}
    (a : P.Adapted b) (h : P.Exact) (sep : P.Separated) :
    ∃ B Q, P.Split b B Q := by
  obtain ⟨g, hg⟩ := (P.tcoord b).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (P.tcoord_surj b (a.bij sep).2))
  have eq x : P.tcoord b (g x) = x := DFunLike.congr_fun hg x
  refine ⟨(a.unit h sep).unit, P.q.comp g, a.bij sep, a.pair, a.write h, ?_, ?_⟩
  · exact (injective_iff_map_eq_zero _).mpr fun x hx => (eq x).symm.trans (a.zero_t h _ hx)
  · intro e
    rw [LinearMap.comp_apply, ← sub_eq_zero, ← map_sub]
    refine a.ker_tcoord h sep ?_
    rw [LinearMap.mem_ker, map_sub, eq, sub_self]

namespace Split

omit [Fintype U]

variable {P b} {B : GL F K} {Q : (T → K) →ₗ[K] D}
    (s : P.Split b B Q)
include s

lemma t_surj : Surjective (P.tcoord b) := P.tcoord_surj b s.bij.2

lemma letter_zero (c) : letter b c = 0 ↔ P.W c = 0 := by
  rw [← s.bij.1.eq_iff, s.write, map_zero]
  constructor
  · intro h
    rw [h, mulVec_zero]; funext i; cases i <;> rfl
  · intro h
    apply (mulVec_injective_iff_isUnit.mpr B.isUnit)
    rw [mulVec_zero]
    exact funext fun i => congrFun h (.inl i)

lemma read_zero (c) : read b c = 0 ↔ ∀ e, P.R c e = 0 := by
  classical
  constructor
  · intro h e
    rw [s.pair, h, zero_dotProduct]
  · intro h
    ext i
    obtain ⟨e, he⟩ := s.bij.2 (Pi.single i 1)
    simpa [s.pair, he] using h e

lemma span {ι : Sort*} (v : ι → C) (h : ∀ e, (∀ i, P.R (v i) e = 0) → e = 0) :
    Submodule.span K (Set.range (fun i => read b (v i))) = ⊤ := by
  refine top_of_sep _ fun x hx => ?_
  obtain ⟨e, rfl⟩ := s.bij.2 x
  have hz := h e fun i => by
    rw [s.pair, dotProduct_comm]
    exact hx _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [hz, map_zero]

lemma range : LinearMap.range Q = LinearMap.range P.q := by
  have : P.q = Q.comp (P.tcoord b) := LinearMap.ext s.factor
  rw [this, LinearMap.range_comp, LinearMap.range_eq_top.mpr s.t_surj]
  simp

end Split

/-- Gauge or monodromy symmetry. -/
structure Symmetry (a : K) (gC : C →ₗ[K] C) (gE : E →ₗ[K] E) (gD : D →ₗ[K] D) : Prop where
  nz : a ≠ 0
  surj : Surjective gE
  pair (c e) : P.R (gC c) (gE e) = a * P.R c e
  write (c) : P.W (gC c) = gE (P.W c)
  quot (e) : P.q (gE e) = gD (P.q e)

/-- Matrix action, suppressing maps. -/
def Sym [DecidableEq U] [DecidableEq T] (a : K) (g : GL (U ⊕ F ⊕ T) K)
    (gD : D →ₗ[K] D) : Prop :=
  ∃ gC gE, P.Symmetry a gC gE gD ∧ LinearMap.toMatrix b b gC = g.val

lemma Sym.id [DecidableEq U] [DecidableEq T] : P.Sym b 1 1 .id :=
  ⟨.id, .id, ⟨one_ne_zero, fun e => ⟨e, rfl⟩,
    fun _ _ => (one_mul _).symm, fun _ => rfl, fun _ => rfl⟩, LinearMap.toMatrix_id b⟩

variable [DecidableEq U] [DecidableEq T]

namespace Split

variable {P b} {B : GL F K} {Q : (T → K) →ₗ[K] D}
    (s : P.Split b B Q)
    {a : K} {g : GL (U ⊕ F ⊕ T) K}
    {gC : C →ₗ[K] C} {gE : E →ₗ[K] E} {gD : D →ₗ[K] D}
include s

lemma flag (h : P.Sym b a g gD) : IsFlag g.val := by
  obtain ⟨gC, gE, h, m⟩ := h
  rw [← m]
  constructor
  · ext i j
    suffices read b (gC (b (.inl j))) = 0 by
      simp only [toBlocks₂₁, of_apply, LinearMap.toMatrix_apply]
      exact congrFun this i
    rw [s.read_zero]
    intro e
    obtain ⟨e, rfl⟩ := h.surj e
    have hz : read b (b (.inl j)) = 0 := by ext; simp [read]
    rw [h.pair, (s.read_zero _).mp hz e, mul_zero]
  · ext i j
    suffices letter b (gC (b (.inr (.inr j)))) = 0 by
      simp only [toBlocks₁₂, toBlocks₂₂, of_apply, LinearMap.toMatrix_apply]
      exact congrFun this i
    have hz : letter b (b (.inr (.inr j))) = 0 := by ext; simp [letter]
    rw [s.letter_zero, h.write, (s.letter_zero _).mp hz, map_zero]

lemma transpose (h : P.Symmetry a gC gE gD) (m : LinearMap.toMatrix b b gC = g.val)
    (e : E) :
    g.val.toBlocks₂₂ᵀ *ᵥ P.coord b (gE e) = a • P.coord b e := by
  ext i
  have : g.val.toBlocks₂₂ᵀ i = read b (gC (b (.inr i))) := by
    rw [← m]
    exact funext fun j => LinearMap.toMatrix_apply b b gC (.inr j) (.inr i)
  rw [mulVec, this, ← s.pair, h.pair]
  rfl

lemma lower (h : P.Sym b a g gD) : g.val.toBlocks₂₂ᵀ.toBlocks₂₁ = 0 := by
  rw [toBlocks₂₁_transpose, (s.flag h).t, transpose_zero]

lemma good (h : P.Sym b a g gD) :
    IsGood g.val B.val B.val a (tblock g.val) := by
  refine ⟨s.flag h, ?_, rfl⟩
  have flag := s.flag h
  have low := s.lower h
  obtain ⟨gC, gE, h, m⟩ := h
  refine ext_of_mulVec_single fun j => ?_
  obtain ⟨c, hc⟩ := letter_surjective b (Pi.single j 1)
  rw [← hc, Matrix.smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  have v : b.equivFun (gC c) = g.val *ᵥ b.equivFun c := by
    rw [← m]; exact (LinearMap.toMatrix_mulVec_repr ..).symm
  have eq : letter b (gC c) = fblock g.val *ᵥ letter b c := by
    rw [letter_def, v, flag.fpart_mulVec, letter_def]
  have z := s.transpose h m (P.W c)
  rw [← h.write, s.write, s.write, eq, mulVec_elim_left_of_zero low] at z
  exact funext fun i => congrFun z (.inl i)

open Groups

lemma transform (h : P.Sym b a g gD) (flag : IsFlag g.val) (x : T → K) :
    gD (Q x) = a • Q ((glDual flag.tgl).val *ᵥ x) := by
  obtain ⟨e, rfl⟩ := s.t_surj x
  have low := s.lower h
  obtain ⟨gC, gE, h, m⟩ := h
  rw [← s.factor, ← h.quot, s.factor, ← map_smul]
  let d := glDual flag.tgl
  have z : d⁻¹.val *ᵥ P.tcoord b (gE e) = a • P.tcoord b e :=
    (mulVec_comp_inr_of_zero low (P.coord b (gE e))).symm.trans
      (congrArg (· ∘ Sum.inr) (s.transpose h m e))
  congr 1
  rw [← Matrix.mulVec_smul, ← z, mulVec_mulVec, Units.mul_inv, one_mulVec]

lemma unique {g' : GL (U ⊕ F ⊕ T) K}
    (h : P.Sym b a g gD) (h' : P.Sym b a g' gD) :
    tblock g.val = tblock g'.val := by
  have nz : a ≠ 0 := by obtain ⟨_, _, f, _⟩ := h; exact f.nz
  have eq : glDual (s.flag h).tgl = glDual (s.flag h').tgl := by
    apply Units.ext
    refine ext_of_mulVec_single fun i => s.inj (smul_right_injective D nz ?_)
    exact (s.transform h (s.flag h) _).symm.trans (s.transform h' (s.flag h') _)
  replace eq := congrArg glDual eq
  rw [glDual_glDual, glDual_glDual] at eq
  exact congrArg Units.val eq

lemma good_one (h : P.Sym b 1 g .id) :
    IsGood g.val B.val B.val 1 1 := by
  have z := s.good h
  rw [s.unique h (Sym.id ..), Units.val_one, tblock_one] at z
  exact z

end Split

/-! ### Field extension -/

variable {L : Type} [Field L] [Algebra K L]

section
variable {A A' B B' : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup A'] [Module K A'] [Module L A'] [IsScalarTower K L A']
    [AddCommGroup B'] [Module K B'] [Module L B'] [IsScalarTower K L B']
    {i : A →ₗ[K] A'} {j : B →ₗ[K] B'}
    (hi : IsBaseChange L i) (hj : IsBaseChange L j)
    (f : A →ₗ[K] B) (f' : A' →ₗ[L] B') (w : ∀ a, f' (i a) = j (f a))

include hi hj w

lemma bc_injective (h : Injective f) : Injective f' := by
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
  have e : (hj.lift (i.comp g)).comp f' = .id := by
    refine hi.algHom_ext _ _ fun a => ?_
    rw [LinearMap.comp_apply, w, hj.lift_eq, LinearMap.comp_apply, ← LinearMap.comp_apply g, hg]
    rfl
  exact LeftInverse.injective (g := hj.lift (i.comp g)) (fun a => DFunLike.congr_fun e a)

lemma bc_bijective (h : Bijective f) : Bijective f' := by
  refine ⟨bc_injective hi hj f f' w h.1, ?_⟩
  intro y
  change y ∈ LinearMap.range f'
  induction y using hj.inductionOn with
  | tmul b =>
    obtain ⟨a, rfl⟩ := h.2 b
    exact ⟨i a, w a⟩
  | smul _ _ z => exact Submodule.smul_mem _ _ z
  | add _ _ z z' => exact Submodule.add_mem _ z z'

end

variable {C' E' D' : Type} [AddCommGroup C'] [AddCommGroup E'] [AddCommGroup D']
    [Module L C'] [Module L E'] [Module L D'] [Module K C'] [Module K E'] [Module K D']
    [IsScalarTower K L C'] [IsScalarTower K L E'] [IsScalarTower K L D']
    (P' : Reader L C' E' D')
    (i : C →ₗ[K] C') (j : E →ₗ[K] E') (k : D →ₗ[K] D')

structure BC : Prop where
  bci : IsBaseChange L i
  bcj : IsBaseChange L j
  bck : IsBaseChange L k
  pair (c e) : P'.R (i c) (j e) = algebraMap K L (P.R c e)
  write (c) : P'.W (i c) = j (P.W c)
  quot (e) : P'.q (j e) = k (P.q e)

variable {P b P' i j k}

omit [DecidableEq U] [DecidableEq T]

omit [Fintype U] in
lemma BC.split (h : P.BC P' i j k) {B : GL F K} {Q : (T → K) →ₗ[K] D}
    (s : P.Split b B Q)
    (b' : Basis (U ⊕ F ⊕ T) L C') (hb : ∀ x, b' x = i (b x))
    (hr : ∀ c x, b'.repr (i c) x = algebraMap K L (b.repr c x)) :
    ∃ Q', P'.Split b' (GeneralLinearGroup.map (algebraMap K L) B) Q' ∧
      ∀ x, Q' (algebraMap K L ∘ x) = k (Q x) := by
  have coord (e) : P'.coord b' (j e) = algebraMap K L ∘ P.coord b e := by
    ext
    simp [coord_apply, hb, h.pair]
  have bc := (IsBaseChange.linearMap K L).finitePow T
  let Q' := bc.lift (k.comp Q)
  have eq x : Q' (algebraMap K L ∘ x) = k (Q x) := bc.lift_eq _ x
  refine ⟨Q', ⟨bc_bijective h.bcj ((IsBaseChange.linearMap K L).finitePow _) _ _ coord s.bij,
    ?_, ?_, bc_injective bc h.bck _ _ eq s.inj, ?_⟩, eq⟩
  · intro c e
    induction c using h.bci.inductionOn with
    | tmul c =>
      induction e using h.bcj.inductionOn with
      | tmul e =>
        rw [h.pair, coord, s.pair, RingHom.map_dotProduct,
          show read b' (i c) = algebraMap K L ∘ read b c from funext fun _ => hr _ _]
      | smul _ _ z => simp [z]
      | add _ _ z z' => simp [z, z']
    | smul _ _ z => simp [z]
    | add _ _ z z' => simp [z, z']
  · intro c
    induction c using h.bci.inductionOn with
    | tmul c =>
      rw [h.write, coord, s.write,
        show letter b' (i c) = algebraMap K L ∘ letter b c from funext fun _ => hr _ _]
      ext (f|t)
      · exact RingHom.map_mulVec _ _ _ f
      · exact map_zero _
    | smul _ _ z => ext (_|_) <;> simp [z, Matrix.mulVec_smul]
    | add _ _ z z' => ext (_|_) <;> simp [z, z', Matrix.mulVec_add]
  · intro e
    induction e using h.bcj.inductionOn with
    | tmul e =>
      have : P'.tcoord b' (j e) = algebraMap K L ∘ P.tcoord b e :=
        funext fun x => congrFun (coord e) (.inr x)
      rw [this, eq, h.quot, s.factor]
    | smul _ _ z => simp [z]
    | add _ _ z z' => simp [z, z']

end Reader
end OAI.NumberTheory.Transcendence.MumfordTate.M

/-! ### Rank one monodromy -/

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open Module

variable {K E E' : Type} [Field K]
    [AddCommGroup E] [Module K E]
    [AddCommGroup E'] [Module K E']
    {G G' : Type}

/-- There is a group element with variation rank at most one and
no common fixed vectors for its conjugates. -/
def SharpVariation (ρ : G → (E ≃ₗ[K] E)) : Prop :=
  ∃ m : G, (∃ f : E →ₗ[K] K, ∀ e, f e = 0 → ρ m e = e) ∧
    ∀ e, (∀ g, ρ m (ρ g e) = ρ g e) → e = 0

lemma SharpVariation.transport {ρ : G → (E ≃ₗ[K] E)} (h : SharpVariation ρ)
    (ρ' : G' → (E' ≃ₗ[K] E')) (i : E' ≃ₗ[K] E)
    (lift : ∀ g : G, ∃ g', ∀ x, i (ρ' g' x) = ρ g (i x)) :
    SharpVariation ρ' := by
  obtain ⟨m, ⟨f, hf⟩, det⟩ := h
  obtain ⟨m', eq⟩ := lift m
  refine ⟨m', ⟨f.comp i.toLinearMap, fun x hx => i.injective ((eq x).trans (hf _ hx))⟩,
    fun x hx => (map_eq_zero_iff i i.injective).mp (det (i x) fun g => ?_)⟩
  obtain ⟨g', hg'⟩ := lift g
  rw [← hg', ← eq, hx]

lemma SharpVariation.finite [Module.Finite K E]
    {ρ : G → (E ≃ₗ[K] E)} (h : SharpVariation ρ) :
    ∃ n : ℕ, ∃ v : Fin n → G, SharpVariation (ρ ∘ v) := by
  classical
  obtain ⟨m, rank, det⟩ := h
  let L (g : G) := LinearMap.ker (((ρ m).toLinearMap - LinearMap.id).comp (ρ g).toLinearMap)
  let M (s : Finset G) := ⨅ g ∈ s, L g
  have mem (s : Finset G) (e : E) :
      e ∈ M s ↔ ∀ g ∈ s, ρ m (ρ g e) = ρ g e := by
    simp [M, L, Submodule.mem_iInf, sub_eq_zero]
  obtain ⟨s, _, min⟩ := (measure fun s => finrank K (M s)).wf.has_min _ Set.univ_nonempty
  have eq (g) : M (insert g s) = M s :=
    Submodule.eq_of_le_of_finrank_le
      (fun e he => (mem ..).mpr fun _ h => (mem ..).mp he _ (Finset.mem_insert_of_mem h))
      (not_lt.mp (min _ trivial))
  let t := insert m s
  have h : SharpVariation (fun g : t => ρ g) := by
    refine ⟨⟨m, Finset.mem_insert_self ..⟩, rank, fun e he => det e fun g => ?_⟩
    have hs := (mem s e).mpr fun i hi => he ⟨i, Finset.mem_insert_of_mem hi⟩
    rw [← eq g] at hs
    exact (mem ..).mp hs g (Finset.mem_insert_self ..)
  let f := Fintype.equivFin t
  exact ⟨_, fun i => f.symm i, h.transport _ (.refl ..) fun g => ⟨f g, by simp⟩⟩

lemma Reader.separate {C D : Type}
    [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]
    (P : Reader K C E D) (ex : P.Exact)
    (σ : G → (C ≃ₗ[K] C))
    (closure : ∀ g h, ∃ k, ∀ c, σ g (σ k c) = σ h c)
    (ρ : G → (E ≃ₗ[K] E)) (sharp : SharpVariation ρ)
    (pair : ∀ g c e, P.R (σ g c) (ρ g e) = P.R c e)
    (write : ∀ g c, P.W (σ g c) = ρ g (P.W c))
    (η : C) (bright : P.W η ≠ 0)
    (e : E) (he : ∀ g, P.R (σ g η) e = 0) :
    e = 0 := by
  obtain ⟨m, ⟨f, hf⟩, det⟩ := sharp
  have stable (z) (hz : ∀ g, P.R (σ g η) z = 0) (g h) :
      P.R (σ h η) (ρ g z) = 0 := by
    obtain ⟨k, hk⟩ := closure g h
    rw [← hk, pair, hz]
  refine det e fun h => hf _ ?_
  by_contra hn
  let z := ρ h e
  have hz : ∀ g, P.R (σ g η) z = 0 := stable e he h
  refine bright (det _ fun g => ?_)
  rw [← write, ← write, ← sub_eq_zero, ← map_sub, ex.ker_W]
  intro y _
  obtain ⟨x, rfl⟩ := (ρ m).surjective y
  rw [map_sub, LinearMap.sub_apply, pair, sub_eq_zero]
  have eq := hf (x - (f x / f z) • z) (by
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hn, sub_self])
  have r := congrArg (fun v => P.R (σ g η) v) eq
  simpa only [map_sub, map_smul, hz, stable z hz, smul_zero, sub_zero] using r.symm

end OAI.NumberTheory.Transcendence.MumfordTate.M
