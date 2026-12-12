module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.SplitBundle
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Extracting lines and the section induction

We use Smith normal form from mathlib to put a column over a PID
into standard shape. Applied to a morphism from a line, this lets us
view the target bundle as an extension by another line (of at least
the original degree), i.e., an upper-triangular block matrix.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.FF.Split

variable {p : ℕ} [Fact p.Prime]

open Matrix Module

section PID
variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

omit [DecidableEq m] in
lemma adapted_basis (v : n → R) (card : Fintype.card n = Fintype.card (Unit ⊕ m)) :
    ∃ b : Basis (Unit ⊕ m) R (n → R), ∀ j, b.repr v (.inr j) = 0 := by
  obtain ⟨k,B⟩ := (R ∙ v).smithNormalForm (Pi.basisFun R n)
  have hk : k ≤ 1 := by
    have h : finrank R (R ∙ v) ≤ 1 := finrank_span_le_card ({v} : Set _)
    simpa [finrank_eq_card_basis B.bN] using h
  obtain ⟨e,he⟩ : ∃ e : n ≃ Unit ⊕ m, ∀ i, e (B.f i) = Sum.inl () := by
    let e := Fintype.equivOfCardEq card
    cases k with
    | zero => exact ⟨e, fun i => Fin.elim0 i⟩
    | succ k =>
      obtain rfl : k = 0 := by omega
      exact ⟨e.setValue (B.f 0) (.inl ()), by intro i; rw [show i = 0 by omega]; simp⟩
  refine ⟨B.bM.reindex e, fun j => ?_⟩
  rw [Basis.repr_reindex_apply]
  exact B.repr_eq_zero_of_notMem_range ⟨v, Submodule.mem_span_singleton_self v⟩
    (by rintro ⟨i,h⟩; specialize he i; rw [h, Equiv.apply_symm_apply] at he; contradiction)

lemma adapt_column (x : Matrix n Unit R)
    (card : Fintype.card n = Fintype.card (Unit ⊕ m)) :
    ∃ X : Matrix (Unit ⊕ m) n R, Onto X ∧ ∃ a, X * x = fromRows (box a) 0 := by
  let v := x.col ()
  let b₀ := Pi.basisFun R n
  obtain ⟨b,hb⟩ := adapted_basis v card
  refine ⟨b.toMatrix b₀, ⟨b₀.toMatrix b, by rw [Basis.toMatrix_mul_toMatrix]; simp⟩,
    b.repr v (.inl ()), ?_⟩
  have h := b₀.toMatrix_mulVec_repr b v
  rw [show (b₀.repr v : n → R) = v from funext (Pi.basisFun_repr R n v)] at h
  ext j ⟨⟩
  exact (congrFun h j).trans (by cases j with
    | inl _ => rfl
    | inr i => exact hb i)

end PID

namespace Bundle
variable {M : Model p} {h : ℕ}
variable {m n o : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype o] [DecidableEq o]

/-- Extension with a line. -/
def upper (L : Line M h) (Q : Bundle M h m) (r : Matrix Unit m (Edges M h)) :
    Bundle M h (Unit ⊕ m) where
  mat := fromBlocks (box L.values) r 0 Q.mat
  det_unit := by
    rw [det_fromBlocks_zero₂₁, det_unique, box_apply]
    exact L.unit.mul Q.det_unit

section Upper
variable (L : Line M h) (Q : Bundle M h m) (r : Matrix Unit m (Edges M h))

lemma upper_mat : (upper L Q r).mat = fromBlocks (box L.values) r 0 Q.mat := rfl

lemma det_upper : (upper L Q r).determinant = L * Q.determinant :=
  values_injective (by
    rw [det_values, upper_mat, det_fromBlocks_zero₂₁, det_unique, box_apply,
      values_mul, det_values])

@[simp] lemma degree_upper [NeZero h] :
    (upper L Q r).degree = L.degree + Q.degree := by simp [degree, det_upper]

lemma pull_upper {k : ℕ} (π : ZMod k →+* ZMod h) :
    (upper L Q r).pull π = upper (L.pull π) (Q.pull π) (r.map (along π)) :=
  Bundle.ext (by ext (i|i) (j|j) <;> rfl)

lemma mor_upper (G : Bundle M h n) (a : Matrix Unit n (Patches M h))
    (x : Matrix m n (Patches M h)) :
    G.Mor (upper L Q r) (fromRows a x) ↔
      a.map start * G.mat = L.values • a.map stop + r * x.map stop ∧ G.Mor Q x := by
  rw [Mor, Mor, fromRows_map, fromRows_map, upper_mat, fromRows_mul,
    fromBlocks_mul_fromRows, Matrix.zero_mul, zero_add, box_mul, fromRows_ext_iff]

lemma has_upper : (upper L Q r).Has L := by
  refine ⟨fromRows 1 0, ?_, ?_⟩
  · rw [mor_upper, Mor, line_mat, one_map, one_map, mul_box]
    simp
  · intro h
    exact one_ne_zero (congrArg (fun X => X (Sum.inl ()) ()) h)

lemma proj_mor : (upper L Q r).Mor Q (fromCols 0 1) := by
  rw [Mor, upper_mat, fromCols_map, fromCols_map, fromCols_mul_fromBlocks, mul_fromCols,
    one_map, one_map]
  simp

lemma onto_proj : Onto (fromCols 0 1 : Matrix m (Unit ⊕ m) (Patches M h)) :=
  ⟨fromRows 0 1, by rw [fromCols_mul_fromRows, Matrix.zero_mul, zero_add, Matrix.one_mul]⟩

lemma upper_projects : (upper L Q r).Projects Q := ⟨_,proj_mor ..,onto_proj⟩

variable {L Q r}

lemma factor_upper {F : Bundle M h n} {T : Matrix n (Unit ⊕ m) (Patches M h)}
    (ht : (upper L Q r).Mor F T)
    {a : Patches M h} (ha : ∀ i, a i ≠ 0) (hz' : T * fromRows (box a) (0 : Col M h m) = 0) :
    ∃ Z, Q.Mor F Z ∧ Z * (fromCols 0 1 : Matrix m (Unit ⊕ m) (Patches M h)) = T := by
  rw [← fromCols_toCols T, fromCols_mul_fromRows, Matrix.mul_zero, add_zero] at hz'
  have hz := regular_column ha hz'
  have eq : T.toCols₂ * (fromCols 0 1 : Matrix m (Unit ⊕ m) (Patches M h)) = T := by
    rw [mul_fromCols, Matrix.mul_zero, Matrix.mul_one, ← hz, fromCols_toCols]
  exact ⟨_, (proj_mor L Q r).cancel onto_proj (eq.symm ▸ ht), eq⟩

variable (L Q r)

lemma upper_empty [IsEmpty m] : (upper L Q r).Iso (line L) := by
  refine Iso.symm ⟨by simp, fromRows 1 0, ?_, fromCols 1 0, ?_⟩
  · rw [mor_upper, Mor, line_mat, one_map, one_map, mul_box]; simp
  · rw [fromRows_mul_fromCols]
    ext (i|i) (j|j)
    · simp
    · exact isEmptyElim j
    · exact isEmptyElim i
    · exact isEmptyElim i

lemma upper_iso {K : Line M h} {F : Bundle M h n} {s : Matrix Unit n (Edges M h)}
    (card : Fintype.card m = Fintype.card n)
    {U : Col M h Unit} (hU : (line L).Mor (line K) U) (oU : Onto U)
    {V : Matrix n m (Patches M h)} (hV : Q.Mor F V) (oV : Onto V)
    (compat : U.map start * r = s * V.map stop) :
    (upper L Q r).Iso (upper K F s) := by
  refine ⟨by simp [card], fromBlocks U 0 0 V, ?_, ?_⟩
  · rw [Mor, line_mat, line_mat] at hU
    rw [Mor, upper_mat, upper_mat, fromBlocks_map, fromBlocks_map, fromBlocks_multiply,
      fromBlocks_multiply]
    simp [hU, compat, hV.eqn]
  · obtain ⟨U',eU⟩ := oU
    obtain ⟨V',eV⟩ := oV
    exact ⟨fromBlocks U' 0 0 V', by simp [fromBlocks_multiply,eU,eV]⟩

lemma upper_change_line [NeZero h] {K : Line M h} (hd : L.degree = K.degree) :
    ∃ s, (upper L Q r).Iso (upper K Q s) := by
  obtain ⟨U,hU,oU⟩ := (iso_lines hd).projects
  exact ⟨U.map start * r, upper_iso L Q r rfl hU oU Q.mor_id onto_one
    (by rw [one_map, Matrix.mul_one])⟩

end Upper

lemma realize_basis (E : Bundle M h n) (card : Fintype.card n = Fintype.card m)
    {X : Matrix m n (Patches M h)} (onto : Onto X) : ∃ F, E.Mor F X := by
  obtain ⟨Y,e⟩ := onto
  have e' := reverse_one card e
  have o : Onto (X.map start * E.mat * Y.map stop) :=
    (((show Onto X from ⟨_,e⟩).map start).mul E.onto).mul
      ((show Onto Y from ⟨_,e'⟩).map stop)
  rw [onto_iff_unit, isUnit_iff_isUnit_det] at o
  exact ⟨⟨_,o⟩, by
    change _ = (_ * Y.map stop) * X.map stop
    rw [Matrix.mul_assoc, ← Matrix.map_mul, e', one_map, Matrix.mul_one]⟩

lemma adapt_patches (x : Col M h n) (card : Fintype.card n = Fintype.card (Unit ⊕ m)) :
    ∃ X : Matrix (Unit ⊕ m) n (Patches M h), Onto X ∧
      ∃ a, X * x = fromRows (box a) 0 := by
  choose X hX a ha using fun i => adapt_column (slice x i) card
  choose Y hY using hX
  refine ⟨pack X, ⟨pack Y, slice_ext fun i => ?_⟩, a, slice_ext fun i => ?_⟩
  · rw [slice_mul, slice_pack, slice_pack, hY, slice_one]
  · rw [slice_mul, slice_pack, ha, slice, fromRows_map]
    rfl

variable [NeZero h]

lemma recognize_upper {F : Bundle M h (Unit ⊕ m)} {L : Line M h} {a : Patches M h}
    (hx : (line L).Mor F (fromRows (box a) 0))
    (hne : fromRows (box a) (0 : Col M h m) ≠ 0) :
    (∀ i, a i ≠ 0) ∧ ∃ K : Line M h, L.degree ≤ K.degree ∧ ∃ Q r, F = upper K Q r := by
  have ha (i) : a i ≠ 0 := by
    intro h
    apply hx.nowhere hne i
    ext (u|u) v
    · exact h
    · rfl
  refine ⟨ha, ?_⟩
  let A := F.mat.toBlocks₁₁
  let B := F.mat.toBlocks₁₂
  let C := F.mat.toBlocks₂₁
  let D := F.mat.toBlocks₂₂
  have e : F.mat = fromBlocks A B C D := (fromBlocks_toBlocks _).symm
  have hz : C = 0 := by
    rw [Mor,e,fromRows_map,fromRows_map,fromRows_mul,fromBlocks_mul_fromRows,
      fromRows_ext_iff] at hx
    have he : stop a • C = 0 := by simpa [box_map, mul_box] using hx.2.symm
    have u : IsUnit (stop a) :=
      Pi.isUnit_iff.mpr fun i => isUnit_iff_ne_zero.mpr (lo_ne (ha _))
    exact u.smul_eq_zero.mp he
  rw [hz] at e
  have hd := F.det_unit
  rw [e,det_fromBlocks_zero₂₁,det_unique] at hd
  let K := lineOf _ (isUnit_of_mul_isUnit_left hd)
  let Q : Bundle M h m := ⟨D, isUnit_of_mul_isUnit_right hd⟩
  have hf : F = upper K Q B := Bundle.ext e
  refine ⟨K, has_line.mp ⟨box a, ?_, ?_⟩, Q, B, hf⟩
  · rw [hf, mor_upper] at hx
    rw [Mor, line_mat K, box_mul]
    simpa using hx.1
  · intro bad
    apply hne
    rw [bad, fromRows_zero]

variable {E : Bundle M h n} {L : Line M h}

lemma extract_mor {x : Col M h n}
    (card : Fintype.card n = Fintype.card (Unit ⊕ m))
    (hx : (line L).Mor E x) (hne : x ≠ 0) :
    ∃ K : Line M h, L.degree ≤ K.degree ∧
    ∃ (Q : Bundle M h m), ∃ r X a, E.Mor (upper K Q r) X ∧ Onto X ∧
      X * x = fromRows (box a) 0 ∧ ∀ i, a i ≠ 0 := by
  obtain ⟨X, oX, a, shape⟩ := adapt_patches x card
  obtain ⟨F, hF⟩ := realize_basis E card oX
  have ht := hF.comp hx
  have nt : X * x ≠ 0 := by
    obtain ⟨Y,e⟩ := oX
    exact fun bad => hne (by rw [← Matrix.one_mul x, ← reverse_one card e,
      Matrix.mul_assoc, bad, Matrix.mul_zero])
  rw [shape] at ht nt
  obtain ⟨ha,K,hd,Q,r,rfl⟩ := recognize_upper ht nt
  exact ⟨K,hd,Q,r,X,a,hF,oX,shape,ha⟩

abbrev TailIndex (n : Type) [Fintype n] := Fin (Fintype.card n - 1)

omit [DecidableEq n] in
lemma tail_card (n : Type) [Fintype n] [Nonempty n] :
    Fintype.card n = Fintype.card (Unit ⊕ TailIndex n) := by
  simp [TailIndex]
  have := Fintype.card_pos (α := n)
  omega

lemma tail_lt (n : Type) [Fintype n] [Nonempty n] :
    Fintype.card (TailIndex n) < Fintype.card n := by
  have := tail_card n
  rw [Fintype.card_sum, Fintype.card_unit] at this
  omega

omit [NeZero h] in
lemma nonempty_of_ne {R : Type*} [Zero R] {u v : Type} {X : Matrix u v R} (hx : X ≠ 0) :
    Nonempty u ∧ Nonempty v := by
  constructor <;> by_contra! hh <;> apply hx <;> ext i j
  · exact isEmptyElim i
  · exact isEmptyElim j

lemma Has.extract (he : E.Has L) :
    ∃ K : Line M h, L.degree ≤ K.degree ∧
    ∃ Q : Bundle M h (TailIndex n), ∃ r, E.Iso (upper K Q r) := by
  obtain ⟨x,hx,hne⟩ := he
  have := (nonempty_of_ne hne).1
  obtain ⟨K,hd,Q,r,X,_,hX,oX,-⟩ := extract_mor (tail_card n) hx hne
  exact ⟨K,hd,Q,r,tail_card n,X,hX,oX⟩

lemma Mor.descend {F : Bundle M h m} {T : Matrix m n (Patches M h)} (ht : E.Mor F T)
    (nt : T ≠ 0) {x : Col M h n} (hx : (line L).Mor E x) (nx : x ≠ 0) (he : T * x = 0) :
    ∃ Q : Bundle M h (TailIndex n), E.Projects Q ∧ ∃ Z, Q.Mor F Z ∧ Z ≠ 0 := by
  have := (nonempty_of_ne nx).1
  obtain ⟨K,-,Q,r,X,a,hX,oX,shape,ha⟩ := extract_mor (tail_card n) hx nx
  refine ⟨Q, Projects.trans ⟨X,hX,oX⟩ (upper_projects ..), ?_⟩
  obtain ⟨Y,e⟩ := oX
  have e' := reverse_one (tail_card n) e
  have hker : (T * Y) * fromRows (box a) (0 : Col M h (TailIndex n)) = 0 := by
    rw [← shape, Matrix.mul_assoc, ← Matrix.mul_assoc Y, e', Matrix.one_mul, he]
  obtain ⟨Z,hZ,eq⟩ := factor_upper (ht.comp (hX.back (tail_card n) e)) ha hker
  exact ⟨Z,hZ, fun bad => nt ((show Onto Y from ⟨_,e'⟩).cancel_zero
    (by rw [← eq, bad, Matrix.zero_mul]))⟩

lemma Ample.pos {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    {E : Bundle M h n} (he : E.Ample) : 0 < E.degree := by
  obtain ⟨K,hd,Q,r,e⟩ := he.spans.has.extract
  rw [Line.degree_one] at hd
  rcases isEmpty_or_nonempty (TailIndex n) with hempty | hn
  · have ei := e.trans (upper_empty ..)
    rw [ei.degree, degree_line]
    exact (he.projects ei.projects).pos_line
  · rw [e.degree, degree_upper]
    have aq := he.projects (e.projects.trans (upper_projects ..))
    exact add_pos_of_nonneg_of_pos hd (Ample.pos aq)
termination_by Fintype.card n
decreasing_by exact tail_lt n

/-! ### Splitting off a summand -/

def Summand (E : Bundle M h n) (L : Line M h) :=
  ∃ x y, (line L).Mor E x ∧ E.Mor (line L) y ∧ y * x = 1

omit [NeZero h] in
lemma Summand.transport {F : Bundle M h m} (he : E.Summand L) (hiso : E.Iso F) :
    F.Summand L := by
  obtain ⟨x,y,hx,hy,e⟩ := he
  obtain ⟨X,Y,hX,hY,-,e'⟩ := hiso.pair
  exact ⟨_,_, hX.comp hx, hy.comp hY, by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Y, e', Matrix.one_mul, e]⟩

lemma Summand.extract (he : E.Summand L) :
    ∃ Q : Bundle M h (TailIndex n), E.Iso (upper L Q 0) := by
  obtain ⟨x,y,hx,hy,e⟩ := he
  have nx : x ≠ 0 := fun bad => one_ne_zero (e.symm.trans (by rw [bad, Matrix.mul_zero]))
  have := (nonempty_of_ne nx).1
  obtain ⟨K,-,Q,r,X,a,hX,oX,shape,-⟩ := extract_mor (tail_card n) hx nx
  let Z : Matrix (TailIndex n) n (Patches M h) := fromCols 0 1 * X
  have hZ : E.Mor Q Z := (proj_mor K Q r).comp hX
  have oz : Onto Z := onto_proj.mul oX
  have zx : Z * x = 0 := by
    unfold Z
    rw [Matrix.mul_assoc, shape, fromCols_mul_fromRows,
      Matrix.zero_mul, Matrix.mul_zero, add_zero]
  refine ⟨Q, tail_card n, fromRows y Z, ?_, ?_⟩
  · rw [mor_upper, Matrix.zero_mul, add_zero, ← box_mul]
    exact ⟨hy,hZ⟩
  · obtain ⟨W,w⟩ := oz
    refine ⟨fromCols x (W - x * (y * W)), ?_⟩
    rw [fromRows_mul_fromCols, Matrix.mul_sub, ← Matrix.mul_assoc y x, Matrix.mul_sub,
      ← Matrix.mul_assoc Z x, zx, e, w, Matrix.one_mul, Matrix.zero_mul, sub_zero,
      sub_self, fromBlocks_one]

lemma solve_top {K : Line M h} (hd : L.degree ≤ K.degree)
    (c : Matrix Unit Unit (Edges M h)) :
    ∃ z : Col M h Unit, z.map start * (line L).mat = K.values • z.map stop + c := by
  obtain ⟨x,hx⟩ := Line.surjective_delta (L := K/L) (by simpa using hd)
    (fun i => c () () i / L i)
  refine ⟨box x, ?_⟩
  rw [line_mat,mul_box]
  ext ⟨⟩ ⟨⟩ i
  change (L i : M.L) * M.hi (x i) = (K i : M.L) * M.lo (x (i+1)) + c () () i
  have e := congrFun hx i
  rw [Line.delta_apply, Pi.div_apply, Units.val_div_eq_div_val] at e
  field_simp at e
  linear_combination e

lemma Summand.lift_upper {K : Line M h} (he : E.Summand L) (hd : L.degree ≤ K.degree)
    (r : Matrix Unit n (Edges M h)) :
    (upper K E r).Summand L := by
  obtain ⟨x,y,hx,hy,e⟩ := he
  obtain ⟨z,hz⟩ := solve_top hd (r * x.map stop)
  exact ⟨fromRows z x, _, (mor_upper ..).mpr ⟨hz,hx⟩, hy.comp (proj_mor K E r), by
    rw [Matrix.mul_assoc, fromCols_mul_fromRows, Matrix.zero_mul, Matrix.one_mul, zero_add,e]⟩

/-! ### The simultaneous induction

Conditional on the existence of the push-forwards with their properties.
-/

def Kernel (E : Bundle M h n) :=
  ∀ r : Matrix Unit n (Edges M h), ∃ x : Col M h n, x ≠ 0 ∧ (line 1).Mor E x ∧
    ∃ y : Col M h Unit, y.map start = (standard M h (-1)).values • y.map stop + r * x.map stop

omit [NeZero h] in
lemma Kernel.upper_section (he : E.Kernel) (r : Matrix Unit n (Edges M h)) :
    (upper (standard M h (-1)) E r).Has 1 := by
  obtain ⟨x,hx,sx,y,hy⟩ := he r
  refine ⟨fromRows y x, ?_, ?_⟩
  · rw [mor_upper, line_mat, show Line.values (1 : Line M h) = 1 from rfl,
      box_one, Matrix.mul_one]
    exact ⟨hy,sx⟩
  · intro h
    exact hx (by ext i j : 1; exact congrArg (fun Y => Y (.inr i) j) h)

/-- K statement in rank < b. -/
def KernelBelow (M : Model p) (b : ℕ) : Prop :=
  ∀ {h : ℕ} [NeZero h] {n : Type} [Fintype n] [DecidableEq n] (E : Bundle M h n),
    Fintype.card n < b → E.Mer → 0 < E.degree → E.Kernel

lemma section_step [Nonempty n] (ih : KernelBelow M (Fintype.card n))
    (hm : E.Mer) (hd : 0 ≤ E.degree)
    (hx : E.Has (standard M h (-1))) : E.Has 1 := by
  obtain ⟨K,hK,Q,r,hiso⟩ := hx.extract
  rw [Line.degree_standard] at hK
  rcases le_or_gt 0 K.degree with hk | hk
  · exact ((has_upper K Q r).transport hiso.symm).of_le (by simpa)
  · have hk' : K.degree = -1 := by omega
    have hmk := hm.projects (hiso.projects.trans (upper_projects ..))
    rw [hiso.degree, degree_upper, hk'] at hd
    have k := ih Q (tail_lt n) hmk (by omega)
    obtain ⟨s,hs⟩ := upper_change_line K Q r (hk'.trans (Line.degree_standard (-1)).symm)
    exact (k.upper_section s).transport (hiso.trans hs).symm

lemma section_of_kernel [Nonempty n] (ih : KernelBelow M (Fintype.card n))
    (hm : E.Mer) (hd : 0 ≤ E.degree) : E.Has 1 := by
  suffices aux : ∀ j : ℕ, E.Has (standard M h (-j)) → E.Has 1 by
    obtain ⟨L,hL⟩ := hm
    exact aux (-L.degree).toNat (hL.has.of_le (by rw [Line.degree_standard]; omega))
  intro j
  induction j with
  | zero => simp [standard_zero]
  | succ j recu =>
    intro hj
    apply recu
    rw [standard_neg, ← has_twist_section]
    apply section_step ih (hm.twist _)
    · rw [degree_twist, Line.degree_standard]
      positivity
    · have hs := (has_twist _ (standard M h j)).mpr hj
      rwa [← standard_add, show (j : ℤ) + -(↑(j+1 : ℕ) : ℤ) = -1 by omega] at hs

lemma kernel_of_source {m : Type} [Fintype m] [DecidableEq m]
    (ih : KernelBelow M (Fintype.card n))
    {F : Bundle M h m} (card : Fintype.card m ≤ Fintype.card n)
    (ample : F.Ample) (hk : F.Kernel)
    {T : Matrix n m (Patches M h)} (ht : F.Mor E T) (nt : T ≠ 0) :
    E.Kernel := by
  intro r
  obtain ⟨x,nx,hx,y,hy⟩ := hk (r * T.map stop)
  by_cases he : T * x = 0
  · obtain ⟨Q,pq,Z,hz,nz⟩ := ht.descend nt hx nx he
    have aq := ample.projects pq
    have := (nonempty_of_ne nt).2
    have := (nonempty_of_ne nz).2
    have lt := (tail_lt m).trans_le card
    exact kernel_of_source ih lt.le aq (ih Q lt aq.mer aq.pos) hz nz r
  · exact ⟨_, he, ht.comp hx, y, by rwa [Matrix.map_mul, ← Matrix.mul_assoc]⟩
termination_by Fintype.card m
decreasing_by
  have := (nonempty_of_ne nt).2
  exact tail_lt m

def Provides (M : Model p) : Prop :=
  ∀ {h k : ℕ} [NeZero h] [NeZero k] (π : ZMod k →+* ZMod h)
    {n : Type} [Fintype n] [DecidableEq n] (E : Bundle M h n),
    (E.pull π).Has (standard M k 1) →
      ∃ F : Bundle M h (Sheet π), F.Ample ∧ F.Kernel ∧ ∃ T, F.Mor E T ∧ T ≠ 0

lemma pos_rank (hd : 0 < E.degree) : Nonempty n := by
  by_contra! hn
  exact hd.ne (degree_empty E).symm

lemma kernel_induction_step (provide : Provides M) (ih : KernelBelow M (Fintype.card n))
    (hm : E.Mer) (hd : 0 < E.degree) : E.Kernel := by
  have := pos_rank hd
  obtain ⟨k, _, π, hπ⟩ := sheet_cover (h := h) _ (Fintype.card_pos (α := n))
  have hs : (E.pull π).Has (standard M k 1) := by
    suffices ((E.pull π).twist (standard M k (-1))).Has 1 by
      rwa [has_twist_section, standard_neg _ _ 1, inv_inv] at this
    apply section_of_kernel ih ((hm.pull π).twist _)
    rw [degree_twist, degree_pull, Line.degree_standard, hπ, ← mul_add]
    exact mul_nonneg (by positivity) (by omega)
  obtain ⟨F,ample,hk,T,ht,nt⟩ := provide π E hs
  exact kernel_of_source ih hπ.le ample hk ht nt

lemma kernel_all (provide : Provides M) (b : ℕ) : KernelBelow M b := by
  induction b with
  | zero =>
    intro _ _ _ _ _ _ hlt
    exact (Nat.not_lt_zero _ hlt).elim
  | succ b ih =>
    intro h _ n _ _ E hlt
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt | rfl
    · exact ih E hlt
    · exact kernel_induction_step provide ih

theorem effective_section (provide : Provides M) [Nonempty n]
    (hm : E.Mer) (hd : 0 ≤ E.degree) : E.Has 1 :=
  section_of_kernel (kernel_all provide _) hm hd

end Bundle
end OAI.NumberTheory.Transcendence.FF.Split
