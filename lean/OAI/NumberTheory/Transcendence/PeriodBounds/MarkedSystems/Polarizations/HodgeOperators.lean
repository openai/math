module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.PolarizedVariations
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodOperations
import OAI.NumberTheory.Transcendence.Groups.VecSpan
import OAI.NumberTheory.Transcendence.Groups.RSys.Subquotient


noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.HodgeSystem

open Groups Matrix Function Arith.Local

variable {p : ℕ} [Fact p.Prime] {H : Hall}
variable {k m n : Type} [DecidableEq k] [Fintype k] [DecidableEq m] [Fintype m]
  [DecidableEq n] [Fintype n]
variable (X : HodgeSystem p H m) (Y : HodgeSystem p H n)

@[expose] public section

/-- Operator slots. -/
inductive Page (H : Hall) where
  | hodge (x : H.Mark) (t : HT)
  | ar (x y : H.Mark) (r : H.Route (H.loc x) (H.loc y))
  | inertia

/-- RSys encoding, with distinguished inertia (take 1 to omit). -/
def book (S : GL m ℚ) : RSys ⊤ (Page H) m where
  P := 1
  T
   | .hodge x t => (X.fiber x).action t
   | .ar x y r => GeneralLinearGroup.map (stdEmb p) (X.tr x y r)
   | .inertia => GeneralLinearGroup.map (algebraMap ℚ ℂ) S

@[simp] lemma book_P (S) : (X.book S).P = 1 := rfl

@[simp] lemma book_hodge (S x t) :
    (X.book S).T (.hodge x t) = (X.fiber x).action t := rfl

@[simp] lemma book_ar (S x y r) :
    (X.book S).T (.ar x y r) = GeneralLinearGroup.map (stdEmb p) (X.tr x y r) := rfl

@[simp] lemma book_inertia (S) :
    (X.book S).T .inertia = GeneralLinearGroup.map (algebraMap ℚ ℂ) S := rfl

end

variable {X Y} {S : GL m ℚ} {T : GL n ℚ}

/-! ## Homs and invariant subspaces -/

public section

lemma book_isHom {b : Matrix n m ℚ} :
    (X.book S).IsHom (Y.book T) (b.map (algebraMap ℚ ℂ)) ↔
      (∃ f : X.Map Y, f.β = b) ∧ T.val * b = b * S.val := by
  rw [RSys.isHom_top_iff]
  have e := Subsingleton.elim (algebraMap ℚ ℂ) ((stdEmb p).comp (algebraMap ℚ ℚ_[p]))
  constructor
  · rintro ⟨hr, hc⟩
    refine ⟨⟨{ β := b, ar := ?_, morph := fun x =>
      MHS.isHom_iff.mpr ⟨hr, fun t => hc (.hodge x t)⟩ }, rfl⟩, ?_⟩
    · intro x y r
      specialize hc (.ar x y r)
      rw [e] at hc
      refine Matrix.map_injective (stdEmb p).injective ?_
      simp only [Matrix.map_mul]
      exact hc.symm
    · refine Matrix.map_injective (algebraMap ℚ ℂ).injective ?_
      simp only [Matrix.map_mul]
      exact (hc .inertia).symm
  · rintro ⟨⟨f, rfl⟩, h⟩
    refine ⟨(f.morph H.zero).rat, ?_⟩
    rintro (⟨x, t⟩ | ⟨x, y, r⟩ | _)
    · exact (f.morph x).comm t
    · rw [e]
      exact msq_map (stdEmb p) (f.ar x y r).symm
    · exact msq_map _ h.symm

lemma book_isHom_one {b : Matrix n m ℚ} :
    (X.book 1).IsHom (Y.book 1) (b.map (algebraMap ℚ ℂ)) ↔ ∃ f : X.Map Y, f.β = b := by
  simp [book_isHom]

lemma Map.book (f : X.Map Y) :
    (X.book 1).IsHom (Y.book 1) (f.β.map (algebraMap ℚ ℂ)) :=
  book_isHom_one.mpr ⟨f, rfl⟩

lemma book_isSub {N : Submodule ℂ (m → ℂ)} :
    (X.book S).IsSub N ↔ X.IsSub N ∧ MatStable (S.val.map (algebraMap ℚ ℂ)) N := by
  rw [RSys.isSub_top_iff]
  constructor
  · rintro ⟨hr, hc⟩
    exact ⟨⟨fun x => MHS.isSub_iff.mpr ⟨hr, fun t => hc (.hodge x t)⟩,
      fun x y r => hc (.ar x y r)⟩, hc .inertia⟩
  · rintro ⟨hs, h⟩
    refine ⟨(hs.fiber H.zero).defined, ?_⟩
    rintro (⟨x, t⟩ | ⟨x, y, r⟩ | _)
    · exact (hs.fiber x).stable t
    · exact hs.stable x y r
    · exact h

lemma book_isSub_one {N : Submodule ℂ (m → ℂ)} : (X.book 1).IsSub N ↔ X.IsSub N := by
  rw [book_isSub, and_iff_left_iff_imp]
  intro _
  rw [Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
  exact fun v hv => by rwa [one_mulVec]

lemma Map.range (f : X.Map Y) :
    Y.IsSub (f.β.map (algebraMap ℚ ℂ)).mulVecLin.range :=
  book_isSub_one.mp f.book.range

lemma Map.ker (f : X.Map Y) :
    X.IsSub (f.β.map (algebraMap ℚ ℂ)).mulVecLin.ker :=
  book_isSub_one.mp f.book.ker

lemma IsSub.shift {N : Submodule ℂ (m → ℂ)} (h : X.IsSub N) (x y e) :
    MatStable ((X.shift x y e).val.map (algebraMap ℚ ℂ)) N := by
  have a := h.stable x y (H.dock e)
  rw [X.tr_dock] at a
  rw [Subsingleton.elim (algebraMap ℚ ℂ) ((stdEmb p).comp (algebraMap ℚ ℚ_[p]))]
  exact a

end

/-! ## Lifting subobjects -/

-- Adaptation, cf. Gift.
private lemma cont_through {D : Type*} [TopologicalSpace D] {F : D → GL n ℚ_[p]}
    {i : Matrix n m ℚ_[p]} {f : D → GL m ℚ_[p]}
    (hc : Continuous F) (hi : Injective i.mulVec)
    (h : ∀ d, i * (f d).val = (F d).val * i) : Continuous f := by
  obtain ⟨j, hj⟩ := minj_iff_leftInverse.mp hi
  rw [Units.continuous_iff]
  refine ⟨(continuous_const (y := j) |>.matrix_mul
    ((Units.continuous_val.comp hc).matrix_mul (continuous_const (y := i)))).congr ?_,
    (continuous_const (y := j) |>.matrix_mul
      ((Units.continuous_coe_inv.comp hc).matrix_mul (continuous_const (y := i)))).congr ?_⟩
  · intro d
    dsimp
    rw [← h, ← Matrix.mul_assoc, hj, Matrix.one_mul]
  · intro d
    dsimp
    rw [← msq_inv (h d), ← Matrix.mul_assoc, hj, Matrix.one_mul]

private lemma restricts {K : Type} [Field K] (τ : K →+* ℂ)
    {b : Matrix n m K} (hb : Injective b.mulVec) (g : GL n K)
    (h : MatStable (g.val.map τ) (b.map τ).mulVecLin.range) :
    ∃ f : GL m K, b * f.val = g.val * b := by
  rw [← vecSpan_range, matStable_vecSpan_iff] at h
  exact h.lift_gl hb

private lemma rod_sub {i : Matrix n m ℚ}
    (h : Y.IsSub (i.map (algebraMap ℚ ℂ)).mulVecLin.range)
    (hi : Injective i.mulVec) :
    ∃ R : ArithmeticSystem p H m, (∀ x y r,
      (Y.tr x y r).val * i.map (algebraMap ℚ ℚ_[p]) =
        i.map (algebraMap ℚ ℚ_[p]) * (R.tr x y r).val) ∧
      (∀ x y e, i * (R.shift x y e).val = (Y.shift x y e).val * i) := by
  choose s hs using fun x y e => restricts _ hi _ (h.shift x y e)
  have hin := (i.injective_mulVec_map_iff (algebraMap ℚ ℚ_[p])).mpr hi
  rw [Subsingleton.elim (algebraMap ℚ ℂ) ((stdEmb p).comp (algebraMap ℚ ℚ_[p]))] at h
  choose t ht using fun x y r =>
    restricts (stdEmb p) hin (Y.tr x y r) (h.stable x y r)
  exact ⟨{
    tr := t
    shift := s
    continuous_tr x y := cont_through (Y.continuous_tr x y) hin (ht x y)
    tr_trans x y z r r' := by
      refine Units.ext (mat_cancel_left hin ?_)
      rw [ht, Y.tr_trans]
      exact (msq_mul (ht y z r') (ht x y r)).symm
    tr_sail x y γ := by
      refine Units.ext (mat_cancel_left hin ?_)
      rw [ht, Y.tr_sail, Units.val_one, Units.val_one, Matrix.one_mul, Matrix.mul_one]
    tr_dock x y e := by
      refine Units.ext (mat_cancel_left hin ?_)
      rw [ht, Y.tr_dock]
      exact (msq_map _ (hs x y e)).symm
  }, fun x y r => (ht x y r).symm, hs⟩

public section

lemma IsSub.lift_mono {i : Matrix n m ℚ}
    (h : Y.IsSub (i.map (algebraMap ℚ ℂ)).mulVecLin.range) (hi : Injective i.mulVec) :
    ∃ (X : HodgeSystem p H m) (f : X.Map Y), f.β = i := by
  obtain ⟨R, har, hs⟩ := rod_sub h hi
  have rat : IsRationalPoint ℚ (i.map (algebraMap ℚ ℂ)) :=
    isRationalPoint_matrix_iff_range.mpr ⟨i, rfl⟩
  have hin := (i.injective_mulVec_map_iff (algebraMap ℚ ℂ)).mpr hi
  have hg x := MHS.comap_isHom rat hin (h.fiber x)
  exact ⟨{
    toArithmeticSystem := R
    fiber x := (Y.fiber x).comap rat hin (h.fiber x)
    weight x y := by
      funext j
      rw [MHS.comap_W, MHS.comap_W, Y.weight x y]
    morph x y e := MHS.isHom_iff.mpr
      ⟨isRationalPoint_matrix_iff_range.mpr ⟨_, rfl⟩, fun t => by
        apply msq_cancel_left ((hg y).comm t) hin
        rw [msq_map _ (hs x y e)]
        exact msq_comp ((Y.morph x y e).comm t) ((hg x).comm t)⟩
  }, { β := i, ar := har, morph := hg }, rfl⟩

lemma IsSub.exists_mono {N : Submodule ℂ (n → ℂ)} (h : Y.IsSub N) :
    ∃ (u : FI) (X : HodgeSystem p H u) (f : X.Map Y),
      f.Mono ∧ (f.β.map (algebraMap ℚ ℂ)).mulVecLin.range = N := by
  obtain ⟨u, _, _, h₀, hin, rfl⟩ := (book_isSub_one.mpr h).exists_mono
  obtain ⟨i, rfl⟩ := isRationalPoint_matrix_iff_range.mp h₀.rat
  have hi := (i.injective_mulVec_map_iff _).mp hin
  obtain ⟨X, f, rfl⟩ := h.lift_mono hi
  exact ⟨u, X, f, hi, rfl⟩

/-- A subobject in RSys of a HodgeSystem with distinguished operator is again of
that form (ignoring irrelevant `P`). -/
lemma book_lift_mono {W : RSys ⊤ (Page H) m} {i : Matrix n m ℂ}
    (h : W.IsHom (Y.book T) i) (hin : Injective i.mulVec) :
    ∃ (X : HodgeSystem p H m) (S : GL m ℚ), (X.book S).T = W.T := by
  obtain ⟨b, rfl⟩ := isRationalPoint_matrix_iff_range.mp h.rat
  obtain ⟨hs, ht⟩ := book_isSub.mp h.range
  have hb := (b.injective_mulVec_map_iff _).mp hin
  obtain ⟨X, f, rfl⟩ := hs.lift_mono hb
  obtain ⟨S, hS⟩ := restricts _ hb _ ht
  refine ⟨X, S, funext fun a => Units.ext (mat_cancel_left hin ?_)⟩
  rw [h.comm]
  exact (book_isHom.mpr ⟨⟨f, rfl⟩, hS.symm⟩).comm _

/-! ## Subquotients -/

variable {i : Matrix n k ℚ} {q : Matrix m k ℚ}

local notation "η" => algebraMap ℚ ℂ

lemma unwinds_iff_book :
    X.Unwinds Y T i q ↔ Injective (i.map η).mulVec ∧ Surjective (q.map η).mulVec ∧
      ∃ W : RSys ⊤ (Page H) k, W.IsHom (Y.book T) (i.map η) ∧ W.IsHom (X.book 1) (q.map η) := by
  constructor
  · rintro ⟨⟨Z, f, g, hf, hg, rfl, rfl⟩, S, hS, hq⟩
    exact ⟨(f.β.injective_mulVec_map_iff _).mpr hf, (g.β.surjective_mulVec_map_iff _).mpr hg,
      Z.book S, book_isHom.mpr ⟨⟨f, rfl⟩, hS⟩,
      book_isHom.mpr ⟨⟨g, rfl⟩, by simpa using hq.symm⟩⟩
  · rintro ⟨hin, hqs, W, hi, hq⟩
    obtain ⟨Z, S, he⟩ := book_lift_mono hi hin
    rw [RSys.isHom_top_iff, ← he, ← RSys.isHom_top_iff, book_isHom] at hi hq
    obtain ⟨⟨f, rfl⟩, hf⟩ := hi
    obtain ⟨⟨g, rfl⟩, hg⟩ := hq
    exact ⟨⟨Z, f, g, (f.β.injective_mulVec_map_iff _).mp hin,
      (g.β.surjective_mulVec_map_iff _).mp hqs, rfl, rfl⟩, S, hf, by simpa using hg.symm⟩

lemma hidden_iff_book :
    X.Hidden Y T ↔ (X.book 1).Subquotient (Y.book T) := by
  constructor
  · rintro ⟨u, i, q, h⟩
    obtain ⟨hii, hqs, W, hi, hq⟩ := unwinds_iff_book.mp h
    exact ⟨u, W, _, _, hi, hii, hq, hqs⟩
  · rintro ⟨u, W, i, q, hi, hin, hq, hqs⟩
    obtain ⟨i', rfl⟩ := isRationalPoint_matrix_iff_range.mp hi.rat
    obtain ⟨q', rfl⟩ := isRationalPoint_matrix_iff_range.mp hq.rat
    exact ⟨u, i', q', unwinds_iff_book.mpr ⟨hin, hqs, W, hi, hq⟩⟩

lemma sq_iff_book : X.SQ Y ↔ (X.book 1).Subquotient (Y.book 1) := by
  rw [← hidden_iff_book]
  exact ⟨SQ.hidden, Hidden.sq⟩

lemma SQ.refl (X : HodgeSystem p H m) : X.SQ X :=
  sq_iff_book.mpr (.refl _)

lemma SQ.trans_hidden {Z : HodgeSystem p H k} (h : X.SQ Z) (h' : Z.Hidden Y T) :
    X.Hidden Y T :=
  hidden_iff_book.mpr ((sq_iff_book.mp h).trans (hidden_iff_book.mp h'))

lemma SQ.trans {Z : HodgeSystem p H k} (h : X.SQ Z) (h' : Z.SQ Y) : X.SQ Y :=
  (h.trans_hidden h'.hidden).sq

lemma Map.Mono.hidden {f : X.Map Y} (hf : f.Mono) (h : T.val * f.β = f.β) :
    X.Hidden Y T :=
  hidden_iff_book.mpr (.of_mono (book_isHom.mpr ⟨⟨f, rfl⟩, by simpa using h⟩)
    ((f.β.injective_mulVec_map_iff _).mpr hf))

lemma Map.Mono.sq {f : X.Map Y} (hf : f.Mono) : X.SQ Y :=
  (hf.hidden (T := 1) (by simp)).sq

lemma Map.Epi.hidden {f : Y.Map X} (hf : f.Epi) (h : f.β * T.val = f.β) :
    X.Hidden Y T :=
  hidden_iff_book.mpr (.of_epi (book_isHom.mpr ⟨⟨f, rfl⟩, by simpa using h.symm⟩)
    ((f.β.surjective_mulVec_map_iff _).mpr hf))

lemma Map.Epi.sq {f : Y.Map X} (hf : f.Epi) : X.SQ Y :=
  (hf.hidden (T := 1) (by simp)).sq

/-! ## Duality and quotients -/

lemma dual_book (X : HodgeSystem p H m) (S) :
    X.dual.book (glDual S) = (X.book S).dual := by
  apply RSys.ext
  · simp
  · funext s; cases s <;> simp [map_glDual, MHS.dual_action]

lemma dual_book_one (X : HodgeSystem p H m) : X.dual.book 1 = (X.book 1).dual := by
  rw [← dual_book, map_one]

lemma Hidden.dual (h : X.Hidden Y T) : X.dual.Hidden Y.dual (glDual T) := by
  rw [hidden_iff_book, dual_book_one, dual_book, RSys.subquotient_dual_iff]
  exact hidden_iff_book.mp h

lemma SQ.dual (h : X.SQ Y) : X.dual.SQ Y.dual :=
  h.hidden.dual.sq

lemma book_lift_epi {W : RSys ⊤ (Page H) n} {b : Matrix n m ℂ}
    (h : (X.book S).IsHom W b) (hb : Surjective b.mulVec) :
    ∃ (Y : HodgeSystem p H n) (T : GL n ℚ), (Y.book T).T = W.T := by
  have hd := h.dual
  rw [← dual_book] at hd
  obtain ⟨Y, T, he⟩ := book_lift_mono hd (minj_transpose.mpr hb)
  exact ⟨Y.dual, glDual T, funext fun a => by
    rw [dual_book, RSys.dual_T, he, RSys.dual_T, glDual_glDual]⟩

lemma IsSub.lift_epi {b : Matrix n m ℚ}
    (h : X.IsSub (b.map η).mulVecLin.ker) (hb : Surjective b.mulVec) :
    ∃ (Y : HodgeSystem p H n) (f : X.Map Y), f.β = b := by
  have hs := (b.surjective_mulVec_map_iff η).mpr hb
  obtain ⟨W, hw⟩ := (book_isSub_one.mpr h).exists_codomain
    (isRationalPoint_matrix_iff_range.mpr ⟨_, rfl⟩) hs
  obtain ⟨Y, T, he⟩ := book_lift_epi hw hs
  rw [RSys.isHom_top_iff, ← he, ← RSys.isHom_top_iff, book_isHom] at hw
  exact ⟨Y, hw.1⟩

lemma IsSub.exists_epi {N : Submodule ℂ (m → ℂ)} (h : X.IsSub N) :
    ∃ (u : FI) (Y : HodgeSystem p H u) (f : X.Map Y),
      f.Epi ∧ (f.β.map η).mulVecLin.ker = N := by
  obtain ⟨u, _, _, h₀, hs, rfl⟩ := (book_isSub_one.mpr h).exists_epi
  obtain ⟨b, rfl⟩ := isRationalPoint_matrix_iff_range.mp h₀.rat
  have hb := (b.surjective_mulVec_map_iff _).mp hs
  obtain ⟨Y, f, rfl⟩ := h.lift_epi hb
  exact ⟨u, Y, f, hb, rfl⟩

/-! ## Sums and tensors -/

variable {m' n' : Type} [DecidableEq m'] [Fintype m'] [DecidableEq n'] [Fintype n']
  {X' : HodgeSystem p H m'} {Y' : HodgeSystem p H n'} {T' : GL n' ℚ}

lemma sum_book (X : HodgeSystem p H m) (Y : HodgeSystem p H n) (S T) :
    (X.sum Y).book (glSum (S, T)) = (X.book S).sum (Y.book T) := by
  apply RSys.ext
  · simp [Prod.mk_one_one]
  · funext s; cases s <;> simp [map_glSum, MHS.sum_action]

lemma sum_book_one (X : HodgeSystem p H m) (Y : HodgeSystem p H n) :
    (X.sum Y).book 1 = (X.book 1).sum (Y.book 1) := by
  rw [← sum_book, Prod.mk_one_one, map_one]

lemma Hidden.sum (h : X.Hidden Y T) (h' : X'.Hidden Y' T') :
    (X.sum X').Hidden (Y.sum Y') (glSum (T, T')) := by
  rw [hidden_iff_book, sum_book_one, sum_book]
  exact (hidden_iff_book.mp h).sum (hidden_iff_book.mp h')

lemma SQ.sum (h : X.SQ Y) (h' : X'.SQ Y') : (X.sum X').SQ (Y.sum Y') :=
  (h.hidden.sum h'.hidden).sq

lemma tensor_book (X : HodgeSystem p H m) (Y : HodgeSystem p H n) (S T) :
    (X.tensor Y).book (glTens (S, T)) = (X.book S).tens (Y.book T) := by
  apply RSys.ext
  · simp [Prod.mk_one_one]
  · funext s; cases s <;> simp [map_glTens, MHS.tens_action]

lemma tensor_book_one (X : HodgeSystem p H m) (Y : HodgeSystem p H n) :
    (X.tensor Y).book 1 = (X.book 1).tens (Y.book 1) := by
  rw [← tensor_book, Prod.mk_one_one, map_one]

lemma Hidden.tensor (h : X.Hidden Y T) (h' : X'.Hidden Y' T') :
    (X.tensor X').Hidden (Y.tensor Y') (glTens (T, T')) := by
  rw [hidden_iff_book, tensor_book_one, tensor_book]
  exact (hidden_iff_book.mp h).tens (hidden_iff_book.mp h')

lemma SQ.tensor (h : X.SQ Y) (h' : X'.SQ Y') : (X.tensor X').SQ (Y.tensor Y') :=
  (h.hidden.tensor h'.hidden).sq

open scoped Kronecker

variable {k' : Type} [DecidableEq k'] [Fintype k'] {i' : Matrix n' k' ℚ} {q' : Matrix m' k' ℚ}

lemma Unwinds.tensor (h : X.Unwinds Y T i q) (h' : X'.Unwinds Y' T' i' q') :
    (X.tensor X').Unwinds (Y.tensor Y') (glTens (T, T')) (i ⊗ₖ i') (q ⊗ₖ q') := by
  obtain ⟨hin, hqs, W, hi, hq⟩ := unwinds_iff_book.mp h
  obtain ⟨hin', hqs', W', hi', hq'⟩ := unwinds_iff_book.mp h'
  have e {a b : Type} (u : Matrix a k ℚ) (v : Matrix b k' ℚ) :
      (u ⊗ₖ v).map η = u.map η ⊗ₖ v.map η := by
    ext; exact (η).map_mul _ _
  rw [unwinds_iff_book, tensor_book, tensor_book_one, e, e]
  exact ⟨minj_kronecker hin hin', msurj_kronecker hqs hqs', W.tens W', hi.tens hi', hq.tens hq'⟩

lemma Extract.tensor (h : X.Extract Y i q) (h' : X'.Extract Y' i' q') :
    (X.tensor X').Extract (Y.tensor Y') (i ⊗ₖ i') (q ⊗ₖ q') :=
  (h.unwinds.tensor h'.unwinds).extract

/-! ## Relations -/

lemma map_iff_graph (b : Matrix n m ℚ) :
    (∃ f : X.Map Y, f.β = b) ↔
      (X.sum Y).IsSub (fromRows (1 : Matrix m m ℂ) (b.map η)).mulVecLin.range := by
  rw [← book_isHom_one, RSys.isHom_iff_graph, ← sum_book_one, book_isSub_one]

lemma unwinds_iff_relation :
    X.Unwinds Y T i q ↔ Injective (i.map η).mulVec ∧ Surjective (q.map η).mulVec ∧
      let N := (fromRows (i.map η) (q.map η)).mulVecLin.range
      (Y.sum X).IsSub N ∧ MatStable ((glSum (T, 1)).val.map η) N := by
  rw [unwinds_iff_book]
  refine and_congr_right fun hi => and_congr_right fun _ => ?_
  rw [RSys.exists_homs_iff, ← sum_book, book_isSub, and_iff_right, and_iff_right]
  · exact isRationalPoint_matrix_iff_range.mpr ⟨_, rfl⟩
  · exact isRationalPoint_matrix_iff_range.mpr ⟨_, rfl⟩
  · exact minj_of_mul (A := matFst n m ℂ) (by rwa [matFst_mul_rows])

lemma extract_iff_relation :
    X.Extract Y i q ↔ Injective (i.map η).mulVec ∧ Surjective (q.map η).mulVec ∧
      (Y.sum X).IsSub (fromRows (i.map η) (q.map η)).mulVecLin.range := by
  rw [show X.Extract Y i q ↔ X.Unwinds Y 1 i q from ⟨Extract.unwinds, Unwinds.extract⟩,
    unwinds_iff_relation]
  dsimp only
  rw [Prod.mk_one_one, map_one, ← book_isSub, book_isSub_one]

lemma sq_iff_relation :
    X.SQ Y ↔ ∃ N, (Y.sum X).IsSub N ∧ Set.InjOn (matFst n m ℂ).mulVec (N : Set _) ∧
      N.map (matSnd n m ℂ).mulVecLin = ⊤ := by
  simp only [sq_iff_book, RSys.subquotient_iff_relation, ← sum_book_one, book_isSub_one]

end

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.HodgeSystem
