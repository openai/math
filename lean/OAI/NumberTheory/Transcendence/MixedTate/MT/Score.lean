module

public import OAI.NumberTheory.Transcendence.MixedTate.MT.Scene
public import OAI.NumberTheory.Transcendence.MixedTate.MT.Sheet
public import OAI.NumberTheory.Transcendence.MixedTate.MT.Glyph

/-! # Scores: scores assemble realization and Tate data

We realize the category into Folios, families of systems across embeddings.
Tates are the expected lines; exactness for triangles of filtered objects
is part of the data. We show that one can always find aligned frames.
As a result we get a `Good` sheet (the framed fiber formalism) for use
in the saturation argument.

The other main theorem here is the upgrade: to fully faithfully realize and
lift subobjects it suffices to lift maps from Tate lines.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.MT

open CategoryTheory Category Limits ZeroObject Matrix Groups
open Function (Injective Surjective Bijective)


/-- A Tate scene with realization. -/
structure Score (k : Type) [Field k] extends Scene where
  s : k →+* ℂ
  R : C ⥤ Folio k
  [additive : R.Additive]
  standard (a : ℕ) : (Glyph.tate k a).obj ≅ R.obj (T a)
  seq {X Y Z : C} {i : X ⟶ Y} {p : Y ⟶ Z} :
    Heart T X → Heart T Z → TPair i p → Folio.Short (R.map i) (R.map p)
  fresh {X : C} : Heart T X → (R.obj X).Fresh
  twist {X : C} : Heart T X →
    Nonempty ((R.obj X).tens (Glyph.tate k 1).obj ≅ R.obj (tw.obj X))

namespace Score

attribute [instance] additive

variable {k : Type} [Field k]
variable (A : Score k) {X Y Z : A.C}

abbrev n (X : A.C) := (A.R.obj X).n

abbrev sys (X : A.C) : HSys (A.n X) := (A.R.obj X).sys A.s
def b (f : X ⟶ Y) : Matrix (A.n Y) (A.n X) ℂ := (A.R.map f).b A.s

theorem b_hom (f : X ⟶ Y) : (A.sys X).IsHom (A.sys Y) (A.b f) :=
  (A.R.map f).ok.mor _

theorem b_id (X : A.C) : A.b (𝟙 X) = 1 := by simp [b]
theorem b_comp (f : X ⟶ Y) (g : Y ⟶ Z) : A.b (f ≫ g) = A.b g * A.b f := by simp [b]
theorem b_zero : A.b (0 : X ⟶ Y) = 0 := by simp [b]
theorem b_add (f g : X ⟶ Y) : A.b (f+g) = A.b f + A.b g := by simp [b]

def bAdd (X Y : A.C) : (X ⟶ Y) →+ Matrix (A.n Y) (A.n X) ℂ :=
  ⟨⟨A.b, A.b_zero⟩, A.b_add⟩

theorem b_sub (f g : X ⟶ Y) : A.b (f-g) = A.b f - A.b g := map_sub (A.bAdd ..) ..

theorem b_smul (q : ℚ) (f : X ⟶ Y) : A.b (q • f) = q • A.b f :=
  (A.bAdd ..).toRatLinearMap.map_smul q f

theorem b_iso (f : X ⟶ Y) [IsIso f] : Bijective (A.b f).mulVec := Folio.bij ..

theorem b_ses {i : X ⟶ Y} {p : Y ⟶ Z} (x : A.heart X) (z : A.heart Z)
    (t : TPair i p) : SES (A.b i) (A.b p) := A.seq x z t _

theorem sys_iso (e : X ≅ Y) : (A.sys X).Isomorphic (A.sys Y) :=
  Folio.iso (A.R.mapIso e) _

theorem sys_line (a : ℕ) : ((TMatrix.tate a).toSys).Isomorphic (A.sys (A.T a)) :=
  Folio.iso (A.standard a) _

def size (X : A.C) : ℕ := Fintype.card (A.n X)

theorem size_line (a : ℕ) : A.size (A.T a) = 1 := by
  rw [size, ← (A.sys_line a).card_eq, Fintype.card_unit]

theorem size_eq (x : A.heart X) (z : A.heart Z) (t : TVert X Y Z) :
    A.size Y = A.size X + A.size Z := by
  obtain ⟨_, _, p⟩ := t
  exact (A.b_ses x z p).card

theorem empty (x : IsZero X) : IsEmpty (A.n X) := by
  have h := A.b_id X
  rw [x.eq_of_src (𝟙 _) 0, A.b_zero] at h
  exact ⟨fun i => (zero_ne_one (α := ℂ)) (by simpa using congrArg (· i i) h)⟩

theorem sum_iso (x : A.heart X) (y : A.heart Y) {U V : Folio k}
    (e : U ≅ A.R.obj X) (d : V ≅ A.R.obj Y) :
    Nonempty (U.sum V ≅ A.R.obj (X ⊞ Y)) := by
  have := ((A.seq x y (tsumPair ..)).iso e d).split (j := d.hom ≫ A.R.map biprod.inr) (by
    rw [assoc, ← reassoc_of% A.R.map_comp, biprod.inr_snd, A.R.map_id, id_comp, d.hom_inv_id])
  exact ⟨asIso (Folio.cols (e.hom ≫ A.R.map biprod.inl) (d.hom ≫ A.R.map biprod.inr))⟩

theorem sys_sum (x : A.heart X) (y : A.heart Y) :
    ((A.sys X).sum (A.sys Y)).Isomorphic (A.sys (X ⊞ Y)) :=
  Folio.iso (A.sum_iso x y (Iso.refl _) (Iso.refl _)).some _

/-! ## Alignment -/

theorem aligned_pure (h : A.Basic) (a : ℕ) (x : Filt A.T (·=a) X) :
    ∃ G : Glyph k, Nonempty (G.obj ≅ A.R.obj X) ∧ ∀ j, G.deg j = a := by
  induction x with
  | zero z =>
    have := A.empty z
    exact ⟨.void k, @Folio.empty_iso _ _ _ _ (inferInstanceAs (IsEmpty Empty)) this, fun j => nomatch j⟩
  | line i e => exact ⟨.tate k _, ⟨A.standard i⟩, fun _ => congrArg _ e⟩
  | ext t x y px py =>
    obtain ⟨G, ⟨e⟩, d⟩ := px
    obtain ⟨H, ⟨f⟩, g⟩ := py
    obtain ⟨i⟩ := t.iso_split (y.vanish_shift x _ (by rintro _ rfl _ rfl; exact h.ordered _ _ le_rfl))
    refine ⟨G.sum H, ?_, Sum.rec d g⟩
    rw [Glyph.sum_obj]
    exact ⟨(A.sum_iso x.heart y.heart e f).some ≪≫ A.R.mapIso i.symm⟩

variable [CharZero k] [Algebra.IsAlgebraic ℚ k]

theorem aligned_slice (h : A.Basic) (a n : ℕ)
    (x : Filt A.T (fun i => a ≤ i ∧ i < a+n) X) :
    ∃ G : Glyph k, Nonempty (G.obj ≅ A.R.obj X) ∧ ∀ j, a ≤ G.deg j := by
  induction n generalizing a X with
  | zero =>
    obtain ⟨G, e, d⟩ := A.aligned_pure h a (x.mono (by intros; omega))
    exact ⟨G, e, fun j => (d j).ge⟩
  | succ n ih =>
    obtain ⟨Y, Z, ⟨i, p, t⟩, y, z⟩ := x.sort_of_vanish
      (L := fun i => a+1 ≤ i ∧ i < a+1+n) (H := (·=a))
      (by intros; omega) (fun _ _ _ _ => h.ordered _ _ (by omega))
    obtain ⟨G, ⟨e⟩, d⟩ := ih (a+1) y
    obtain ⟨H, ⟨f⟩, g⟩ := A.aligned_pure h a z
    exact Glyph.extension G H ((A.seq y.heart z.heart t).iso e f)
      (A.fresh x.heart) a (fun j => by have := d j; omega) g

theorem aligned (h : A.Basic) (x : A.heart X) :
    ∃ G : Glyph k, Nonempty (G.obj ≅ A.R.obj X) := by
  obtain ⟨n, y⟩ : ∃ n, Filt A.T (·<n) X := by
    induction x with
    | zero z => exact ⟨0, .zero z⟩
    | line i _ => exact ⟨_, .line i (Nat.lt_succ_self i)⟩
    | ext t _ _ ih kh =>
      obtain ⟨n, x⟩ := ih
      obtain ⟨m, y⟩ := kh
      exact ⟨max n m, .ext t (x.mono (by intros; omega)) (y.mono (by intros; omega))⟩
  obtain ⟨G, e, _⟩ := A.aligned_slice h 0 n (y.mono (by intros; omega))
  exact ⟨G, e⟩

/-- Score assumptions for the Sheet. -/
class Clear (A : Score k) : Prop where
  base : A.Basic
  schur : LineHom A.T

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
theorem clear_of_upper {r : ℕ} (h : A.Upper r) : A.Clear :=
  ⟨h.toBasic, fun a b f z => (h.simple a b f).resolve_left z⟩

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
theorem clear_of_range (b : A.Basic) (r : OneRange A.T) : A.Clear :=
  ⟨b, fun a c f z => (r.simple a c f).resolve_left z⟩

variable [A.Clear]

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
theorem base : A.Basic := Clear.base
omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
theorem schur : LineHom A.T := Clear.schur

/-- A heart object with a choice of alignment. -/
structure Part where
  host : A.C
  ok : A.heart host
  glyph : Glyph k
  via : glyph.obj ≅ A.R.obj host

/-- The sheet of aligned objects with de Rham fibre matrices. -/
@[implicit_reducible] def sheet : Sheet A.C where
  Obj := A.Part
  base := Part.host
  shape x := x.glyph.n
  degree x := x.glyph.deg
  line a := ⟨A.T a, .line a trivial, .tate k a, A.standard a⟩
  matrix x y f := (x.via.hom ≫ A.R.map f ≫ y.via.inv).d A.s

end Score

namespace Sheet.Obj

variable {k : Type} [Field k] {A : Score k}
variable (X : A.sheet.Obj)

abbrev glyph : Glyph k := Score.Part.glyph X
abbrev via : X.glyph.obj ≅ A.R.obj X.obj := Score.Part.via X
abbrev tm (s : k →+* ℂ) : TMatrix X.ι := X.glyph.tm s

theorem tm_deg (s) : (X.tm s).deg = X.d := X.glyph.agrees s

end Sheet.Obj

namespace Score
open Sheet

variable {k : Type} [Field k] {A : Score k}
variable {x y z : A.sheet.Obj}

abbrev sign (f : x.hom y) : x.glyph.obj ⟶ y.glyph.obj :=
  x.via.hom ≫ A.R.map f ≫ y.via.inv

theorem mat_eq (f : x.hom y) : mat f = (sign f).d A.s := rfl

variable [CharZero k] [Algebra.IsAlgebraic ℚ k]

theorem mat_at (f : x.hom y) (s) : mat f = (sign f).d s :=
  Glyph.constant _ _ _

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
theorem sign_ses {f : x.hom y} {g : y.hom z} (t : TPair f g) (s) :
    SES ((sign f).b s) ((sign g).b s) := by
  have h := (A.seq (Part.ok x) (Part.ok z) t).iso x.via z.via s
  apply h.iso (Folio.bij y.via.inv s)
  · rw [← Folio.b_comp, assoc]
  · rw [← Folio.b_comp, sign, Iso.inv_hom_id_assoc]

instance [A.Clear] : A.sheet.Good where
  heart x := Part.ok x
  cover X h := by
    obtain ⟨G, ⟨e⟩⟩ := A.aligned A.base h
    exact ⟨⟨X, h, G, e⟩, rfl⟩
  id x := by simp [mat_eq, sign]
  comp f g := by rw [mat_eq, mat_eq, mat_eq, ← Folio.d_comp]; simp only [sign, Functor.map_comp,
    assoc, Iso.inv_hom_id_assoc]
  add f g := by simp [mat_eq, sign]
  rat f := Glyph.rat (sign f) A.s
  graded f := Glyph.graded (sign f) A.s
  seq {x y z} _ _ t := by
    have e := (sign_ses t A.s).dR (x.glyph.obj.sys A.s) (y.glyph.obj.sys A.s) (z.glyph.obj.sys A.s)
    exact ⟨e.mono, e.epi, e.exact⟩
  one_dim _ := Fintype.card_unit
  one_d _ _ := rfl
  schur := A.schur
  ordered := A.base.ordered

/-! ## Exactness reflection -/

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
theorem act_mono (f : x.hom y) : Injective (act f) ↔ Injective (A.b f).mulVec := by
  change Injective (mat f).mulVec ↔ _
  rw [mat_eq, Folio.Map.d, RSys.minj_dR, sign, Folio.b_comp, Folio.b_comp,
    minj_mul_iff_left (Folio.bij ..), minj_mul_iff_right (Folio.bij ..).1]
  rfl

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
theorem act_epi (f : x.hom y) : Surjective (act f) ↔ Surjective (A.b f).mulVec := by
  change Surjective (mat f).mulVec ↔ _
  rw [mat_eq, Folio.Map.d, RSys.msurj_dR, sign, Folio.b_comp, Folio.b_comp,
    msurj_mul_iff_left (Folio.bij ..).2, msurj_mul_iff_right (Folio.bij ..)]
  rfl

variable (A) [A.Clear] {X Y Z : A.C}

theorem cover (h : A.heart X) : ∃ x : A.sheet.Obj, x.obj = X := Good.cover X h

theorem faithful (x : A.heart X) (y : A.heart Y) {f g : X ⟶ Y} (h : A.b f = A.b g) : f = g := by
  obtain ⟨_, rfl⟩ := A.cover x
  obtain ⟨_, rfl⟩ := A.cover y
  have e := Folio.b_ext h
  apply act_injective
  rw [act, act, mat_eq, mat_eq, sign, sign, e]

theorem reflects (x : A.heart X) (y : A.heart Y) {f : X ⟶ Y} (h : Bijective (A.b f).mulVec) :
    IsIso f := by
  obtain ⟨_, rfl⟩ := A.cover x
  obtain ⟨_, rfl⟩ := A.cover y
  exact iso_of_bijective f ⟨(act_mono f).mpr h.1, (act_epi f).mpr h.2⟩

theorem mono_pair (x : A.heart X) (y : A.heart Y) {i : X ⟶ Y}
    (h : Injective (A.b i).mulVec) : ∃ Z, ∃ p : Y ⟶ Z, A.heart Z ∧ TPair i p := by
  obtain ⟨_, rfl⟩ := A.cover x
  obtain ⟨_, rfl⟩ := A.cover y
  obtain ⟨z, p, t⟩ := Sheet.cokernel i ((act_mono i).mpr h)
  exact ⟨_, p, z.heart, t⟩

private theorem epi_same {a b c : Type} [Fintype a] [Fintype b] [Fintype c]
    {p : Matrix b a ℂ} {m : Matrix c b ℂ}
    (e : Surjective p.mulVec) (e' : Surjective (m*p).mulVec)
    (k : (m*p).mulVecLin.ker = p.mulVecLin.ker) : Bijective m.mulVec := by
  classical
  obtain ⟨f, t⟩ := mat_ker_desc e' k.le
  exact ⟨minj_of_leftInverse (C := f) (mat_cancel_right e
    (by rw [Matrix.mul_assoc, t, Matrix.one_mul])), msurj_of_mul e'⟩

theorem pair_of_ses (x : A.heart X) (y : A.heart Y) (z : A.heart Z)
    {i : X ⟶ Y} {p : Y ⟶ Z} (s : SES (A.b i) (A.b p)) : TPair i p := by
  obtain ⟨W, q, w, t⟩ := A.mono_pair x y s.mono
  obtain ⟨f, rfl⟩ := t.desc (u := p) (A.faithful x z (by rw [b_comp, s.zero, b_zero]))
  rw [A.b_comp] at s
  have r := A.b_ses x w t
  have := A.reflects w z (epi_same r.epi s.epi (s.ker.trans r.ker.symm))
  exact t.transport (Iso.refl _) (Iso.refl _) (asIso f) (by simp) (by simp)

/-! ## Fullness criterion -/

/-- Test only maps from Tate objects. -/
def Test : Prop :=
  ∀ ⦃X : A.C⦄, A.heart X → ∀ a f, (A.sys (A.T a)).IsHom (A.sys X) f → ∃ g, A.b g = f

/-- Full realization on the heart to systems at `s`. -/
def Full : Prop :=
  ∀ ⦃X Y : A.C⦄, A.heart X → A.heart Y →
    ∀ f, (A.sys X).IsHom (A.sys Y) f → ∃ g, A.b g = f

/-- Ability to lift subobjects to triangles. -/
def Sub : Prop :=
  ∀ ⦃Y : A.C⦄, A.heart Y → ∀ U, (A.sys Y).IsSub U →
    ∃ X Z, ∃ (i : X ⟶ Y) (p : Y ⟶ Z),
      A.heart X ∧ A.heart Z ∧ TPair i p ∧ (A.b i).mulVecLin.range = U

variable {A}

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [A.Clear] in
theorem Full.test (h : A.Full) : A.Test := fun _ x a => h (.line a trivial) x

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [A.Clear] in
/-- Any nonzero subobject contains the image of a Tate line. -/
theorem Test.inside (h : A.Test) (x : A.heart X)
    {U} (s : (A.sys X).IsSub U) (z : U ≠ ⊥) :
    ∃ a, ∃ f : A.T a ⟶ X, Injective (A.b f).mulVec ∧ (A.b f).mulVecLin.range ≤ U := by
  induction x using Filt.topInduction with
  | zero e =>
    have := A.empty e
    obtain ⟨u, _, n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot z
    exact (n (Subsingleton.elim ..)).elim
  | step a _ t x ih =>
    obtain ⟨i, p, t⟩ := t
    have L := A.b_ses x (.line a trivial) t
    by_cases v : U.comap (A.b i).mulVecLin ≠ ⊥
    · obtain ⟨c, f, m, w⟩ := ih (s.comap (A.b_hom i)) v
      refine ⟨c, f ≫ i, ?_⟩
      rw [A.b_comp, mat_range_mul]
      exact ⟨minj_mul L.mono m, Submodule.map_le_iff_le_comap.mpr w⟩
    rw [not_ne_iff] at v
    obtain ⟨n, R, g, r, mono, rfl⟩ := s.exists_mono
    have e : Injective (A.b p * g).mulVec := by
      rw [← mat_ker_eq_bot, mat_ker_mul, L.ker]
      apply eq_bot_iff.mpr
      rintro u ⟨w, d⟩
      have hw := v.le (show w ∈ _ from ⟨u, d.symm⟩)
      change w = 0 at hw
      subst w
      rw [map_zero] at d
      exact mono (d.symm.trans (mulVec_zero g).symm)
    have pos : 0 < Fintype.card n := by
      rw [Fintype.card_pos_iff]
      by_contra! en
      obtain ⟨_, ⟨v, rfl⟩, vn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot z
      exact vn (by rw [Subsingleton.elim v 0, map_zero])
    have onto : Surjective (A.b p * g).mulVec := (surjective_mulVec_iff_rank _).mpr
      ((rank_le_card_height _).antisymm (by
        rw [(injective_mulVec_iff_rank _).mp e]
        exact (A.size_line a).le.trans pos))
    obtain ⟨k, m, _, km⟩ := ((A.b_hom p).comp r).exists_inverse ⟨e, onto⟩
    obtain ⟨f, t⟩ := h (.ext t.vert x (.line a trivial)) a _ (r.comp m)
    refine ⟨a, f, ?_⟩
    rw [t]
    exact ⟨minj_mul mono (minj_of_leftInverse km), mat_range_mul_le ..⟩

/-- Lift by extracting a Tate subobject then passing to the quotient. -/
theorem Test.sub (h : A.Test) : A.Sub := by
  intro Y y U u
  induction l : A.size Y using Nat.strong_induction_on generalizing Y with
  | h n ih =>
    by_cases b : U = ⊥
    · refine ⟨0, Y, 0, 𝟙 Y, .zero (isZero_zero _), y, .of_iso_g (isZero_zero _) inferInstance, ?_⟩
      rw [b, A.b_zero]; simp
    obtain ⟨a, f, m, w⟩ := h.inside y u b
    have x : A.heart (A.T a) := .line a trivial
    obtain ⟨B, p, t, r⟩ := A.mono_pair x y m
    have lt : A.size B < n := by
      rw [← l, A.size_eq x t r.vert, A.size_line]
      omega
    obtain ⟨K, Z, i, q, k, z, e, d⟩ := ih _ lt t _ (u.map (A.b_hom p)) rfl
    obtain ⟨X, j, s, jx⟩ : HasKernelIn A.T (p ≫ q) :=
      .comp ⟨_, _, r, x⟩ ⟨_, _, e, k⟩
    refine ⟨X, Z, j, _, jx, z, s, ?_⟩
    rw [← (A.b_ses jx z s).ker, A.b_comp, mat_ker_mul, (A.b_ses k z e).ker, d]
    exact Submodule.comap_map_eq_self (by rw [(A.b_ses x t r).ker]; exact w)

/-- Graph trick. To lift f, take f ⊕ id with common target, then lift its
kernel. The quotient identifies with the target via the second summand. -/
theorem Sub.full (h : A.Sub) : A.Full := by
  intro X Y x y f s
  let fst : X ⊞ Y ⟶ X := biprod.fst
  let snd : X ⊞ Y ⟶ Y := biprod.snd
  let L : X ⟶ X ⊞ Y := biprod.inl
  let R : Y ⟶ X ⊞ Y := biprod.inr
  let g := f * A.b fst + A.b snd
  have r : g * A.b R = 1 := by
    unfold g
    rw [Matrix.add_mul, Matrix.mul_assoc, ← b_comp, ← b_comp]
    simp [R, fst, snd, A.b_id, A.b_zero]
  have l : g * A.b L = f := by
    unfold g
    rw [Matrix.add_mul, Matrix.mul_assoc, ← b_comp, ← b_comp]
    simp [L, fst, snd, A.b_id, A.b_zero]
  obtain ⟨K, Z, i, q, k, z, t, e⟩ := h (x.sum y) _ ((s.comp (A.b_hom fst)).add (A.b_hom snd)).ker
  have ses := A.b_ses k z t
  have d : (A.b q).mulVecLin.ker = g.mulVecLin.ker := ses.ker.trans e
  obtain ⟨m, mg⟩ := mat_ker_desc (msurj_of_rightInverse r) d.ge
  rw [← mg] at ses d
  have bm := epi_same (msurj_of_rightInverse r) ses.epi d
  have b : A.b (R ≫ q) = m := by rw [A.b_comp, ← mg, Matrix.mul_assoc, r, Matrix.mul_one]
  have : IsIso (R ≫ q) := A.reflects y z (by rw [b]; exact bm)
  refine ⟨(L ≫ q) ≫ inv (R ≫ q), mat_cancel_left bm.1 ?_⟩
  conv_lhs =>
    rw [← b, ← A.b_comp, assoc, IsIso.inv_hom_id, comp_id, A.b_comp, ← mg,
      Matrix.mul_assoc, l]

theorem Test.full (h : A.Test) : A.Full := h.sub.full

theorem Full.sub (h : A.Full) : A.Sub := h.test.sub

/-! ## Test criterion via all places -/

variable (A)

/-- Transport of morphisms to other embeddings. -/
def Absolute : Prop :=
  ∀ ⦃X Y : A.C⦄, A.heart X → A.heart Y → (A.R.obj X).Absolute (A.R.obj Y)

/-- Fullness from Tate lines into aligned objects on maps that already
simultaneously exist at all places. -/
def GlobalTest : Prop :=
  ∀ (a : ℕ) (x : A.sheet.Obj)
    (u : (A.sheet.line a).glyph.obj ⟶ x.glyph.obj),
    ∃ f : (A.sheet.line a).hom x, mat f = u.d A.s

theorem GlobalTest.test {A : Score k} [A.Clear]
    (h : A.GlobalTest) (ab : A.Absolute) : A.Test := by
  intro X x a v m
  obtain ⟨y, rfl⟩ := A.cover x
  let t := A.sheet.line a
  obtain ⟨u, e⟩ := Glyph.lift ((ab t.heart y.heart).iso t.via y.via)
    ((y.via.inv.ok.mor A.s).comp (m.comp (t.via.hom.ok.mor A.s)))
  obtain ⟨f, d⟩ := h a y u
  rw [mat_eq] at d
  have l := Folio.d_ext d
  rw [← l, sign, ← assoc, Folio.b_comp, Folio.b_comp] at e
  exact ⟨f, mat_cancel_right (Folio.bij t.via.hom A.s).2
    (mat_cancel_left (Folio.bij y.via.inv A.s).1 e)⟩

end Score

/-! ## Twisting -/

variable {k : Type} [Field k]

namespace Folio

abbrev plus (a : ℤ) : Folio k ⥤ Folio k where
  obj X := ⟨X.n, fun s => (X.sys s).tateTwist hTate a⟩
  map {X Y} f := ⟨f.b, fun s => (f.ok.mor s).tateTwist _ _, fun {s t σ} h => by
    dsimp only
    rw [RSys.tateTwist_dR, RSys.tateTwist_dR, f.ok.compat h]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem plus_zero (X : Folio k) : (plus 0).obj X = X :=
  congrArg (Folio.mk X.n) (funext fun _ => RSys.tateTwist_zero ..)

theorem plus_add (X : Folio k) (a b : ℤ) :
    (plus (a+b)).obj X = (plus b).obj ((plus a).obj X) :=
  congrArg (Folio.mk X.n) (funext fun _ => RSys.tateTwist_add ..)

theorem plus_iso (X : Folio k) (a : ℤ) :
    Nonempty (X.tens (Glyph.tate k a).obj ≅ (plus a).obj X) := by
  refine reindex_iso (Equiv.prodPUnit _) (fun s => ?_)
  change ((X.sys s).tens (TMatrix.tate a).toSys).reindex _ = (X.sys s).tateTwist hTate a
  rw [TMatrix.tate_toSys, RSys.tateTwist, RSys.lineTwist_eq_tens]

theorem plus_glyph (G : Glyph k) (a : ℤ) : (plus a).obj G.obj = (G.twistBy a).obj :=
  congrArg (Folio.mk G.n) (funext fun _ => (TMatrix.twist_toSys ..).symm)
end Folio

namespace Score

variable (A : Score k) {X : A.C}

theorem plus (x : A.heart X) :
    Nonempty ((Folio.plus 1).obj (A.R.obj X) ≅ A.R.obj (A.tw.obj X)) :=
  ⟨(Folio.plus_iso ..).some.symm ≪≫ (A.twist x).some⟩

theorem sys_tw (x : A.heart X) :
    ((A.sys X).tateTwist hTate 1).Isomorphic (A.sys (A.tw.obj X)) :=
  Folio.iso (A.plus x).some A.s

theorem minus (x : A.heart X) :
    Nonempty ((Folio.plus (-1)).obj (A.R.obj (A.tw.obj X)) ≅ A.R.obj X) :=
  ⟨(Folio.plus (-1)).mapIso (A.plus x).some.symm ≪≫
    eqToIso (by rw [← Folio.plus_add, add_neg_cancel, Folio.plus_zero])⟩

/-- Realizable glyph. -/
def Contains (G : Glyph k) : Prop :=
  ∃ X, A.heart X ∧ Nonempty (G.obj ≅ A.R.obj X)

theorem contains_twist (h : A.Basic) (x : A.sheet.Obj) :
    A.Contains (x.glyph.twistBy 1) :=
  ⟨_, h.heart (Part.ok x), ⟨eqToIso (Folio.plus_glyph ..).symm ≪≫
    (Folio.plus 1).mapIso x.via ≪≫ (A.plus (Part.ok x)).some⟩⟩

theorem contains_untwist [CharZero k] [Algebra.IsAlgebraic ℚ k] [A.Clear] (x : A.sheet.Obj)
    (s : Sheet.Support x (0 < ·)) : A.Contains (x.glyph.twistBy (-1)) := by
  obtain ⟨X, y, ⟨d⟩⟩ := A.base.untwist (s.filt.mono (by intros;omega))
  exact ⟨_, y, ⟨eqToIso (Folio.plus_glyph ..).symm ≪≫
    (Folio.plus (-1)).mapIso (x.via ≪≫ A.R.mapIso d.symm) ≪≫ (A.minus y).some⟩⟩

end Score
end OAI.NumberTheory.Transcendence.MixedTate.MT
