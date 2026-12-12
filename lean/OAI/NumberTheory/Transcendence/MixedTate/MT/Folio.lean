module

import OAI.NumberTheory.Transcendence.Groups.RSys.Reindex
import Mathlib.Algebra.Algebra.Hom.Rat
public import OAI.NumberTheory.Transcendence.Groups.RSys.Category
public import OAI.NumberTheory.Transcendence.Groups.RSys.Biprod
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Exhaust
public import OAI.NumberTheory.Transcendence.Groups.RSys.TateDefs

import OAI.NumberTheory.Transcendence.Fields.Automorphism

/-! # Families of systems over embeddings

For the proof over number fields: systems at each embedding with
common de Rham coordinates for morphisms. The natural intermediate
target of realization before choosing an embedding.

`Folio.Fresh`: exhaustivity and compatibility of Hodge filtrations
between embeddings. `Folio.Absolute`: morphisms transport, as in
the absolute Hodge theorem.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.MT

open CategoryTheory Groups Matrix
open Function (Injective Surjective Bijective Exact)
open scoped Kronecker

structure Folio (k : Type) [Field k] where
  n : FI
  sys : (k →+* ℂ) → HSys n

namespace Folio

variable {k : Type} [Field k] {s t : k →+* ℂ}

/-- σ carries s to t. -/
def Over (s t : k →+* ℂ) (σ : GalC) := ∀ x, σ (s x) = t x

variable (X Y Z : Folio k)

abbrev Family := (k →+* ℂ) → Matrix Y.n X.n ℂ

section
variable [CharZero k] [Algebra.IsAlgebraic ℚ k]

theorem emb_mem (s : k →+* ℂ) (x : k) : s x ∈ qbar :=
  mem_algebraicClosure_iff.mpr
    ((Algebra.IsAlgebraic.isAlgebraic x).algHom s.toRatAlgHom)

theorem over_fix {σ : GalC} (h : Fixes σ qbar) : Over s s σ :=
  fun x => h ⟨_, emb_mem s x⟩

theorem exists_over (s t : k →+* ℂ) : ∃ σ, Over s t σ := by
  let e := s.toRatAlgHom.equivFieldRange
  have : Algebra.IsAlgebraic ℚ (s.toRatAlgHom.fieldRange) := ⟨fun x => by
    obtain ⟨y, rfl⟩ := e.surjective x
    exact (Algebra.IsAlgebraic.isAlgebraic y).algHom e.toAlgHom⟩
  obtain ⟨σ, h⟩ := Fields.exists_extend (t.toRatAlgHom.comp e.symm.toAlgHom)
    (.inl (by erw [trdeg_eq_zero_iff.mpr this]; exact Cardinal.aleph0_pos))
  exact ⟨σ.toRingEquiv, fun x => (h (e x)).trans (congrArg t (e.symm_apply_apply x))⟩

end

structure Admissible (f : Family X Y) : Prop where
  mor s : (X.sys s).IsHom (Y.sys s) (f s)
  compat {s t σ} : Over s t σ →
    twist σ ((X.sys s).dR (Y.sys s) (f s)) = (X.sys t).dR (Y.sys t) (f t)

@[ext]
structure Map where
  b : Family X Y
  ok : Admissible X Y b

variable {X Y Z}

instance : Category (Folio k) where
  Hom := Map
  id _ := ⟨fun _=> 1, fun _ => RSys.isHom_id _, fun _ => by simp only [RSys.dR_one, twist_one]⟩
  comp {X Y Z} f g := ⟨fun s=> g.b s * f.b s, fun s => (g.ok.mor s).comp (f.ok.mor s),
    fun {s t _} h => by
      rw [RSys.dR_mul _ (Y.sys s), twist_matrix_mul, g.ok.compat h, f.ok.compat h,
        RSys.dR_mul _ (Y.sys t)]⟩
  id_comp _ := Map.ext (funext fun _ => Matrix.mul_one _)
  comp_id _ := Map.ext (funext fun _ => Matrix.one_mul _)
  assoc _ _ _ := Map.ext (funext fun _ => (Matrix.mul_assoc ..).symm)

theorem ext {f g : X ⟶ Y} (h : ∀s, f.b s = g.b s) : f=g := Map.ext (funext h)

@[simp] theorem b_id (X : Folio k) (s : k →+* ℂ) : (𝟙 X : X ⟶ X).b s = 1 := rfl

@[simp] theorem b_comp (f : X ⟶ Y) (g : Y ⟶ Z) (s : k →+* ℂ) :
    (f ≫ g).b s = g.b s * f.b s := rfl

abbrev Map.d (f : X ⟶ Y) (s : k →+* ℂ) := (X.sys s).dR (Y.sys s) (f.b s)

variable (X Y) in
def space : Submodule ℚ (Family X Y) where
  carrier := {f | Admissible X Y f}
  zero_mem' := ⟨fun s => RSys.isHom_zero .., fun _ => by simp only [Pi.zero_apply, RSys.dR_zero, twist_zero]⟩
  add_mem' := fun {f g} (hf : Admissible _ _ _) (hg : Admissible _ _ _) =>
    ⟨fun s => (hf.mor s).add (hg.mor s), fun h => by
      simp only [Pi.add_apply, RSys.dR_add, twist_add, hf.compat h, hg.compat h]⟩
  smul_mem' q _ (hf : Admissible _ _ _) := ⟨fun s => (hf.mor s).smul q, fun {s t σ} h => by
    simp only [Pi.smul_apply, ← algebraMap_smul ℂ q, RSys.dR_smul, twist_smul,
      hf.compat h, show twist σ (algebraMap ℚ ℂ q) = _ from Fixes.rat σ q]⟩

def em (X Y : Folio k) : (X ⟶ Y) ≃ space X Y :=
  ⟨fun f => ⟨f.b, f.ok⟩, fun x => ⟨x.1, x.2⟩, fun _=> rfl, fun _=> rfl⟩

instance : Preadditive (Folio k) where
  homGroup X Y := (em X Y).addCommGroup
  add_comp _ _ _ f g i := ext fun s => Matrix.mul_add (i.b s) (f.b s) (g.b s)
  comp_add _ _ _ f g i := ext fun s => Matrix.add_mul (g.b s) (i.b s) (f.b s)

instance : Linear ℚ (Folio k) where
  homModule X Y := AddEquiv.module ℚ ⟨em X Y, fun _ _ => rfl⟩
  smul_comp _ _ _ q f g := ext fun s => Matrix.mul_smul (g.b s) q (f.b s)
  comp_smul _ _ _ f q g := ext fun s => Matrix.smul_mul q (g.b s) (f.b s)

@[simp] theorem b_zero (s : k →+* ℂ) : (0 : X ⟶ Y).b s = 0 := rfl

@[simp] theorem b_add (f g : X ⟶ Y) (s) : (f+g).b s = f.b s + g.b s := rfl

@[simp] theorem d_id (X : Folio k) (s : k →+* ℂ) : (𝟙 X : X ⟶ X).d s = 1 :=
  RSys.dR_one _

@[simp] theorem d_comp (f : X ⟶ Y) (g : Y ⟶ Z) (s : k →+* ℂ) :
    (f ≫ g).d s = g.d s * f.d s := RSys.dR_mul ..

@[simp] theorem d_zero (s : k →+* ℂ) : (0 : X ⟶ Y).d s = 0 := RSys.dR_zero ..

@[simp] theorem d_add (f g : X ⟶ Y) (s) : (f+g).d s = f.d s + g.d s := RSys.dR_add ..

theorem isIso_iff (f : X ⟶ Y) :
    IsIso f ↔ ∀s, Bijective (f.b s).mulVec := by
  constructor
  · rintro ⟨g, l, r⟩ s
    exact ⟨minj_of_leftInverse (congrArg (fun k => k.b s) l),
      msurj_of_rightInverse (congrArg (fun k => k.b s) r)⟩
  intro h
  choose g m l r using fun s => (f.ok.mor s).exists_inverse (h s)
  have ld s : (Y.sys s).dR (X.sys s) (g s) * f.d s = 1 := by
    rw [Map.d, ← RSys.dR_mul, l, RSys.dR_one]
  refine ⟨⟨⟨g, m, ?_⟩, ext l, ext r⟩⟩
  intro s t σ ov
  refine mat_cancel_right (B := f.d t) (((X.sys t).msurj_dR _).mpr (h t).2) ?_
  rw [ld, Map.d, ← f.ok.compat ov, ← twist_matrix_mul, ld, twist_one]

theorem bij (f : X ⟶ Y) [IsIso f] (s) : Bijective (f.b s).mulVec :=
  (isIso_iff f).mp inferInstance _

theorem iso (e : X ≅ Y) (s) : (X.sys s).Isomorphic (Y.sys s) :=
  ⟨_, e.hom.ok.mor s, bij _ _⟩

theorem d_ext [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {f g : X ⟶ Y} (h : f.d s = g.d s) : f=g := by
  apply ext
  intro t
  obtain ⟨σ, o⟩ := exists_over s t
  apply (X.sys t).dR_injective (Y.sys t)
  rw [← f.ok.compat o, ← g.ok.compat o]
  exact congrArg (twist σ) h

theorem b_ext [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {f g : X ⟶ Y} (h : f.b s = g.b s) : f=g := d_ext (congrArg ((X.sys s).dR _) h)

/-- Evaluate at one embedding. -/
def eval (s : k →+* ℂ) : Folio k ⥤ RSys.Pred.Obj (⊤ : RSys.Pred qbar HT) where
  obj X := ⟨X.sys s, trivial⟩
  map f := ⟨_, f.ok.mor s⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (eval s).Additive := ⟨by intros; rfl⟩
instance [CharZero k] [Algebra.IsAlgebraic ℚ k] : (eval s).Faithful :=
  ⟨fun h => b_ext (s:=s) (congrArg RSys.Pred.Hom.val h)⟩

variable (X Y) in
/-- Morphisms transport one embedding at a time (not necessarily
descending as-is to k). -/
def Absolute :=
  ∀ ⦃s t σ⦄, Over s t σ →
    ∀ ⦃f⦄, (X.sys s).IsHom (Y.sys s) f →
    ∃ g, (X.sys t).IsHom (Y.sys t) g ∧
      twist σ ((X.sys s).dR (Y.sys s) f) = (X.sys t).dR (Y.sys t) g

theorem Absolute.iso {W : Folio k} (h : Absolute X Y) (i : Z ≅ X) (j : W ≅ Y) :
    Absolute Z W := by
  intro s t σ o f hf
  have p := (j.hom.ok.mor s).comp (hf.comp (i.inv.ok.mor s))
  obtain ⟨g, m, c⟩ := h o p
  refine ⟨_, (j.inv.ok.mor t).comp (m.comp (i.hom.ok.mor t)), ?_⟩
  rw [RSys.dR_mul _ (Y.sys t), RSys.dR_mul _ (X.sys t), ← c, ← i.hom.ok.compat o, ← j.inv.ok.compat o,
    ← twist_matrix_mul, ← twist_matrix_mul, ← RSys.dR_mul, ← RSys.dR_mul,
    Matrix.mul_assoc (j.hom.b s), Matrix.mul_assoc f, ← b_comp, Iso.hom_inv_id, b_id, Matrix.mul_one,
    ← Matrix.mul_assoc, ← b_comp, Iso.hom_inv_id, b_id, Matrix.one_mul]

variable (X) in
structure Fresh : Prop where
  ex (s : k →+* ℂ) : (X.sys s).Exhausts id
  f {s t σ : _} : Over s t σ → ∀a, twistSub σ ((X.sys s).FdR id a) = (X.sys t).FdR id a

end Folio

variable {R a b c d : Type} [Field R] [Fintype a] [Fintype b] [Fintype c] [Fintype d]

/-- Short exact in columns. -/
structure SES (i : Matrix b a R) (p : Matrix c b R) : Prop where
  mono : Injective i.mulVec
  epi : Surjective p.mulVec
  exact : Exact i.mulVec p.mulVec

namespace SES

variable {i : Matrix b a R} {p : Matrix c b R} (h : SES i p)
include h

omit [Fintype c] in
theorem zero : p*i=0 := mat_exact_mul h.exact

omit [Fintype c] in
theorem ker : p.mulVecLin.ker = i.mulVecLin.range := mat_exact_iff.mp h.exact

theorem card : Fintype.card b = Fintype.card a + Fintype.card c := by
  have l := p.mulVecLin.finrank_range_add_finrank_ker
  rw [(mat_range_eq_top _).mpr h.epi, h.ker,
    LinearMap.finrank_range_of_inj (f:=i.mulVecLin) h.mono] at l
  simpa [add_comm] using l.symm

theorem transpose : SES pᵀ iᵀ :=
  ⟨minj_transpose.mpr h.epi, msurj_transpose.mpr h.mono, mat_exact_transpose.mpr h.exact⟩

omit [Fintype c] in
theorem pre {e : Matrix a d R} (s : Bijective e.mulVec) : SES (i*e) p :=
  ⟨minj_mul h.mono s.1, h.epi, mat_exact_iff.mpr (by rw [h.ker, mat_range_mul_of_surjective s.2])⟩

omit [Fintype d] in
theorem post {e : Matrix d c R} (s : Bijective e.mulVec) : SES i (e*p) :=
  ⟨h.mono, msurj_mul s.2 h.epi, mat_exact_iff.mpr (by rw [mat_ker_mul_of_injective s.1, h.ker])⟩

omit [Fintype c] in
theorem iso {j : Matrix d a R} {q : Matrix c d R}
    {e : Matrix d b R} (s : Bijective e.mulVec) (l : e*i=j) (r : q*e=p) : SES j q := by
  subst j; subst p
  refine ⟨minj_mul s.1 h.mono, msurj_of_mul h.epi, mat_exact_iff.mpr ?_⟩
  rw [mat_range_mul, ← h.ker, mat_ker_mul,
    Submodule.map_comap_eq_of_surjective (f:=e.mulVecLin) s.2]

theorem cols [DecidableEq c] {u : Matrix b c R} (sec : p*u=1) :
    Bijective (fromCols i u).mulVec := by
  have t : Surjective (fromCols i u).mulVec := by
    intro x
    obtain ⟨y, hy⟩ := (h.exact (x - u *ᵥ (p *ᵥ x))).mp
      (by rw [mulVec_sub, mulVec_mulVec, sec, one_mulVec, sub_self])
    refine ⟨Sum.elim y (p *ᵥ x), ?_⟩
    rw [fromCols_mulVec]
    exact eq_sub_iff_add_eq.mp hy
  exact ⟨(injective_mulVec_iff_rank _).mpr (by
    rw [(surjective_mulVec_iff_rank _).mp t, h.card, Fintype.card_sum]), t⟩

omit h in
theorem dR {K : IntermediateField ℚ ℂ} {I : Type*}
    [DecidableEq a] [DecidableEq b] [DecidableEq c]
    {i : Matrix b a ℂ} {p : Matrix c b ℂ} (h : SES i p)
    (A : RSys K I a) (B : RSys K I b) (C : RSys K I c) :
    SES (A.dR B i) (B.dR C p) :=
  ⟨(A.minj_dR _).mpr h.mono, (B.msurj_dR _).mpr h.epi, (A.exact_dR ..).mpr h.exact⟩

end SES

namespace Folio

variable {k : Type} [Field k] {X Y Z W : Folio k}

def Short (i : X ⟶ Y) (p : Y ⟶ Z) := ∀ s, SES (i.b s) (p.b s)

theorem Short.iso {i : X ⟶ Y} {p : Y ⟶ Z} (h : Short i p) {V : Folio k}
    (e : W ≅ X) (f : V ≅ Z) : Short (e.hom ≫ i) (p ≫ f.inv) :=
  fun s => ((h s).pre (bij e.hom s)).post (bij f.inv s)

abbrev sum (X Y : Folio k) : Folio k := ⟨.of _, fun s => (X.sys s).sum (Y.sys s)⟩
abbrev tens (X Y : Folio k) : Folio k := ⟨.of _, fun s => (X.sys s).tens (Y.sys s)⟩
abbrev dual (X : Folio k) : Folio k := ⟨X.n, fun s => (X.sys s).dual⟩

def cols (f : X ⟶ Z) (g : Y ⟶ Z) : sum X Y ⟶ Z :=
  ⟨fun s => fromCols (f.b s) (g.b s), fun s => (f.ok.mor s).fromCols (g.ok.mor s),
    fun o => by
      dsimp only [sum]
      erw [RSys.dR_fromCols, twist_fromCols, f.ok.compat o, g.ok.compat o, RSys.dR_fromCols]⟩

theorem Short.split {i : X ⟶ Y} {p : Y ⟶ Z} (h : Short i p) {j : Z ⟶ Y}
    (sec : j ≫ p = 𝟙 Z) : IsIso (cols i j) :=
  (isIso_iff _).mpr fun s => (h s).cols (congrArg (fun f => f.b s) sec)

def tensMap (f : X ⟶ Y) (g : Z ⟶ W) : tens X Z ⟶ tens Y W :=
  ⟨fun s => f.b s ⊗ₖ g.b s, fun s => (f.ok.mor s).tens (g.ok.mor s),
    fun o => by
      dsimp only [tens]
      rw [RSys.dR_tens, twist_kronecker, f.ok.compat o, g.ok.compat o, RSys.dR_tens]⟩

instance (f : X ⟶ Y) (g : Z ⟶ W) [IsIso f] [IsIso g] : IsIso (tensMap f g) :=
  (isIso_iff _).mpr fun s => mbij_kronecker (bij f s) (bij g s)

def tensIso (e : X ≅ Y) (d : Z ≅ W) : tens X Z ≅ tens Y W := asIso (tensMap e.hom d.hom)

def dualMap (f : X ⟶ Y) : dual Y ⟶ dual X :=
  ⟨fun s => (f.b s)ᵀ, fun s => (f.ok.mor s).dual, fun o => by
    dsimp only [dual]
    rw [RSys.dR_dual, RSys.dR_dual, ← f.ok.compat o]
    rfl⟩

instance (f : X ⟶ Y) [IsIso f] : IsIso (dualMap f) :=
  (isIso_iff _).mpr fun s =>
    ⟨minj_transpose.mpr (bij f s).2, msurj_transpose.mpr (bij f s).1⟩

/-- Construct an iso by reindexing. -/
theorem reindex_iso (e : X.n ≃ Y.n) (h : ∀s, (X.sys s).reindex e = Y.sys s) : Nonempty (X ≅ Y) := by
  have ok s : (X.sys s).IsHom (Y.sys s) (MatrixApprox.basisMap ℂ e) := by
    rw [← h]; exact RSys.isHom_reindex ..
  let f : X ⟶ Y := ⟨_, ok, fun {_ _ _} _ => by
    rw [← h, RSys.dR_reindex, ← h, RSys.dR_reindex, twist_basisMap]⟩
  have : IsIso f := (isIso_iff _).mpr fun _ => mbij_basisMap _
  exact ⟨asIso f⟩

theorem empty_iso [IsEmpty X.n] [IsEmpty Y.n] : Nonempty (X ≅ Y) := by
  have : IsIso (0 : X ⟶ Y) := (isIso_iff _).mpr fun _ =>
    ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0, Subsingleton.elim ..⟩⟩
  exact ⟨asIso 0⟩

end Folio

end OAI.NumberTheory.Transcendence.MixedTate.MT
