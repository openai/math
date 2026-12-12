module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.Compactness
public import OAI.NumberTheory.Transcendence.PeriodRelations.ConstructibleMaps.Algebra

/-!
# Lens limits, especially matrices

`Tracks` is ConstructibleMaps.Sync with the target value specified separately.
Lens limits `mlim` (matrices), `glim` (GL), compatible with standard
matrix operations, track through the lens.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Marked
open ConstructibleMaps Filter Groups Matrix
open scoped Kronecker

def Tracks (l : Lens) {α : Type*} [Rel α] (x : Stage → α) (a : α) : Prop :=
  ∃ y, Sync l y ∧ y none = a ∧ y =ᶠ[edge] x

variable {l : Lens}

namespace Tracks

variable {α β γ : Type*} [Rel α] [Rel β] [Rel γ]
  {x : Stage → α} {a : α} {y : Stage → β} {b : β}

lemma constant (l : Lens) (a : α) (h : Stable a := by ac_sync) :
    Tracks l (fun _ => a) a :=
  ⟨_,h.sync l,rfl,.rfl⟩

lemma congr {x' : Stage → α} (h : Tracks l x a) (e : x =ᶠ[edge] x') :
    Tracks l x' a := by
  obtain ⟨z,hz,rfl,h⟩ := h
  exact ⟨z,hz,rfl,h.trans e⟩

lemma extend (l : Lens) [Full α] (x : Stage → α) :
    ∃ a, Tracks l x a := by
  obtain ⟨y,hy,h⟩ := Full.extend l x
  exact ⟨_,y,hy,rfl,h⟩

lemma ap {f : α → β} {g : Stage → α → β} (hf : Tracks l g f) (hx : Tracks l x a) :
    Tracks l (fun i => g i (x i)) (f a) := by
  obtain ⟨f',hf,rfl,ef⟩ := hf
  obtain ⟨x',hx,rfl,ex⟩ := hx
  exact ⟨_,hf.ap hx,rfl, (ef.and ex).mono fun _ e => _root_.congr e.1 e.2⟩

lemma map (h : Tracks l x a) (f : α → β) (hf : Stable f := by ac_sync) :
    Tracks l (fun i => f (x i)) (f a) :=
  (constant l f hf).ap h

lemma map₂ (h : Tracks l x a) (g : Tracks l y b) (f : α → β → γ)
    (hf : Stable f := by ac_sync) :
    Tracks l (fun i => f (x i) (y i)) (f a b) :=
  (h.map f hf).ap g

lemma target {p : Stage → Prop} {q : Prop} (h : Tracks l p q) :
    q ↔ ∀ᶠ i in edge, p i := by
  obtain ⟨_,hp,rfl,e⟩ := h
  exact hp.target.trans (eventually_congr (e.mono fun _ => iff_of_eq))

lemma eq_iff [Rigid α] {y : Stage → α} {b : α} (h : Tracks l x a) (g : Tracks l y b) :
    a = b ↔ x =ᶠ[edge] y :=
  (h.map₂ g Eq).target

lemma unique [Rigid α] {b : α} (h : Tracks l x a) (g : Tracks l x b) : a = b :=
  (h.eq_iff g).mpr .rfl

lemma q {z : Stage → ℂ} {a} (h : Tracks l z a) : l.q z = a := by
  obtain ⟨z',hz,rfl,e⟩ := h
  rw [← (l.eq_iff _ _).mpr e]
  exact hz

end Tracks

variable {m n p r : Type}

def mlim (l : Lens) (x : Stage → Matrix m n ℂ) : Matrix m n ℂ :=
  of fun a b => l.q (fun i => x i a b)

lemma mlim_congr (l : Lens) {x y : Stage → Matrix m n ℂ} (e : x =ᶠ[edge] y) :
    mlim l x = mlim l y :=
  Matrix.ext fun _ _ => (l.eq_iff _ _).mpr (e.mono fun _ => by simp +contextual)

section Track

variable [Rel m] [Discrete m] [Rel n] [Discrete n]

lemma Tracks.mlim {x : Stage → Matrix m n ℂ} {X} (h : Tracks l x X) :
    mlim l x = X := by
  change @Tracks _ (m → n → ℂ) _ x X at h
  exact Matrix.ext fun a b =>
    ((h.ap (.constant l a)).ap (.constant l b)).q

lemma tracks_mlim [Finite m] [Finite n] (l : Lens) (x : Stage → Matrix m n ℂ) :
    Tracks l x (mlim l x) := by
  obtain ⟨X,h⟩ := Tracks.extend l x
  rwa [h.mlim]

end Track

variable (l)

lemma mlim_mul [Finite m] [Fintype n] [Finite p]
    (x : Stage → Matrix m n ℂ) (y : Stage → Matrix n p ℂ) :
    mlim l (fun i => x i * y i) = mlim l x * mlim l y := by
  let := plain m
  let := plain n
  let := plain p
  exact ((tracks_mlim l x).map₂ (tracks_mlim l y) (· * ·)).mlim

lemma mlim_kron (x : Stage → Matrix m n ℂ) (y : Stage → Matrix p r ℂ) :
    mlim l (fun i => x i ⊗ₖ y i) = mlim l x ⊗ₖ mlim l y :=
  Matrix.ext fun a b => map_mul l.q (fun i => x i a.1 b.1) (fun i => y i a.2 b.2)

lemma mlim_unit [DecidableEq n] [Fintype n] (x : Stage → Matrix n n ℂ) :
    IsUnit (mlim l x) ↔ ∀ᶠ i in edge, IsUnit (x i) := by
  let := plain n
  exact ((tracks_mlim l x).map IsUnit).target

section GLs

variable [DecidableEq n] [Fintype n]

def glim (x : Stage → GL n ℂ) : GL n ℂ :=
  ((mlim_unit l (fun i => (x i).val)).mpr
    (.of_forall fun i => (x i).isUnit)).unit

lemma glim_val (x : Stage → GL n ℂ) :
    (glim l x).val = mlim l (fun i => (x i).val) :=
  IsUnit.unit_spec _

lemma glim_congr {x y : Stage → GL n ℂ} (e : x =ᶠ[edge] y) :
    glim l x = glim l y := by
  refine Units.ext ?_
  rw [glim_val,glim_val]
  exact mlim_congr _ (e.mono fun _ => congrArg _)

lemma Tracks.glim {l} [Rel n] [Discrete n] {x : Stage → GL n ℂ} {X} (h : Tracks l x X) :
    glim l x = X := by
  refine Units.ext ?_
  rw [glim_val]
  exact (h.map Units.val).mlim

lemma tracks_glim [Rel n] [Discrete n] (x : Stage → GL n ℂ) :
    Tracks l x (glim l x) := by
  obtain ⟨X,h⟩ := Tracks.extend l x
  rwa [h.glim]

lemma glim_one : glim l (fun _ => (1 : GL n ℂ)) = 1 := by
  let := plain n
  exact (Tracks.constant _ _).glim

lemma glim_mul (x y : Stage → GL n ℂ) :
    glim l (fun i => x i * y i) = glim l x * glim l y := by
  let := plain n
  exact ((tracks_glim l x).map₂ (tracks_glim l y) (· * ·)).glim

lemma glim_inv (x : Stage → GL n ℂ) :
    glim l (fun i => (x i)⁻¹) = (glim l x)⁻¹ := by
  let := plain n
  exact ((tracks_glim l x).map (·⁻¹)).glim

lemma glim_dual (x : Stage → GL n ℂ) :
    glim l (fun i => glDual (x i)) = glDual (glim l x) := by
  refine Units.ext ?_
  simp only [glim_val,glDual_val, ← glim_inv]
  rfl

variable [DecidableEq m] [Fintype m]

lemma glim_tens (x : Stage → GL m ℂ) (y : Stage → GL n ℂ) :
    glim l (fun i => glTens (x i, y i)) = glTens (glim l x,glim l y) := by
  refine Units.ext ?_
  simp only [glim_val, glTens_val, mlim_kron]

lemma glim_reindex (x : Stage → GL m ℂ) (e : m ≃ n) :
    glim l (fun i => glReindex e (x i)) = glReindex e (glim l x) := by
  refine Units.ext ?_
  simp only [glim_val, glReindex_val]
  rfl

lemma glim_sum (x : Stage → GL m ℂ) (y : Stage → GL n ℂ) :
    glim l (fun i => glSum (x i, y i)) = glSum (glim l x,glim l y) := by
  refine Units.ext ?_
  simp only [glim_val, glSum_val]
  ext (a|b) (c|d) <;> first | rfl | exact map_zero l.q

end GLs

def AbsoluteMat (D : Matrix m n ℂ) : Prop :=
  ∀ σ : ℂ →+* ℂ, D.map σ = D

lemma AbsoluteMat.of_rat {D : Matrix m n ℂ} (h : ∀ a b, D a b ∈ (algebraMap ℚ ℂ).range) :
    AbsoluteMat D := by
  intro σ
  ext a b
  obtain ⟨x,e⟩ := h a b
  simp [← e]

lemma mlim_const {D : Matrix m n ℂ} (h : AbsoluteMat D) : mlim l (fun _ => D) = D :=
  h (l.q.comp (RingHom.pi fun _ => RingHom.id _))

variable {k : Type} [Field k] [CharZero k] {s : k →+* ℂ}

lemma Tune.mlim_eval (R : Tune s) {M : ModelQ k} (D : Matrix m n M) :
    mlim R.lens (fun i => D.map (R.visit M i).c) = D.map (s.comp M.inc) :=
  Matrix.ext fun _ _ => R.hom_eval _

end OAI.NumberTheory.Transcendence.PeriodRelations.Marked
