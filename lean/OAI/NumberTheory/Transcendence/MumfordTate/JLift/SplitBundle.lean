module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.SplitLine
public import Mathlib.Algebra.Group.Pi.Units


@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.FF.Split

variable {p : ℕ} [Fact p.Prime]

open Matrix

abbrev Patches (M : Model p) (h : ℕ) := ZMod h → M.A
abbrev Edges (M : Model p) (h : ℕ) := ZMod h → M.L

def start {M : Model p} {h : ℕ} : Patches M h →+* Edges M h where
  toFun x i := M.hi (x i)
  map_one' := by ext; simp
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp
  map_mul' := by intros; ext; simp

def stop {M : Model p} {h : ℕ} : Patches M h →+* Edges M h where
  toFun x i := M.lo (x (i+1))
  map_one' := by ext; simp
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp
  map_mul' := by intros; ext; simp

section Matrix

variable {I m n o : Type*} {R S : Type*} [CommRing R] [CommRing S]

/-- Evaluate a matrix on one component. -/
def slice (X : Matrix m n (I → R)) (i : I) : Matrix m n R :=
  X.map (Pi.evalRingHom _ i)

lemma slice_apply (X : Matrix m n (I → R)) (i : I) (a b) : slice X i a b = X a b i := rfl

lemma slice_ext {X Y : Matrix m n (I → R)} (h : ∀ i, slice X i = slice Y i) : X = Y := by
  ext a b i
  exact congrArg (fun Z => Z a b) (h i)

lemma slice_mul [Fintype n] (X : Matrix m n (I → R)) (Y : Matrix n o (I → R)) (i) :
    slice (X * Y) i = slice X i * slice Y i := Matrix.map_mul

lemma slice_zero (i) : slice (0 : Matrix m n (I → R)) i = 0 := rfl

lemma one_map [DecidableEq n] (f : R →+* S) : (1 : Matrix n n R).map f = 1 :=
  Matrix.map_one _ (map_zero f) (map_one f)

lemma slice_one [DecidableEq n] (i) : slice (1 : Matrix n n (I → R)) i = 1 :=
  one_map _

lemma slice_smul (a : I → R) (X : Matrix m n (I → R)) (i) :
    slice (a • X) i = a i • slice X i := rfl

def pack (X : I → Matrix m n R) : Matrix m n (I → R) :=
  .of fun a b i => X i a b

lemma slice_pack (X : I → Matrix m n R) (i) : slice (pack X) i = X i := rfl

def box (a : R) : Matrix Unit Unit R := .of fun _ _ => a

omit [CommRing R] in
lemma box_apply (a : R) (u v) : box a u v = a := rfl

lemma box_one : box (1 : R) = 1 := by ext ⟨⟩ ⟨⟩; simp [box_apply]

lemma box_mul (a : R) (X : Matrix Unit m R) : box a * X = a • X := by
  ext; simp [mul_apply, box_apply]

lemma mul_box (X : Matrix m Unit R) (a : R) : X * box a = a • X := by
  ext; simp [mul_apply, box_apply, mul_comm]

omit [CommRing R] [CommRing S] in
lemma box_map (a : R) (f : R → S) : (box a).map f = box (f a) := rfl

variable [Fintype n] [DecidableEq n]

lemma det_map (X : Matrix n n R) (f : R →+* S) : (X.map f).det = f X.det := (f.map_det X).symm

lemma map_isUnit {X : Matrix n n R} (h : IsUnit X) (f : R →+* S) : IsUnit (X.map f) := by
  rw [isUnit_iff_isUnit_det, det_map]
  exact ((isUnit_iff_isUnit_det _).mp h).map _

lemma det_slice (X : Matrix n n (I → R)) (i) : (slice X i).det = X.det i := det_map _ _

lemma slice_unit (X : Matrix n n (I → R)) :
    IsUnit X ↔ ∀ i, IsUnit (slice X i) := by
  simp only [isUnit_iff_isUnit_det, det_slice, Pi.isUnit_iff]

section
omit [DecidableEq n]
def Onto [DecidableEq m] (X : Matrix m n R) := ∃ Y : Matrix n m R, X * Y = 1

lemma Onto.map [DecidableEq m] {X : Matrix m n R} (h : Onto X) (f : R →+* S) :
    Onto (X.map f) := by
  obtain ⟨Y, hY⟩ := h
  exact ⟨Y.map f, by rw [← Matrix.map_mul, hY, one_map]⟩

lemma Onto.cancel [Fintype m] [DecidableEq m] {X : Matrix m n R} (h : Onto X)
    {Y Z : Matrix o m R} (e : Y * X = Z * X) : Y = Z := by
  obtain ⟨W, hW⟩ := h
  simpa only [Matrix.mul_assoc, hW, Matrix.mul_one] using congrArg (· * W) e

lemma Onto.cancel_zero [Fintype m] [DecidableEq m] {X : Matrix m n R} (h : Onto X)
    {Y : Matrix o m R} (e : Y * X = 0) : Y = 0 := h.cancel (by rw [e, Matrix.zero_mul])
end

lemma Onto.mul [DecidableEq m] [Fintype o] {X : Matrix m n R} {Y : Matrix n o R}
    (hx : Onto X) (hy : Onto Y) : Onto (X * Y) := by
  obtain ⟨U, hu⟩ := hx
  obtain ⟨V, hv⟩ := hy
  exact ⟨V*U, by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Y, hv, Matrix.one_mul, hu]⟩

lemma onto_iff_unit (X : Matrix n n R) : Onto X ↔ IsUnit X :=
  ⟨fun ⟨_, h⟩ => IsUnit.of_mul_eq_one _ h, fun h => h.exists_right_inv⟩

lemma reverse_one [Fintype m] [DecidableEq m] {X : Matrix m n R} {Y : Matrix n m R}
    (card : Fintype.card n = Fintype.card m) (h : X * Y = 1) : Y * X = 1 := by
  let e := Fintype.equivOfCardEq card
  have h' : X.submatrix e id * Y.submatrix id e = 1 := by
    rw [← submatrix_mul _ _ _ _ _ (Function.bijective_id), h, submatrix_one _ e.injective]
  rw [mul_eq_one_comm, submatrix_mul_equiv, submatrix_id_id] at h'
  exact h'

lemma onto_one : Onto (1 : Matrix n n R) := ⟨1,one_mul _⟩

end Matrix

@[ext]
structure Bundle (M : Model p) (h : ℕ) (n : Type) [Fintype n] [DecidableEq n] where
  /-- Transition matrix. -/
  mat : Matrix n n (Edges M h)
  det_unit : IsUnit mat.det

variable {M : Model p} {h : ℕ}
variable {m n o : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype o] [DecidableEq o]

lemma start_apply (x : Patches M h) (i) : start x i = M.hi (x i) := rfl
lemma stop_apply (x : Patches M h) (i) : stop x i = M.lo (x (i+1)) := rfl

def Line.values (L : Line M h) : Edges M h := fun i => L i

lemma Line.unit (L : Line M h) : IsUnit L.values :=
  Pi.isUnit_iff.mpr fun i => (L i).isUnit

lemma values_mul (L K : Line M h) : Line.values (L*K) = L.values * K.values := rfl

lemma values_injective : Function.Injective (Line.values (M := M) (h := h)) := by
  intro L K e
  ext i
  exact congrFun e i

def lineOf (x : Edges M h) (hx : IsUnit x) : Line M h := fun i => (hx.apply i).unit

lemma lineOf_values (x : Edges M h) (hx : IsUnit x) : (lineOf x hx).values = x := rfl

/-- Bundle of rank one. -/
def line (L : Line M h) : Bundle M h Unit :=
  ⟨box L.values, by rw [det_unique, box_apply]; exact L.unit⟩

namespace Bundle

def determinant (E : Bundle M h n) := lineOf E.mat.det E.det_unit

lemma det_values (E : Bundle M h n) : E.determinant.values = E.mat.det := rfl

def degree [NeZero h] (E : Bundle M h n) := E.determinant.degree

lemma line_mat (L : Line M h) : (line L).mat = box L.values := rfl

lemma det_line (L : Line M h) : (line L).determinant = L :=
  values_injective (by rw [det_values, line_mat, det_unique, box_apply])

@[simp] lemma degree_line [NeZero h] (L : Line M h) : (line L).degree = L.degree := by
  rw [degree, det_line]

/-- Morphism E → F. -/
def Mor (E : Bundle M h n) (F : Bundle M h m) (X : Matrix m n (Patches M h)) :=
  X.map start * E.mat = F.mat * X.map stop

variable {E : Bundle M h n} {F : Bundle M h m} {G : Bundle M h o}
variable {X : Matrix m n (Patches M h)} {Y : Matrix o m (Patches M h)}

lemma Mor.eqn (hx : E.Mor F X) :
    X.map start * E.mat = F.mat * X.map stop := hx

lemma mor_id (E : Bundle M h n) : E.Mor E 1 := by rw [Mor, one_map, one_map, one_mul, mul_one]

lemma Mor.comp (hy : F.Mor G Y) (hx : E.Mor F X) : E.Mor G (Y * X) := by
  rw [Mor, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, hx.eqn, ← Matrix.mul_assoc,
    hy.eqn, Matrix.mul_assoc]

lemma Mor.cancel (hx : E.Mor F X) (onto : Onto X)
    (hy : E.Mor G (Y * X)) : F.Mor G Y := by
  apply (onto.map stop).cancel
  rw [Matrix.mul_assoc, ← hx.eqn, ← Matrix.mul_assoc, ← Matrix.map_mul, hy.eqn,
    Matrix.map_mul, Matrix.mul_assoc]

lemma Mor.back {Z : Matrix n m (Patches M h)} (hx : E.Mor F X)
    (card : Fintype.card n = Fintype.card m) (he : X * Z = 1) : F.Mor E Z :=
  hx.cancel ⟨_,he⟩ (by rw [reverse_one card he]; exact E.mor_id)

/-- Existence of a quotient map. -/
def Projects (E : Bundle M h n) (F : Bundle M h m) := ∃ X, E.Mor F X ∧ Onto X

lemma Projects.trans (h₁ : E.Projects F) (h₂ : F.Projects G) : E.Projects G := by
  obtain ⟨X,hX,oX⟩ := h₁
  obtain ⟨Y,hY,oY⟩ := h₂
  exact ⟨_,hY.comp hX,oY.mul oX⟩

structure Iso (E : Bundle M h n) (F : Bundle M h m) : Prop where
  card : Fintype.card n = Fintype.card m
  projects : E.Projects F

lemma Iso.refl (E : Bundle M h n) : E.Iso E := ⟨rfl, _, E.mor_id, onto_one⟩

lemma Iso.trans (h₁ : E.Iso F) (h₂ : F.Iso G) : E.Iso G :=
  ⟨h₁.card.trans h₂.card, h₁.projects.trans h₂.projects⟩

lemma Iso.pair (hiso : E.Iso F) :
    ∃ X Z, E.Mor F X ∧ F.Mor E Z ∧ X * Z = 1 ∧ Z * X = 1 := by
  obtain ⟨X,hX,Z,e⟩ := hiso.projects
  exact ⟨_,_, hX, hX.back hiso.card e, e, reverse_one hiso.card e⟩

lemma Iso.symm (hiso : E.Iso F) : F.Iso E := by
  obtain ⟨X,Z,-,hZ,-,e⟩ := hiso.pair
  exact ⟨hiso.card.symm, _, hZ, _, e⟩

variable {L K : Line M h}

abbrev Col (M : Model p) (h : ℕ) (n : Type) := Matrix n Unit (Patches M h)

/-- Nonzero morphism from a line. -/
def Has (E : Bundle M h n) (L : Line M h) : Prop :=
  ∃ x : Col M h n, (line L).Mor E x ∧ x ≠ 0

lemma mor_from_line {x : Col M h n} :
    (line L).Mor E x ↔ L.values • x.map start = E.mat * x.map stop := by
  rw [Mor, line_mat, mul_box]

lemma mor_section {x : Col M h n} :
    (line 1).Mor E x ↔ x.map start = E.mat * x.map stop := by
  rw [mor_from_line, show Line.values (1 : Line M h) = 1 from rfl, one_smul]

lemma mor_lines {x : Col M h Unit} :
    (line L).Mor (line K) x ↔ Line.Section (K/L) (x () ()) := by
  rw [mor_from_line, line_mat, box_mul]
  have aux (i) : (L.values • x.map start) () () i = (K.values • x.map stop) () () i ↔
      M.hi (x () () i) = ((K/L) i : M.L) * M.lo (x () () (i+1)) := by
    rw [Pi.div_apply, Units.val_div_eq_div_val, div_mul_eq_mul_div, eq_div_iff (L i).ne_zero,
      mul_comm (M.hi _)]
    rfl
  constructor
  · exact fun hx i => (aux i).mp (by rw [hx])
  · intro hx
    ext ⟨⟩ ⟨⟩ i
    exact (aux i).mpr (hx i)

omit [Fintype n] [DecidableEq n] in
/-- Multiplication by a line section doesn't kill anything. -/
lemma regular_column {x : Col M h n} {a : Patches M h} (ha : ∀ i, a i ≠ 0)
    (he : x * box a = 0) : x = 0 := by
  rw [mul_box] at he
  ext j u i
  exact (mul_eq_zero.mp (congrArg (fun X => X j u i) he)).resolve_left (ha i)

lemma Has.transport (he : E.Has L) (hiso : E.Iso F) : F.Has L := by
  obtain ⟨x,hx,nx⟩ := he
  obtain ⟨X,Y,hX,-,-,e⟩ := hiso.pair
  exact ⟨_, hX.comp hx, fun h => nx (by rw [← Matrix.one_mul x, ← e, Matrix.mul_assoc,
    h, Matrix.mul_zero])⟩

lemma Has.of_le [NeZero h] (he : E.Has L) (hd : K.degree ≤ L.degree) : E.Has K := by
  obtain ⟨x,hx,nx⟩ := he
  obtain ⟨a,ha,na⟩ := Line.exists_section (L := L/K) (by simpa using hd)
  have hm : (line K).Mor (line L) (box a) := mor_lines.mpr ha
  exact ⟨_, hx.comp hm, fun h => nx (regular_column (ha.nowhere na) h)⟩

lemma has_line [NeZero h] : (line K).Has L ↔ L.degree ≤ K.degree := by
  constructor
  · rintro ⟨x,hx,nx⟩
    have ne : x () () ≠ 0 := fun e => nx (by ext ⟨⟩ ⟨⟩; rw [e]; rfl)
    simpa using (mor_lines.mp hx).nonneg ne
  · intro h
    exact Has.of_le ⟨1, (line K).mor_id, one_ne_zero⟩ h

lemma iso_lines [NeZero h] (hd : L.degree = K.degree) : (line L).Iso (line K) := by
  obtain ⟨x,hx,h⟩ := Line.unit_section (L := K/L) (by simp [hd])
  refine ⟨rfl, box x, mor_lines.mpr h, ?_⟩
  rw [onto_iff_unit, isUnit_iff_isUnit_det, det_unique, box_apply]
  exact Pi.isUnit_iff.mpr hx

lemma Iso.det_mor (hiso : E.Iso F) : (line F.determinant).Has E.determinant := by
  obtain ⟨X,hX,Z,hZ⟩ := hiso.projects
  let e := Fintype.equivOfCardEq hiso.card
  let x := X.submatrix e id
  have onto : Onto x :=
    ⟨Z.submatrix id e, by dsimp [x]; rw [← submatrix_mul _ _ _ _ _ Function.bijective_id,
      hZ, submatrix_one _ e.injective]⟩
  have eqn : x.map start * E.mat = F.mat.submatrix e e * x.map stop := by
    change (X.map start).submatrix e id * E.mat.submatrix id id =
      F.mat.submatrix e e * (X.map stop).submatrix e id
    rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, submatrix_mul_equiv, hX.eqn]
  have hd := congrArg Matrix.det eqn
  rw [det_mul, det_mul, det_map, det_map, det_submatrix_equiv_self] at hd
  refine ⟨box x.det, ?_, ?_⟩
  · rw [mor_from_line, line_mat, box_mul]
    ext ⟨⟩ ⟨⟩ : 1
    simp [det_values, box_apply]
    simpa [mul_comm] using hd
  · rw [onto_iff_unit, isUnit_iff_isUnit_det] at onto
    exact fun h => onto.ne_zero (congrArg (fun Y => Y () ()) h)

lemma Iso.degree [NeZero h] (hiso : E.Iso F) : E.degree = F.degree :=
  le_antisymm (has_line.mp hiso.det_mor) (has_line.mp hiso.symm.det_mor)

def twist (E : Bundle M h n) (L : Line M h) : Bundle M h n where
  mat := L.values • E.mat
  det_unit := by rw [det_smul]; exact (L.unit.pow _).mul E.det_unit

lemma twist_mat (E : Bundle M h n) (L : Line M h) :
    (E.twist L).mat = L.values • E.mat := rfl

lemma twist_one (E : Bundle M h n) : E.twist 1 = E :=
  Bundle.ext (by rw [twist_mat]; exact one_smul _ _)

lemma twist_twist (E : Bundle M h n) (L K : Line M h) : (E.twist L).twist K = E.twist (K * L) :=
  Bundle.ext (by rw [twist_mat, twist_mat, twist_mat, values_mul, mul_smul])

lemma twist_inv (E : Bundle M h n) (L : Line M h) : (E.twist L).twist L⁻¹ = E := by
  rw [twist_twist, inv_mul_cancel, twist_one]

lemma twist_line (L K : Line M h) : (line L).twist K = line (K * L) :=
  Bundle.ext (by rw [twist_mat, line_mat, line_mat, values_mul]; rfl)

lemma mor_twist (L : Line M h) : (E.twist L).Mor (F.twist L) X ↔ E.Mor F X := by
  rw [Mor, twist_mat, twist_mat, Matrix.mul_smul, Matrix.smul_mul,
    L.unit.smul_left_cancel, Mor]

lemma mor_line_twist {x : Col M h n} (L K : Line M h) :
    (line (K*L)).Mor (E.twist K) x ↔ (line L).Mor E x := by
  rw [← twist_line, mor_twist]

lemma mor_twist_section {x : Col M h n} (L : Line M h) :
    (line 1).Mor (E.twist L) x ↔ (line L⁻¹).Mor E x := by
  simpa using (mor_line_twist (E := E) (x := x) L⁻¹ L)

lemma has_twist (L K : Line M h) : (E.twist K).Has (K*L) ↔ E.Has L := by
  simp only [Has, mor_line_twist]

lemma has_twist_section (L : Line M h) : (E.twist L).Has 1 ↔ E.Has L⁻¹ := by
  simp only [Has, mor_twist_section]

lemma Iso.twist (hiso : E.Iso F) (L : Line M h) : (E.twist L).Iso (F.twist L) :=
  ⟨hiso.card, by obtain ⟨X,hX,oX⟩ := hiso.projects; exact ⟨_, (mor_twist _).mpr hX, oX⟩⟩

lemma det_twist (E : Bundle M h n) (L : Line M h) :
    (E.twist L).determinant = L^(Fintype.card n) * E.determinant := by
  apply values_injective
  rw [det_values, values_mul, det_values, twist_mat, det_smul]
  congr 1

@[simp] lemma degree_twist [NeZero h] (E : Bundle M h n) (L : Line M h) :
    (E.twist L).degree = Fintype.card n * L.degree + E.degree := by simp [degree, det_twist]

/-- Generic generation by morphisms from one line, tested one patch at a time. -/
def Spans (E : Bundle M h n) (L : Line M h) : Prop :=
  ∀ (i : ZMod h) (r : Matrix Unit n M.A),
    (∀ x : Col M h n, (line L).Mor E x → r * slice x i = 0) → r = 0

def Mer (E : Bundle M h n) := ∃ L, E.Spans L

lemma Spans.projects (he : E.Spans L) (hf : E.Projects F) : F.Spans L := by
  obtain ⟨X,hX,oX⟩ := hf
  intro i r hr
  refine (oX.map (Pi.evalRingHom _ i)).cancel_zero (he i (r * slice X i) ?_)
  intro x hx
  rw [Matrix.mul_assoc, ← slice_mul]
  exact hr _ (hX.comp hx)

lemma Mer.projects (he : E.Mer) (hf : E.Projects F) : F.Mer :=
  he.imp fun _ hs => hs.projects hf

lemma Spans.twist (he : E.Spans L) (K : Line M h) : (E.twist K).Spans (K*L) := by
  simpa only [Spans, mor_line_twist] using he

lemma Mer.twist (he : E.Mer) (K : Line M h) : (E.twist K).Mer := by
  obtain ⟨L,hL⟩ := he; exact ⟨_, hL.twist K⟩

lemma Spans.has [Nonempty n] (he : E.Spans L) : E.Has L := by
  by_contra! hn
  obtain ⟨r,hr⟩ := exists_ne (0 : Matrix Unit n M.A)
  refine hr (he 0 r fun x hx => ?_)
  have : x = 0 := not_ne_iff.mp fun h => hn ⟨x,hx,h⟩
  rw [this, slice_zero, Matrix.mul_zero]

structure Ample (E : Bundle M h n) : Prop where
  spans : E.Spans 1
  vanishes : ∀ r, E.Mor (line 1) r → r = 0

lemma Ample.projects (he : E.Ample) (hf : E.Projects F) : F.Ample where
  spans := he.spans.projects hf
  vanishes r hr := by
    obtain ⟨X,hX,oX⟩ := hf
    exact oX.cancel_zero (he.vanishes _ (hr.comp hX))

lemma Ample.mer (he : E.Ample) : E.Mer := ⟨1,he.spans⟩

lemma Ample.pos_line [NeZero h] (hL : (line L).Ample) : 0 < L.degree := by
  by_contra! hn
  obtain ⟨r,hr,nr⟩ := has_line.mpr (show L.degree ≤ Line.degree 1 by simpa)
  exact nr (hL.vanishes _ hr)

section
omit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
lemma slice_start (X : Matrix m n (Patches M h)) (i) :
    slice (X.map start) i = (slice X i).map M.hi := rfl

lemma slice_stop (X : Matrix m n (Patches M h)) (i) :
    slice (X.map stop) i = (slice X (i+1)).map M.lo := rfl

end

lemma Mor.slice_eq (hx : E.Mor F X) (i) :
    (slice X i).map M.hi * slice E.mat i =
      slice F.mat i * (slice X (i+1)).map M.lo := by
  rw [← slice_start, ← slice_stop, ← slice_mul, ← slice_mul, hx.eqn]

lemma onto (E : Bundle M h n) : Onto E.mat := by
  rw [onto_iff_unit, isUnit_iff_isUnit_det]
  exact E.det_unit

lemma Mor.nowhere [NeZero h] (hx : E.Mor F X) (hne : X ≠ 0) : ∀ i, slice X i ≠ 0 := by
  have : ∃ i, slice X i ≠ 0 := by
    by_contra! he
    exact hne (slice_ext fun i => he i)
  obtain ⟨i,hi⟩ := this
  refine cycle_induction hi fun j hj bad => ?_
  have he : (slice X j).map M.hi = 0 :=
    (show Onto (slice E.mat j) from E.onto.map _).cancel_zero
      (by rw [hx.slice_eq, bad, Matrix.map_zero _ (map_zero _), Matrix.mul_zero])
  exact hj (Matrix.map_injective M.hi_injective (he.trans (Matrix.map_zero _ (map_zero _)).symm))

@[simp] lemma degree_empty [NeZero h] [IsEmpty n] (E : Bundle M h n) :
    E.degree = 0 := by
  have hd : E.determinant = 1 := values_injective (by rw [det_values, det_isEmpty]; rfl)
  rw [degree, hd, Line.degree_one]

lemma iso_empty [IsEmpty n] (E F : Bundle M h n) : E.Iso F := by
  have he : E = F := Bundle.ext (by ext i; exact isEmptyElim i)
  rw [he]
  exact Iso.refl _

end Bundle

/-! ## Cyclic covers -/

variable {k l : ℕ} (π : ZMod k →+* ZMod h)

/-- Labels for the sheets. -/
abbrev Sheet := {j : ZMod k // π j = 0}

def baseLift (i : ZMod h) := (ZMod.ringHom_surjective π i).choose

lemma proj_baseLift (i) : π (baseLift π i) = i := (ZMod.ringHom_surjective π i).choose_spec

def lift (i : ZMod h) (a : Sheet π) := baseLift π i + a.val

def label (j : ZMod k) : Sheet π :=
  ⟨j - baseLift π (π j), by rw [map_sub, proj_baseLift, sub_self]⟩

lemma proj_lift (i a) : π (lift π i a) = i := by
  rw [lift, map_add, proj_baseLift, a.property, add_zero]

lemma lift_label (j) : lift π (π j) (label π j) = j := by simp [lift, label]

lemma label_lift (i a) : label π (lift π i a) = a := by
  ext; simp [label, proj_lift]; simp [lift]

def sheets : ZMod h × Sheet π ≃ ZMod k where
  toFun w := lift π w.1 w.2
  invFun j := (π j, label π j)
  left_inv _ := by simp [proj_lift, label_lift]
  right_inv j := lift_label π j

lemma sheet_card_mul [NeZero h] [NeZero k] :
    h * Fintype.card (Sheet π) = k := by
  simpa [ZMod.card] using Fintype.card_congr (sheets π)

def nextSheet (i : ZMod h) : Equiv.Perm (Sheet π) where
  toFun a := label π (lift π i a + 1)
  invFun b := label π (lift π (i+1) b - 1)
  left_inv a := by
    have e := lift_label π (lift π i a + 1)
    rw [map_add, proj_lift, map_one] at e
    dsimp only
    rw [e, add_sub_cancel_right, label_lift]
  right_inv b := by
    have e := lift_label π (lift π (i+1) b - 1)
    rw [map_sub, proj_lift, map_one, add_sub_cancel_right] at e
    dsimp only
    rw [e, sub_add_cancel, label_lift]

lemma lift_nextSheet (i a) :
    lift π (i+1) (nextSheet π i a) = lift π i a + 1 := by
  have e := lift_label π (lift π i a + 1)
  rw [map_add, proj_lift, map_one] at e
  exact e

lemma sheet_cover [NeZero h] (N : ℕ) (hN : 0 < N) :
    ∃ k : ℕ, ∃ _ : NeZero k, ∃ π : ZMod k →+* ZMod h, Fintype.card (Sheet π) = N :=
  haveI : NeZero N := ⟨hN.ne'⟩
  ⟨h*N, ⟨mul_ne_zero (NeZero.ne _) hN.ne'⟩, ZMod.castHom (dvd_mul_right ..) _,
    mul_left_cancel₀ (NeZero.ne _) (sheet_card_mul _)⟩

def along {R : Type*} [CommRing R] : (ZMod h → R) →+* (ZMod k → R) where
  toFun x j := x (π j)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def Line.pull (L : Line M h) : Line M k := fun j => L (π j)

lemma Line.degree_pull [NeZero h] [NeZero k] (L : Line M h) :
    (L.pull π).degree = Fintype.card (Sheet π) * L.degree := by
  rw [degree, ← Equiv.sum_comp (sheets π), Fintype.sum_prod_type]
  simp [sheets, pull, proj_lift, degree, Finset.mul_sum]

namespace Bundle

def pull (E : Bundle M h n) : Bundle M k n where
  mat := E.mat.map (along π)
  det_unit := by rw [det_map]; exact E.det_unit.map _

lemma det_pull (E : Bundle M h n) :
    (E.pull π).determinant = E.determinant.pull π := by
  apply values_injective
  rw [det_values, pull, det_map]
  rfl

lemma degree_pull [NeZero h] [NeZero k] (E : Bundle M h n) :
    (E.pull π).degree = Fintype.card (Sheet π) * E.degree := by
  rw [degree, det_pull, Line.degree_pull, degree]

lemma pull_id (E : Bundle M h n) : E.pull (RingHom.id _) = E := rfl

lemma pull_comp (f : ZMod l →+* ZMod k) (E : Bundle M h n) :
    E.pull (π.comp f) = (E.pull π).pull f := rfl

lemma pull_line (L : Line M h) : (line L).pull π = line (L.pull π) := rfl

lemma pull_twist (E : Bundle M h n) (L : Line M h) :
    (E.twist L).pull π = (E.pull π).twist (L.pull π) := rfl

variable {E : Bundle M h n} {F : Bundle M h m} {X : Matrix m n (Patches M h)}

lemma mor_iff_slices : E.Mor F X ↔ ∀ i,
    (slice X i).map M.hi * slice E.mat i = slice F.mat i * (slice X (i+1)).map M.lo :=
  ⟨Mor.slice_eq, fun h => slice_ext fun i => by
    rw [slice_mul, slice_mul, slice_start, slice_stop, h]⟩

lemma slice_pull (E : Bundle M h n) (i) : slice (E.pull π).mat i = slice E.mat (π i) := rfl

lemma Mor.pull (hx : E.Mor F X) : (E.pull π).Mor (F.pull π) (X.map (along π)) := by
  rw [mor_iff_slices]
  intro i
  change (slice X (π i)).map _ * slice E.mat (π i) =
    slice F.mat (π i) * (slice X (π (i+1))).map _
  rw [map_add, map_one, hx.slice_eq]

lemma Iso.pull (hiso : E.Iso F) : (E.pull π).Iso (F.pull π) :=
  ⟨hiso.card, by obtain ⟨X,hX,oX⟩ := hiso.projects; exact ⟨_,hX.pull π,oX.map _⟩⟩

lemma Spans.pull {L : Line M h} (he : E.Spans L) : (E.pull π).Spans (L.pull π) :=
  fun i r hr => he (π i) r fun _ hx => hr _ (hx.pull π)

lemma Mer.pull (he : E.Mer) : (E.pull π).Mer := by
  obtain ⟨L,hL⟩ := he; exact ⟨_, hL.pull π⟩

end Bundle

end OAI.NumberTheory.Transcendence.FF.Split
