module

public import OAI.NumberTheory.Transcendence.Curves.DG.Basic
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Ops

/-! # Shifts and cones in DG calculus

`shiftUp`, `shiftDn`: matrices implementing shift.

`ConeFrame f D` exhibits `D` as a cone; preserved by DG functors.

`DGF.shiftIso`, `DGF.coneIso`: DG functors respect shift and cones.
Natural: `DGF.Natural.shift`, `DGF.Natural.cone`.

`homotopic_zero_iff` criterion via cone.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cell

variable {C C' : Type*} [Category* C] [Category* C']
variable {A B D E : Cell C}

lemma Mat.assoc_of {f : Mat A B} {g : Mat B D} {h : Mat A D} (eq : f ≫ₘ g = h)
    (k : Mat D E) : f ≫ₘ g ≫ₘ k = h ≫ₘ k := by rw [← Mat.assoc, eq]

section Shift

variable (A) (n : ℤ)

def shiftUp : Mat A (A.shift n) := ⟨ZArrow.delta A.X⟩

def shiftDn : Mat (A.shift n) A := ⟨ZArrow.delta A.X⟩

@[simp] lemma shiftUp_f : (shiftUp A n).f = ZArrow.delta A.X := rfl

@[simp] lemma shiftDn_f : (shiftDn A n).f = ZArrow.delta A.X := rfl

@[simp] lemma shiftUp_shiftDn : shiftUp A n ≫ₘ shiftDn A n = Mat.ident A :=
  Mat.ext fun _ _ => ZArrow.delta_comp ..

@[simp] lemma shiftDn_shiftUp : shiftDn A n ≫ₘ shiftUp A n = Mat.ident (A.shift n) :=
  Mat.ext fun _ _ => ZArrow.delta_comp ..

@[simp] lemma shiftUp_shiftDn_assoc (k : Mat A B) : shiftUp A n ≫ₘ shiftDn A n ≫ₘ k = k := by
  rw [← Mat.assoc, shiftUp_shiftDn, Mat.ident_comp]

@[simp] lemma shiftDn_shiftUp_assoc (k : Mat (A.shift n) B) :
    shiftDn A n ≫ₘ shiftUp A n ≫ₘ k = k := by
  rw [← Mat.assoc, shiftDn_shiftUp, Mat.ident_comp]

lemma degree_shiftUp : (shiftUp A n).Degree n := by
  intro i j h
  exact ZArrow.delta_of_ne _ (by rintro rfl; rw [shift_deg] at h; omega)

lemma degree_shiftDn : (shiftDn A n).Degree (-n) := by
  intro i j h
  exact ZArrow.delta_of_ne _ (by rintro rfl; rw [shift_deg] at h; omega)

@[simp] lemma shiftUp_bd : (shiftUp A n).bd = 0 := by
  rw [Mat.bd, (degree_shiftUp A n).ε_eq, Mat.comp_zsmul]
  ext
  simp [Mat.comp_f, ← Finset.smul_sum]

@[simp] lemma shiftDn_bd : (shiftDn A n).bd = 0 := by
  rw [Mat.bd, (degree_shiftDn A n).ε_eq, Mat.comp_zsmul]
  ext
  simp [Mat.comp_f, ← Finset.smul_sum]

variable {A}

lemma shiftUp_shiftMap (f : A ⟶ B) :
    A.shiftUp n ≫ₘ (shiftMap f n).mat = f.mat ≫ₘ B.shiftUp n := by
  ext; simp [Mat.comp_f]

lemma shiftMap_mat (f : A ⟶ B) :
    (shiftMap f n).mat = A.shiftDn n ≫ₘ f.mat ≫ₘ B.shiftUp n := by rw [← shiftUp_shiftMap]; simp

namespace DGF

variable (F G : DGF C C')

lemma map_assoc_of {f : Mat A B} {g : Mat B D} {h : Mat A D} (eq : f ≫ₘ g = h)
    {X} (k : Mat (F.obj D) X) :
    F.map f ≫ₘ F.map g ≫ₘ k = F.map h ≫ₘ k :=
  Mat.assoc_of (by rw [← map_comp, eq]) _

def shiftIso (F : DGF C C') (A : Cell C) (n : ℤ) :
    F.obj (A.shift n) ≅ (F.obj A).shift n where
  hom := (F.map (shiftDn A n) ≫ₘ shiftUp _ n).hom
    (((F.degree (degree_shiftDn A n)).comp (degree_shiftUp _ _)).of_eq (neg_add_cancel _))
    (by simp [Mat.comp_bd, ← F.map_bd])
  inv := (shiftDn _ n ≫ₘ F.map (shiftUp A n)).hom
    (((degree_shiftDn _ _).comp (F.degree (degree_shiftUp A n))).of_eq (neg_add_cancel _))
    (by simp [Mat.comp_bd, ← F.map_bd])
  hom_inv_id := Hom.mat_injective (by simp [← F.map_comp])
  inv_hom_id := Hom.mat_injective (by simp [F.map_assoc_of (shiftUp_shiftDn A n)])

lemma shiftIso_hom_mat : (F.shiftIso A n).hom.mat =
    F.map (shiftDn A n) ≫ₘ shiftUp _ n := rfl

lemma shiftIso_inv_mat : (F.shiftIso A n).inv.mat =
    shiftDn _ n ≫ₘ F.map (shiftUp A n) := rfl

lemma shiftIso_naturality (f : A ⟶ B) :
    F.mapHom (shiftMap f n) ≫ (F.shiftIso B n).hom =
      (F.shiftIso A n).hom ≫ shiftMap (F.mapHom f) n := by
  apply Hom.mat_injective
  simp [shiftIso_hom_mat, shiftMap_mat, F.map_assoc_of (shiftUp_shiftDn B n)]

variable {F G}

lemma Natural.shift {α : ∀ X, F.obj X ⟶ G.obj X} (h : Natural F G α) :
    α (A.shift n) ≫ (G.shiftIso A n).hom = (F.shiftIso A n).hom ≫ shiftMap (α A) n := by
  apply Hom.mat_injective
  simp [shiftIso_hom_mat, shiftMap_mat, Mat.assoc_of (h (shiftDn A n))]

end DGF
end Shift

/-- Exhibiting a cell as a cone. The horizontal differential is visible
in the boundary of the degree-one inclusion `lo`. -/
structure ConeFrame (f : A ⟶ B) (X : Cell C) where
  lo : Mat A X
  hi : Mat B X
  degree_lo : lo.Degree 1
  degree_hi : hi.Degree 0
  bd_lo : lo.bd = f.mat ≫ₘ hi
  bd_hi : hi.bd = 0
  pl : Mat X A
  ph : Mat X B
  degree_pl : pl.Degree (-1)
  degree_ph : ph.Degree 0
  lo_pl : lo ≫ₘ pl = Mat.ident A
  lo_ph : lo ≫ₘ ph = 0
  hi_pl : hi ≫ₘ pl = 0
  hi_ph : hi ≫ₘ ph = Mat.ident B
  total : pl ≫ₘ lo + ph ≫ₘ hi = Mat.ident X

namespace ConeFrame

attribute [simp] bd_lo bd_hi lo_pl lo_ph hi_pl hi_ph total

variable {f : A ⟶ B} {X Y : Cell C} (t : ConeFrame f X)

def map (F : DGF C C') : ConeFrame (F.mapHom f) (F.obj X) where
  lo := F.map t.lo
  hi := F.map t.hi
  degree_lo := F.degree t.degree_lo
  degree_hi := F.degree t.degree_hi
  bd_lo := by rw [← F.map_bd, bd_lo, F.map_comp]; rfl
  bd_hi := by rw [← F.map_bd, bd_hi, F.map_zero]
  pl := F.map t.pl
  ph := F.map t.ph
  degree_pl := F.degree t.degree_pl
  degree_ph := F.degree t.degree_ph
  lo_pl := by simp [← F.map_comp]
  lo_ph := by simp [← F.map_comp]
  hi_pl := by simp [← F.map_comp]
  hi_ph := by simp [← F.map_comp]
  total := by rw [← F.map_comp, ← F.map_comp, ← F.map_add, total, F.map_ident]

lemma expand (m : Mat X Y) :
    t.pl ≫ₘ t.lo ≫ₘ m + t.ph ≫ₘ t.hi ≫ₘ m = m := by
  rw [← Mat.assoc, ← Mat.assoc t.ph, ← Mat.add_comp, t.total, Mat.ident_comp]

lemma preExt {m n : Mat X Y}
    (l : t.lo ≫ₘ m = t.lo ≫ₘ n) (r : t.hi ≫ₘ m = t.hi ≫ₘ n) : m = n := by
  rw [← t.expand m, l, r, t.expand]

def elim (l : Mat A Y) (r : Mat B Y) : Mat X Y := t.pl ≫ₘ l + t.ph ≫ₘ r

@[simp] lemma lo_elim (l : Mat A Y) (r : Mat B Y) : t.lo ≫ₘ t.elim l r = l := by
  simp [elim, Mat.assoc_of t.lo_pl, Mat.assoc_of t.lo_ph]

@[simp] lemma hi_elim (l : Mat A Y) (r : Mat B Y) : t.hi ≫ₘ t.elim l r = r := by
  simp [elim, Mat.assoc_of t.hi_pl, Mat.assoc_of t.hi_ph]

lemma degree_elim {l : Mat A Y} {r : Mat B Y} {n : ℤ} (a : l.Degree (n+1)) (b : r.Degree n) :
    (t.elim l r).Degree n :=
  ((t.degree_pl.comp a).of_eq (show -1+(n+1)=n by omega)).add
    ((t.degree_ph.comp b).of_eq (zero_add n))

lemma lo_bd_pre (m : Mat X Y) :
    t.lo ≫ₘ m.bd = (t.lo ≫ₘ m).bd - f.mat ≫ₘ (t.hi ≫ₘ m).ε 1 := by
  rw [Mat.comp_bd', bd_lo, Mat.comp_ε, t.degree_hi.ε_eq_self, Mat.assoc]

lemma hi_bd_pre (m : Mat X Y) : t.hi ≫ₘ m.bd = (t.hi ≫ₘ m).bd := by simp [Mat.comp_bd]

lemma bd_elim (l : Mat A Y) (r : Mat B Y) :
    (t.elim l r).bd = t.elim (l.bd - f.mat ≫ₘ r.ε 1) r.bd := by
  apply t.preExt
  · rw [lo_bd_pre, lo_elim, hi_elim, lo_elim]
  · rw [hi_bd_pre, hi_elim, hi_elim]

@[simp] lemma bd_pl : t.pl.bd = 0 := by
  apply t.preExt
  · simp [lo_bd_pre]
  · simp [hi_bd_pre]

lemma bd_ph : t.ph.bd = -(t.pl ≫ₘ f.mat) := by
  apply t.preExt
  · simp [lo_bd_pre, Mat.assoc_of t.lo_pl]
  · simp [hi_bd_pre, Mat.assoc_of t.hi_pl]

def ι : B ⟶ X := t.hi.hom t.degree_hi t.bd_hi

@[simp] lemma ι_mat : t.ι.mat = t.hi := rfl

def desc (l : Mat A Y) (r : B ⟶ Y) (d : l.Degree 1) (h : l.bd = f.mat ≫ₘ r.mat) : X ⟶ Y :=
  (t.elim l r.mat).hom (t.degree_elim (n:=0) d r.degree_mat)
    (by rw [bd_elim, h]; simp [elim])

@[simp] lemma lo_desc (l : Mat A Y) (r : B ⟶ Y) (d h) :
    t.lo ≫ₘ (t.desc l r d h).mat = l := t.lo_elim ..

@[simp] lemma hi_desc (l : Mat A Y) (r : B ⟶ Y) (d h) :
    t.hi ≫ₘ (t.desc l r d h).mat = r.mat := t.hi_elim ..

variable (s : ConeFrame f Y)

def «to» (t : ConeFrame f X) (s : ConeFrame f Y) : X ⟶ Y := t.desc s.lo s.ι s.degree_lo s.bd_lo

@[simp] lemma lo_to : t.lo ≫ₘ (t.to s).mat = s.lo := t.lo_desc ..
@[simp] lemma hi_to : t.hi ≫ₘ (t.to s).mat = s.hi := t.hi_desc ..

lemma to_pl : (t.to s).mat ≫ₘ s.pl = t.pl := by
  apply t.preExt
  · simp [Mat.assoc_of (t.lo_to s)]
  · simp [Mat.assoc_of (t.hi_to s)]

lemma to_to : t.to s ≫ s.to t = 𝟙 _ := by
  apply Hom.mat_injective
  rw [Hom.comp_mat, Hom.id_mat]
  apply t.preExt
  · simp [Mat.assoc_of (t.lo_to s)]
  · simp [Mat.assoc_of (t.hi_to s)]

def iso (t : ConeFrame f X) (s : ConeFrame f Y) : X ≅ Y where
  hom := t.to s
  inv := s.to t
  hom_inv_id := t.to_to s
  inv_hom_id := s.to_to t

end ConeFrame

section Cone

variable (f : A ⟶ B)
open ZArrow

def coneLo : Mat A (cone f) :=
  ⟨fun i => Sum.rec (delta A.X i) (fun _ => 0)⟩

def conePl : Mat (cone f) A := ⟨(πCone f).f⟩
def conePh : Mat (cone f) B := ⟨Sum.rec (fun _ _ => 0) (delta B.X)⟩

local notation "inl₀" => @Sum.inl (no_index _) (no_index _)
local notation "inr₀" => @Sum.inr (no_index _) (no_index _)

@[simp] lemma coneLo_f_inl (i j) : (coneLo f).f i (inl₀ j) = delta A.X i j := rfl
@[simp] lemma coneLo_f_inr (i j) : (coneLo f).f i (inr₀ j) = 0 := rfl
@[simp] lemma conePl_f_inl (i j) : (conePl f).f (inl₀ i) j = delta A.X i j := rfl
@[simp] lemma conePl_f_inr (i j) : (conePl f).f (inr₀ i) j = 0 := rfl
@[simp] lemma conePh_f_inl (i j) : (conePh f).f (inl₀ i) j = 0 := rfl
@[simp] lemma conePh_f_inr (i j) : (conePh f).f (inr₀ i) j = delta B.X i j := rfl

lemma degree_coneLo : (coneLo f).Degree 1 := by
  rintro i (j|j) h
  · exact delta_of_ne _ (by rintro rfl; rw [cone_deg_inl] at h; omega)
  · rfl

def coneFrame : ConeFrame f (cone f) where
  lo := coneLo f
  hi := (inCone f).mat
  degree_lo := degree_coneLo f
  degree_hi := (inCone f).degree_mat
  bd_lo := by
    rw [Mat.bd, (degree_coneLo f).ε_eq]; simp only [mul_one, Cx.sign_one, neg_one_smul,
      Mat.comp_neg, sub_neg_eq_add]
    ext i (j|j) <;> simp [Mat.comp_f, Fintype.sum_sum_type]
  bd_hi := (inCone f).mat_bd
  pl := conePl f
  ph := conePh f
  degree_pl := by
    rintro (i|i) j h
    · exact delta_of_ne _ (by rintro rfl; rw [cone_deg_inl] at h; omega)
    · rfl
  degree_ph := by
    rintro (i|i) j h
    · rfl
    · exact delta_of_ne _ (by rintro rfl; rw [cone_deg_inr] at h; omega)
  lo_pl := by ext; simp [Mat.comp_f, Fintype.sum_sum_type]
  lo_ph := by ext; simp [Mat.comp_f, Fintype.sum_sum_type]
  hi_pl := by ext; simp [Mat.comp_f, Fintype.sum_sum_type]
  hi_ph := by ext; simp [Mat.comp_f, Fintype.sum_sum_type]
  total := by ext (i|i) (j|j) <;> simp [Mat.comp_f]

lemma coneFrame_lo : (coneFrame f).lo = coneLo f := rfl
lemma coneFrame_hi : (coneFrame f).hi = (inCone f).mat := rfl
lemma coneFrame_pl : (coneFrame f).pl = conePl f := rfl
lemma coneFrame_ph : (coneFrame f).ph = conePh f := rfl

lemma πCone_mat : (πCone f).mat = conePl f ≫ₘ A.shiftUp 1 := by
  ext i j; exact (comp_delta A.X ((conePl f).f i) j).symm

lemma bd_coneLo : (coneLo f).bd = f.mat ≫ₘ (inCone f).mat := (coneFrame f).bd_lo

section
variable (g : D ⟶ E) (a : A ⟶ D) (b : B ⟶ E) (h : a ≫ g = f ≫ b)

lemma coneLo_coneMap : coneLo f ≫ₘ (coneMap f g a b h).mat = a.mat ≫ₘ coneLo g := by
  ext i (j|j) <;> simp [Mat.comp_f, Fintype.sum_sum_type]

lemma coneHi_coneMap :
    (inCone f).mat ≫ₘ (coneMap f g a b h).mat = b.mat ≫ₘ (inCone g).mat :=
  congrArg Hom.mat (inCone_coneMap f g a b h)

end
end Cone

section Homotopic

theorem homotopic_comp_zero_iff (f : A ⟶ B) (g : B ⟶ D) :
    Homotopic (f ≫ g) 0 ↔ ∃ k : cone f ⟶ D, inCone f ≫ k = g := by
  simp only [Homotopic, Hom.comp_mat, Hom.zero_mat, sub_zero]
  constructor
  · rintro ⟨m,d,h⟩
    exact ⟨(coneFrame f).desc m g d h, Hom.mat_injective ((coneFrame f).hi_desc m g d h)⟩
  · rintro ⟨k,rfl⟩
    exact ⟨coneLo f ≫ₘ k.mat, (degree_coneLo f).comp k.degree_mat, by simp [Mat.comp_bd, bd_coneLo]⟩

theorem homotopic_zero_iff (f : A ⟶ B) :
    Homotopic f 0 ↔ ∃ k : cone (𝟙 A) ⟶ B, inCone (𝟙 A) ≫ k = f := by
  simpa only [Category.id_comp] using homotopic_comp_zero_iff (𝟙 A) f

theorem contractible_cone_id (A : Cell C) : Homotopic (𝟙 (cone (𝟙 A))) 0 := by
  let t := coneFrame (𝟙 A)
  refine ⟨t.ph ≫ₘ t.lo, t.degree_ph.comp t.degree_lo, ?_⟩
  rw [Mat.comp_bd, t.bd_lo, t.bd_ph, t.degree_lo.ε_eq]
  rw [add_comm]
  simp

end Homotopic

namespace DGF

variable (F : DGF C C') (f : A ⟶ B)

def coneIso : F.obj (cone f) ≅ cone (F.mapHom f) :=
  ((coneFrame f).map F).iso (coneFrame (F.mapHom f))

lemma lo_coneIso :
    F.map (coneLo f) ≫ₘ (F.coneIso f).hom.mat = coneLo (F.mapHom f) :=
  ((coneFrame f).map F).lo_to _

lemma hi_coneIso :
    F.map (inCone f).mat ≫ₘ (F.coneIso f).hom.mat = (inCone (F.mapHom f)).mat :=
  ((coneFrame f).map F).hi_to _

@[reassoc] lemma inCone_coneIso :
    F.mapHom (inCone f) ≫ (F.coneIso f).hom = inCone (F.mapHom f) :=
  Hom.mat_injective (F.hi_coneIso f)

lemma coneIso_pl :
    (F.coneIso f).hom.mat ≫ₘ conePl (F.mapHom f) = F.map (conePl f) :=
  ((coneFrame f).map F).to_pl _

@[reassoc] lemma coneIso_πCone :
    (F.coneIso f).hom ≫ πCone (F.mapHom f) =
      F.mapHom (πCone f) ≫ (F.shiftIso A 1).hom := by
  apply Hom.mat_injective
  simp [πCone_mat, shiftIso_hom_mat, Mat.assoc_of (F.coneIso_pl f),
    F.map_assoc_of (shiftUp_shiftDn A 1)]

lemma conePreExt {Y : Cell C'} {m n : Mat (F.obj (cone f)) Y}
    (l : F.map (coneLo f) ≫ₘ m = F.map (coneLo f) ≫ₘ n)
    (r : F.map (inCone f).mat ≫ₘ m = F.map (inCone f).mat ≫ₘ n) : m = n :=
  ((coneFrame f).map F).preExt l r

lemma coneIso_naturality (g : D ⟶ E) (a : A ⟶ D) (b : B ⟶ E) (h : a ≫ g = f ≫ b) :
    F.mapHom (coneMap f g a b h) ≫ (F.coneIso g).hom =
      (F.coneIso f).hom ≫ coneMap _ _ (F.mapHom a) (F.mapHom b)
        (by rw [← mapHom_comp, h, mapHom_comp]) := by
  apply Hom.mat_injective
  rw [Hom.comp_mat, Hom.comp_mat, mapHom_mat]
  apply F.conePreExt f
  · rw [F.map_assoc_of (coneLo_coneMap f g a b h), map_comp, Mat.assoc, lo_coneIso,
      Mat.assoc_of (F.lo_coneIso f), coneLo_coneMap, mapHom_mat]
  · rw [F.map_assoc_of (coneHi_coneMap f g a b h), map_comp, Mat.assoc, hi_coneIso,
      Mat.assoc_of (F.hi_coneIso f), coneHi_coneMap, mapHom_mat]

variable {F} {G : DGF C C'}

lemma Natural.cone {α : ∀ X, F.obj X ⟶ G.obj X} (h : Natural F G α) :
    α (cone f) ≫ (G.coneIso f).hom =
      (F.coneIso f).hom ≫ coneMap _ _ (α A) (α B) (h.comm f).symm := by
  apply Hom.mat_injective
  rw [Hom.comp_mat, Hom.comp_mat]
  apply F.conePreExt f
  · rw [Mat.assoc_of (h (coneLo f)), Mat.assoc, lo_coneIso,
      Mat.assoc_of (F.lo_coneIso f), coneLo_coneMap]
  · rw [Mat.assoc_of (h (inCone f).mat), Mat.assoc, hi_coneIso,
      Mat.assoc_of (F.hi_coneIso f), coneHi_coneMap]

variable (F) {C'' : Type*} [Category* C''] (P : DGF C' C'')

lemma comp_coneIso :
    ((F.comp P).coneIso f).hom =
      P.mapHom (F.coneIso f).hom ≫ (P.coneIso (F.mapHom f)).hom := by
  apply Hom.mat_injective
  change _ = P.map (F.coneIso f).hom.mat ≫ₘ (P.coneIso (F.mapHom f)).hom.mat
  apply (F.comp P).conePreExt f
  · rw [lo_coneIso, comp_map]
    exact ((P.map_assoc_of (F.lo_coneIso f) _).trans (P.lo_coneIso _)).symm
  · rw [hi_coneIso, comp_map]
    exact ((P.map_assoc_of (F.hi_coneIso f) _).trans (P.hi_coneIso _)).symm

lemma comp_shiftIso (n : ℤ) :
    ((F.comp P).shiftIso A n).hom =
      P.mapHom (F.shiftIso A n).hom ≫ (P.shiftIso (F.obj A) n).hom := by
  apply Hom.mat_injective
  simp [shiftIso_hom_mat, P.map_assoc_of (shiftUp_shiftDn (F.obj A) n)]

end DGF
end OAI.NumberTheory.Transcendence.Cell
