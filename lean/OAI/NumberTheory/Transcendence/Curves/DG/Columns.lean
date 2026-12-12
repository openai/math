module

public import OAI.NumberTheory.Transcendence.Curves.DG.Cone

/-!
# Truncated total complexes

Here we totalize `Columns`, i.e., a sequence of cells with consecutive maps
composing to zero. Numbering is cohomological: column i shifts chain degree
by -i. Totalization `tot n` using columns 0 through n inclusive. Differential
is horizontal (columns) + signed vertical.

Characterized by a `Frame` of matrix inclusions `o i` of degree -i and
projections `p i`; for convenience defined in all columns including above
the cutoff. Use `Frame.preExt` to test maps. Frames transport through DG
functors.

Incrementing the cutoff presents the totalization as a cone (`lastIso`).
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Transcendence.Cell

structure Columns (C : Type*) [Category* C] where
  X : ℕ → Cell C
  d (i : ℕ) : X i ⟶ X (i+1)
  dd (i : ℕ) : d i ≫ d (i+1) = 0

namespace Columns

variable {C C' : Type*} [Category* C] [Category* C']
variable {L L' : Columns C} {n m : ℕ} {T U V : Cell C}

@[simp] lemma dd_mat (L : Columns C) (i : ℕ) :
    (L.d i).mat ≫ₘ (L.d (i+1)).mat = 0 := by rw [← Hom.comp_mat, dd, Hom.zero_mat]

@[implicit_reducible] def map (L : Columns C) (F : DGF C C') : Columns C' where
  X i := F.obj (L.X i)
  d i := F.mapHom (L.d i)
  dd _ := by rw [← DGF.mapHom_comp, dd, DGF.mapHom_zero]

@[simp] lemma map_X (F : DGF C C') (i) : (L.map F).X i = F.obj (L.X i) := rfl
@[simp] lemma map_d (F : DGF C C') (i) : (L.map F).d i = F.mapHom (L.d i) := rfl

abbrev layer (L : Columns C) (i : ℕ) := (L.X i).shift (-(i : ℤ))

structure Frame (L : Columns C) (n : ℕ) (T : Cell C) where
  o (i : ℕ) : Mat (L.X i) T
  degree_o (i : ℕ) : (o i).Degree (-(i : ℤ))
  bd_o (i : ℕ) : (o i).bd = (L.d i).mat ≫ₘ o (i+1)
  o_high (i : ℕ) : n < i → o i = 0
  p (i : ℕ) : Mat T (L.X i)
  degree_p (i : ℕ) : (p i).Degree (i : ℤ)
  pair_same (i : ℕ) : i ≤ n → o i ≫ₘ p i = Mat.ident _
  pair_ne (i j : ℕ) : i ≠ j → o i ≫ₘ p j = 0
  total : ∑ i ∈ Finset.range (n+1), p i ≫ₘ o i = Mat.ident _

namespace Frame
variable (t : Frame L n T)

def map (F : DGF C C') : Frame (L.map F) n (F.obj T) where
  o i := F.map (t.o i)
  degree_o i := F.degree (t.degree_o i)
  bd_o i := by rw [← DGF.map_bd, bd_o, DGF.map_comp]; rfl
  o_high i h := by rw [t.o_high i h, DGF.map_zero]
  p i := F.map (t.p i)
  degree_p i := F.degree (t.degree_p i)
  pair_same i h := by rw [← DGF.map_comp, t.pair_same i h, DGF.map_ident]; rfl
  pair_ne i j h := by rw [← DGF.map_comp, t.pair_ne i j h, DGF.map_zero]
  total := by simpa only [DGF.map_sum, DGF.map_comp, DGF.map_ident] using congrArg F.map t.total

@[simp] lemma map_o (F : DGF C C') (i) : (t.map F).o i = F.map (t.o i) := rfl

lemma preExt {f g : Mat T U} (h : ∀ i, t.o i ≫ₘ f = t.o i ≫ₘ g) : f = g := by
  rw [← Mat.ident_comp f, ← Mat.ident_comp g, ← t.total, Mat.sum_comp, Mat.sum_comp]
  simp [h]

lemma preExt_low {f g : Mat T U} (h : ∀ i, i ≤ n → t.o i ≫ₘ f = t.o i ≫ₘ g) : f = g :=
  t.preExt fun i => (le_or_gt i n).elim (h i) (fun hn => by simp [t.o_high i hn])

lemma p_high (i : ℕ) (h : n < i) : t.p i = 0 :=
  t.preExt_low fun j _ => by simp [t.pair_ne j i (by omega)]

lemma ε_o (i : ℕ) (k : ℤ) :
    (t.o i).ε k = Cx.sign ((i : ℤ)*k) • t.o i := by
  rw [(t.degree_o i).ε_eq, neg_mul, Cx.sign_neg]

lemma pre_bd (f : Mat T U) (i : ℕ) :
    t.o i ≫ₘ f.bd = (t.o i ≫ₘ f).bd - (L.d i).mat ≫ₘ t.o (i+1) ≫ₘ f.ε 1 := by
  rw [Mat.comp_bd', bd_o, Mat.assoc]

lemma pre_ε (f : Mat T U) (i : ℕ) (k : ℤ) :
    t.o i ≫ₘ f.ε k =
      Cx.sign ((i : ℤ)*k) • (t.o i ≫ₘ f).ε k := by simp [t.ε_o]

section
variable (f : ∀ i, Mat (L.X i) U)

def elim : Mat T U := ∑ i ∈ Finset.range (n+1), t.p i ≫ₘ f i

lemma o_elim_low (i : ℕ) (hi : i ≤ n) : t.o i ≫ₘ t.elim f = f i := by
  rw [elim, Mat.comp_sum, Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))]
  · rw [Mat.assoc_of (t.pair_same i hi), Mat.ident_comp]
  · intro j _ h
    rw [Mat.assoc_of (t.pair_ne i j h.symm), Mat.zero_comp]

lemma o_elim (h : ∀ i, n < i → f i = 0) (i : ℕ) :
    t.o i ≫ₘ t.elim f = f i :=
  (le_or_gt i n).elim (t.o_elim_low f i) (fun hn => by simp [t.o_high i hn, h i hn])

lemma degree_elim {k : ℤ} (h : ∀ i, (f i).Degree (k - i)) : (t.elim f).Degree k :=
  Mat.degree_sum fun i _ => ((t.degree_p i).comp (h i)).of_eq (by omega)

def desc (high : ∀ i, n < i → f i = 0) (deg : ∀ i, (f i).Degree (-(i : ℤ)))
    (bd : ∀ i, (f i).bd = (L.d i).mat ≫ₘ f (i+1)) : T ⟶ U :=
  let d : (t.elim f).Degree 0 := t.degree_elim f (by simpa only [zero_sub] using deg)
  (t.elim f).hom d (t.preExt fun i => by
    rw [pre_bd, d.ε_eq_self, t.o_elim f high, t.o_elim f high, bd, sub_self, Mat.comp_zero])

lemma o_desc (high deg bd) (i) : t.o i ≫ₘ (t.desc f high deg bd).mat = f i :=
  t.o_elim f high i

end

def project (u : Frame L m U) (h : m ≤ n) : T ⟶ U :=
  t.desc u.o (fun i hi => u.o_high i (h.trans_lt hi)) u.degree_o u.bd_o

@[simp] lemma o_project (u : Frame L m U) (h : m ≤ n) (i) :
    t.o i ≫ₘ (t.project u h).mat = u.o i := by unfold project; rw [o_desc]

@[simp] lemma project_self : t.project t le_rfl = 𝟙 T :=
  Hom.mat_injective (t.preExt fun _ => by simp)

@[simp] lemma project_comp (u : Frame L m U) {l : ℕ} (v : Frame L l V)
    (h : m ≤ n) (g : l ≤ m) :
    t.project u h ≫ u.project v g = t.project v (g.trans h) :=
  Hom.mat_injective (t.preExt fun _ => by rw [Hom.comp_mat, ← Mat.assoc]; simp)

def iso (u : Frame L n U) : T ≅ U where
  hom := t.project u le_rfl
  inv := u.project t le_rfl
  hom_inv_id := by simp
  inv_hom_id := by simp

/-- Inclusion of the top layer. -/
def incl : L.layer n ⟶ T :=
  (shiftDn _ (-(n : ℤ)) ≫ₘ t.o n).hom
    (((degree_shiftDn _ _).comp (t.degree_o n)).of_eq (by omega))
    (by simp [Mat.comp_bd, bd_o, t.o_high (n+1) (by omega)])

lemma incl_mat : t.incl.mat = shiftDn _ (-(n : ℤ)) ≫ₘ t.o n := rfl

/-! ### Adding the last column -/

def boundary : Mat T (L.layer (n+1)) :=
  t.p n ≫ₘ (L.d n).mat ≫ₘ shiftUp _ _

lemma degree_boundary : t.boundary.Degree (-1) :=
  ((t.degree_p n).comp ((L.d n).degree_mat.comp (degree_shiftUp _ _))).of_eq (by omega)

lemma o_boundary_ne {i} (h : i ≠ n) : t.o i ≫ₘ t.boundary = 0 := by
  rw [boundary, Mat.assoc_of (t.pair_ne _ _ h), Mat.zero_comp]

lemma o_boundary : t.o n ≫ₘ t.boundary = (L.d n).mat ≫ₘ shiftUp _ _ := by
  rw [boundary, Mat.assoc_of (t.pair_same _ le_rfl), Mat.ident_comp]

lemma boundary_bd : t.boundary.bd = 0 := by
  apply t.preExt
  intro i
  rw [pre_bd, t.degree_boundary.ε_eq]
  simp only [neg_one_mul, Cx.sign_neg, Cx.sign_one, neg_one_smul, Mat.comp_neg, Mat.comp_zero]
  by_cases h : i = n
  · subst i
    rw [t.o_boundary, t.o_boundary_ne (by omega)]
    rw [Mat.comp_bd, shiftUp_bd]; simp
  rw [t.o_boundary_ne h]
  by_cases k : i+1 = n
  · subst n
    rw [t.o_boundary, ← Mat.assoc, dd_mat]
    simp
  · rw [t.o_boundary_ne k]; simp

def attach : T.shift (-1) ⟶ L.layer (n+1) :=
  (shiftDn _ _ ≫ₘ t.boundary).hom
    (((degree_shiftDn _ _).comp t.degree_boundary).of_eq (by omega))
    (by simp [Mat.comp_bd, boundary_bd])

lemma attach_mat : t.attach.mat = shiftDn _ _ ≫ₘ t.boundary := rfl

section
variable {X : Cell C} (c : ConeFrame t.attach X)

def lower : Mat T X := shiftUp _ _ ≫ₘ c.lo

lemma degree_lower : (t.lower c).Degree 0 :=
  (degree_shiftUp _ _).comp c.degree_lo

lemma bd_lower : (t.lower c).bd = t.boundary ≫ₘ c.hi := by
  rw [lower, Mat.comp_bd, shiftUp_bd, Mat.zero_comp, add_zero,
    c.bd_lo, attach_mat, Mat.assoc, shiftUp_shiftDn_assoc]

def stepO (i : ℕ) : Mat (L.X i) X :=
  if e : i = n+1 then
    e.symm ▸ (shiftUp (L.X (n+1)) _ ≫ₘ c.hi)
  else t.o i ≫ₘ t.lower c

lemma stepO_last : t.stepO c (n+1) = shiftUp _ _ ≫ₘ c.hi := dite_eq_left rfl

lemma stepO_ne {i} (h : i ≠ n+1) :
    t.stepO c i = t.o i ≫ₘ t.lower c := dite_eq_right h

lemma stepO_high (i : ℕ) (h : n+1 < i) : t.stepO c i = 0 := by
  rw [t.stepO_ne c (by omega), t.o_high _ (by omega), Mat.zero_comp]

lemma bd_stepO (i : ℕ) :
    (t.stepO c i).bd = (L.d i).mat ≫ₘ t.stepO c (i+1) := by
  by_cases e : i = n+1
  · subst i
    rw [stepO_last, t.stepO_high c _ (by omega), Mat.comp_bd, shiftUp_bd, c.bd_hi]
    simp only [Mat.comp_zero, Mat.zero_comp, add_zero]
  rw [t.stepO_ne c e, Mat.comp_bd, bd_lower, bd_o, (t.degree_lower c).ε_eq_self,
    ← Mat.assoc]
  by_cases h : i = n
  · subst i
    rw [stepO_last, t.o_boundary, t.o_high _ (by omega), Mat.comp_zero, Mat.zero_comp,
      add_zero, Mat.assoc]
  · rw [t.stepO_ne c (show i+1 ≠ n+1 by omega), t.o_boundary_ne h, Mat.zero_comp, zero_add,
      Mat.assoc]

def stepP (i : ℕ) : Mat X (L.X i) :=
  if e : i = n+1 then
    e.symm ▸ (c.ph ≫ₘ shiftDn (L.X (n+1)) _)
  else c.pl ≫ₘ shiftDn _ _ ≫ₘ t.p i

lemma stepP_last : t.stepP c (n+1) = c.ph ≫ₘ shiftDn _ _ := dite_eq_left rfl

lemma stepP_ne {i} (h : i ≠ n+1) :
    t.stepP c i = c.pl ≫ₘ shiftDn _ _ ≫ₘ t.p i := dite_eq_right h

def push : Frame L (n+1) X where
  o := t.stepO c
  degree_o i := by
    by_cases h : i = n+1
    · subst i; rw [stepO_last]
      exact ((degree_shiftUp _ _).comp c.degree_hi).of_eq (add_zero _)
    · rw [t.stepO_ne c h]
      exact ((t.degree_o i).comp (t.degree_lower c)).of_eq (add_zero _)
  bd_o := t.bd_stepO c
  o_high := t.stepO_high c
  p := t.stepP c
  degree_p i := by
    by_cases h : i = n+1
    · subst i; rw [stepP_last]
      exact (c.degree_ph.comp (degree_shiftDn _ _)).of_eq (by omega)
    · rw [t.stepP_ne c h]
      exact (c.degree_pl.comp ((degree_shiftDn _ _).comp (t.degree_p i))).of_eq (by omega)
  pair_same i hi := by
    by_cases h : i = n+1
    · subst i; rw [stepO_last, stepP_last, Mat.assoc, Mat.assoc_of c.hi_ph, Mat.ident_comp,
        shiftUp_shiftDn]
    · rw [t.stepO_ne c h, t.stepP_ne c h]
      simp [lower, Mat.assoc_of c.lo_pl, t.pair_same i (by omega)]
  pair_ne i j h := by
    by_cases e : i = n+1
    · subst i; rw [stepO_last, t.stepP_ne c h.symm, Mat.assoc, Mat.assoc_of c.hi_pl,
        Mat.zero_comp, Mat.comp_zero]
    rw [t.stepO_ne c e, lower, Mat.assoc, Mat.assoc]
    by_cases k : j = n+1
    · subst j; rw [stepP_last, Mat.assoc_of c.lo_ph]; simp
    rw [t.stepP_ne c k, Mat.assoc_of c.lo_pl]
    simp [t.pair_ne i j h]
  total := by
    rw [Finset.sum_range_succ, stepP_last, stepO_last, Mat.assoc, shiftDn_shiftUp_assoc,
      ← c.total]
    congr 1
    calc
      _ = ∑ i ∈ Finset.range (n+1),
          c.pl ≫ₘ shiftDn _ _ ≫ₘ (t.p i ≫ₘ t.o i) ≫ₘ t.lower c := by
            apply Finset.sum_congr rfl
            intro i hi
            have h := (Finset.mem_range.mp hi).ne
            rw [t.stepP_ne c h, t.stepO_ne c h]; simp
      _ = c.pl ≫ₘ c.lo := by
        rw [← Mat.comp_sum, ← Mat.comp_sum, ← Mat.sum_comp, t.total]
        simp [lower]

end

def step : Frame L (n+1) (cone t.attach) :=
  t.push (coneFrame _)

lemma step_incl : t.step.incl = inCone t.attach := by
  apply Hom.mat_injective
  rw [incl_mat]
  change _ ≫ₘ t.stepO _ _ = _
  rw [stepO_last, shiftDn_shiftUp_assoc]
  rfl

def unshift (T : Cell C) : (T.shift (-1)).shift 1 ≅ T :=
  (shiftAddIso T (-1) 1).symm ≪≫ shiftZeroIso T

lemma unshift_mat (T : Cell C) :
    (unshift T).hom.mat = shiftDn (T.shift (-1)) 1 ≫ₘ shiftDn _ _ := rfl

lemma step_project :
    t.step.project t (Nat.le_succ n) = πCone t.attach ≫ (unshift T).hom := by
  apply Hom.mat_injective
  rw [Hom.comp_mat, πCone_mat, unshift_mat, Mat.assoc, shiftUp_shiftDn_assoc,
      ← coneFrame_pl]
  apply t.step.preExt
  intro i
  rw [o_project]
  change _ = t.stepO _ i ≫ₘ _
  by_cases h : i = n+1
  · subst i
    rw [stepO_last, Mat.assoc, Mat.assoc_of (coneFrame _).hi_pl,
      Mat.zero_comp, Mat.comp_zero, t.o_high _ (Nat.lt_succ_self _)]
  rw [t.stepO_ne _ h, lower]
  simp [Mat.assoc_of (coneFrame _).lo_pl]

variable (v : Frame L (n+1) U)

def lastIso (t : Frame L n T) (v : Frame L (n+1) U) : U ≅ cone t.attach :=
  v.iso t.step

lemma incl_lastIso : v.incl ≫ (t.lastIso v).hom = inCone t.attach := by
  apply Hom.mat_injective
  rw [← t.step_incl, Hom.comp_mat, incl_mat, incl_mat, Mat.assoc]
  change _ ≫ₘ _ ≫ₘ (v.project t.step le_rfl).mat = _
  rw [o_project]

lemma lastIso_proj :
    (t.lastIso v).hom ≫ πCone t.attach ≫ (unshift T).hom =
      v.project t (Nat.le_succ n) := by
  rw [← step_project]
  exact v.project_comp _ _ le_rfl _

/-! ### Maps -/

section
variable (u : Frame L' n U)
    (f : ∀ i, L.X i ⟶ L'.X i)
    (comm : ∀ i, f i ≫ L'.d i = L.d i ≫ f (i+1))

def mapTo (comm : ∀ i, f i ≫ L'.d i = L.d i ≫ f (i+1)) : T ⟶ U :=
  t.desc (fun i => (f i).mat ≫ₘ u.o i)
    (fun i hi => by simp [u.o_high i hi])
    (fun i => ((f i).degree_mat.comp (u.degree_o i)).of_eq (zero_add _))
    (fun i => by rw [Mat.comp_bd, bd_o, Hom.mat_bd, Mat.zero_comp, add_zero,
      ← Mat.assoc, ← Hom.comp_mat, comm, Hom.comp_mat, Mat.assoc])

@[simp] lemma o_mapTo (i : ℕ) :
    t.o i ≫ₘ (t.mapTo u f comm).mat = (f i).mat ≫ₘ u.o i := by
  unfold mapTo
  rw [o_desc]

lemma incl_mapTo :
    t.incl ≫ t.mapTo u f comm = shiftMap (f n) _ ≫ u.incl := by
  apply Hom.mat_injective
  rw [Hom.comp_mat, incl_mat, Mat.assoc, o_mapTo]
  simp [incl_mat, shiftMap_mat]

lemma mapTo_p (i : ℕ) :
    (t.mapTo u f comm).mat ≫ₘ u.p i = t.p i ≫ₘ (f i).mat := by
  apply t.preExt_low
  intro j hj
  rw [Mat.assoc_of (t.o_mapTo u f comm j), Mat.assoc, ← Mat.assoc (t.o j)]
  by_cases h : j = i
  · subst i
    rw [u.pair_same j hj, t.pair_same j hj]
    simp
  rw [u.pair_ne j i h, t.pair_ne j i h]; simp

lemma mapTo_attach :
    shiftMap (t.mapTo u f comm) (-1) ≫ u.attach =
      t.attach ≫ shiftMap (f (n+1)) _ := by
  apply Hom.mat_injective
  simp only [Hom.comp_mat, attach_mat, shiftMap_mat, boundary, Mat.assoc, shiftUp_shiftDn_assoc]
  rw [Mat.assoc_of (t.mapTo_p u f comm n), Mat.assoc,
      ← Mat.assoc (f n).mat, ← Hom.comp_mat, comm, Hom.comp_mat, Mat.assoc]

lemma mapTo_project {T' U' : Cell C} (t' : Frame L m T') (u' : Frame L' m U') (h : m ≤ n) :
    t.mapTo u f comm ≫ u.project u' h =
      t.project t' h ≫ t'.mapTo u' f comm :=
  Hom.mat_injective (t.preExt fun i => by
    rw [Hom.comp_mat, Hom.comp_mat, Mat.assoc_of (t.o_mapTo ..),
      Mat.assoc_of (t.o_project ..), Mat.assoc, o_project, o_mapTo])

lemma mapTo_inv (g : ∀ i, L'.X i ⟶ L.X i)
    (cg : ∀ i, g i ≫ L.d i = L'.d i ≫ g (i+1))
    (e : ∀ i, f i ≫ g i = 𝟙 _) :
    t.mapTo u f comm ≫ u.mapTo t g cg = 𝟙 _ := by
  apply Hom.mat_injective
  apply t.preExt
  intro i
  rw [Hom.comp_mat, Mat.assoc_of (t.o_mapTo ..), Mat.assoc, o_mapTo,
    ← Mat.assoc, ← Hom.comp_mat, e]
  simp

def mapIso (e : ∀ i, L.X i ≅ L'.X i)
    (h : ∀ i, (e i).hom ≫ L'.d i = L.d i ≫ (e (i+1)).hom) : T ≅ U where
  hom := t.mapTo u _ h
  inv := u.mapTo t (fun i => (e i).inv) (fun i => by
    rw [Iso.inv_comp_eq, ← Category.assoc, h]; simp)
  hom_inv_id := mapTo_inv _ _ _ _ _ _ (fun i => (e i).hom_inv_id)
  inv_hom_id := mapTo_inv _ _ _ _ _ _ (fun i => (e i).inv_hom_id)

lemma o_mapIso (e : ∀ i, L.X i ≅ L'.X i) (h) (i) :
    t.o i ≫ₘ (t.mapIso u e h).hom.mat = (e i).hom.mat ≫ₘ u.o i :=
  t.o_mapTo u _ h i

end

def base (L : Columns C) : Frame L 0 (L.X 0) where
  o
    | 0 => Mat.ident _
    | _+1 => 0
  p
    | 0 => Mat.ident _
    | _+1 => 0
  degree_o i := by cases i <;> simp
  bd_o i := by cases i <;> simp
  o_high i := by cases i <;> simp
  degree_p i := by cases i <;> simp
  pair_same i := by cases i <;> simp
  pair_ne i j := by cases i <;> cases j <;> simp
  total := by simp

@[simp] lemma base_o_zero : (base L).o 0 = Mat.ident _ := rfl

def baseIso (t : Frame L 0 T) : T ≅ L.X 0 :=
  t.iso (base L)

@[simp] lemma baseIso_inv (t : Frame L 0 T) : t.baseIso.inv.mat = t.o 0 := by
  change ((base L).project t le_rfl).mat = _
  simpa using (base L).o_project t le_rfl 0

lemma baseIso_naturality (t : Frame L 0 T) (u : Frame L' 0 U)
    (f : ∀ i, L.X i ⟶ L'.X i) (h) :
    t.mapTo u f h ≫ u.baseIso.hom = t.baseIso.hom ≫ f 0 := by
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq]
  exact Hom.mat_injective (by simp)

end Frame

theorem exists_frame (L : Columns C) (n : ℕ) :
    ∃ T, Nonempty (Frame L n T) := by
  induction n with
  | zero => exact ⟨_, ⟨Frame.base L⟩⟩
  | succ n ih =>
    obtain ⟨T, ⟨t⟩⟩ := ih
    exact ⟨_, ⟨t.step⟩⟩

def tot (L : Columns C) (n : ℕ) : Cell C := (L.exists_frame n).choose

def frame (L : Columns C) (n : ℕ) : Frame L n (L.tot n) :=
  (L.exists_frame n).choose_spec.some

end Columns

/-! ## Totalizing a sequence of DG functors -/

structure ColumnsDG (C C' : Type*) [Category* C] [Category* C'] where
  F : ℕ → DGF C C'
  d (i : ℕ) (X : Cell C) : (F i).obj X ⟶ (F (i+1)).obj X
  natural (i : ℕ) : DGF.Natural (F i) (F (i+1)) (d i)
  dd (i : ℕ) (X : Cell C) : d i X ≫ d (i+1) X = 0

namespace ColumnsDG

variable {C C' : Type*} [Category* C] [Category* C']
variable (K : ColumnsDG C C') (n : ℕ) {X Y Z : Cell C}

@[implicit_reducible] def col (X : Cell C) : Columns C' where
  X i := (K.F i).obj X
  d i := K.d i X
  dd i := K.dd i X

-- local simp only, to stabilize dependent contexts
lemma col_X (i : ℕ) : (K.col X).X i = (K.F i).obj X := rfl
lemma col_d (i : ℕ) : (K.col X).d i = K.d i X := rfl

abbrev frame (X : Cell C) := (K.col X).frame n

def act (m : Mat X Y) : Mat ((K.col X).tot n) ((K.col Y).tot n) :=
  (K.frame n X).elim (fun i => (K.F i).map (m.ε i) ≫ₘ (K.frame n Y).o i)

lemma o_act (i : ℕ) (m : Mat X Y) :
    (K.frame n X).o i ≫ₘ K.act n m = (K.F i).map (m.ε i) ≫ₘ (K.frame n Y).o i :=
  (K.frame n X).o_elim _ (fun j h => by simp [(K.frame n Y).o_high j h]) i

lemma o_act_ε (i : ℕ) (m : Mat X Y) (k : ℤ) :
    (K.frame n X).o i ≫ₘ (K.act n m).ε k =
      (K.F i).map ((m.ε i).ε k) ≫ₘ (K.frame n Y).o i := by
  rw [(K.frame n X).pre_ε, o_act, Mat.comp_ε, (K.frame n Y).ε_o,
    DGF.map_ε _ _ k, Mat.comp_zsmul, Cx.sign_smul_sign_smul]

lemma act_bd (m : Mat X Y) : K.act n m.bd = (K.act n m).bd := by
  apply (K.frame n X).preExt
  intro i
  rw [o_act, (K.frame n X).pre_bd, o_act, o_act_ε, Nat.cast_add, Nat.cast_one,
    Mat.ε_add, Mat.ε_self]
  rw [Mat.comp_bd, Columns.Frame.bd_o, Columns.Frame.ε_o, ← DGF.map_bd, Mat.ε_bd]
  rw [col_d, col_d, Mat.assoc_of (K.natural i (m.ε i)), Mat.assoc]
  rw [add_sub_cancel_left, DGF.map_zsmul, Mat.zsmul_comp, Mat.comp_zsmul, mul_one,
    Cx.sign_smul_sign_smul]

@[implicit_reducible] def total : DGF C C' where
  obj X := (K.col X).tot n
  map := K.act n
  degree {X Y} _ _ h := (K.frame n X).degree_elim _ (fun i =>
    (((K.F i).degree (h.ε i)).comp ((K.frame n Y).degree_o i)).of_eq (by omega))
  map_ident X := (K.frame n X).preExt fun i => by simp [o_act]
  map_comp {X} _ _ f g := (K.frame n X).preExt fun i => by
    rw [o_act, Mat.assoc_of (K.o_act n i f), Mat.assoc, o_act, Mat.comp_ε, DGF.map_comp,
      Mat.assoc]
  map_add {X} _ f g := (K.frame n X).preExt fun i => by
    simp only [o_act, Mat.comp_add, Mat.add_ε, Mat.add_comp, DGF.map_add]
  map_bd := K.act_bd n

lemma o_map (i : ℕ) (m : Mat X Y) :
    (K.frame n X).o i ≫ₘ (K.total n).map m =
      (K.F i).map (m.ε i) ≫ₘ (K.frame n Y).o i := o_act ..

lemma mapHom (f : X ⟶ Y) :
    (K.total n).mapHom f = (K.frame n X).mapTo (K.frame n Y)
      (fun i => (K.F i).mapHom f) (fun i => DGF.Natural.comm (K.natural i) f) := by
  apply Hom.mat_injective
  apply (K.frame n X).preExt
  intro i
  rw [Columns.Frame.o_mapTo, DGF.mapHom_mat, o_map, Hom.mat_ε, DGF.mapHom_mat]

lemma natural_project (l : ℕ) (h : l ≤ n) :
    DGF.Natural (K.total n) (K.total l)
      (fun X => (K.frame n X).project (K.frame l X) h) := by
  intro X Y m
  apply (K.frame n X).preExt
  intro i
  rw [Mat.assoc_of (K.o_map n i m), Mat.assoc, Columns.Frame.o_project,
    ← Mat.assoc ((K.frame _ _).o i), Columns.Frame.o_project, o_map]

lemma natural_mapTo (L : ColumnsDG C C')
    (f : ∀ X i, (K.F i).obj X ⟶ (L.F i).obj X)
    (comm : ∀ X i, f X i ≫ L.d i X = K.d i X ≫ f X (i+1))
    (nat : ∀ i, DGF.Natural (K.F i) (L.F i) (fun X => f X i)) :
    DGF.Natural (K.total n) (L.total n)
      (fun X => (K.frame n X).mapTo (L.frame n X) (f X) (comm X)) := by
  intro X Y m
  apply (K.frame n X).preExt
  intro i
  rw [Mat.assoc_of (K.o_map n i m), Mat.assoc, Columns.Frame.o_mapTo,
    Mat.assoc_of ((K.frame n X).o_mapTo ..), Mat.assoc, o_map,
    Mat.assoc_of (nat i (m.ε i)), Mat.assoc]

lemma natural_baseIso :
    DGF.Natural (K.F 0) (K.total 0) (fun X => (K.frame 0 X).baseIso.inv) := by
  intro X Y m
  rw [Columns.Frame.baseIso_inv, Columns.Frame.baseIso_inv, o_map, Nat.cast_zero, Mat.ε_zero]

end ColumnsDG
end OAI.NumberTheory.Transcendence.Cell
