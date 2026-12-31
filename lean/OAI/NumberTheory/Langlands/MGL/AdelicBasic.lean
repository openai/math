module

public import OAI.NumberTheory.Langlands.AdeleBasic
public import OAI.NumberTheory.Langlands.Uniformizer
public import OAI.NumberTheory.Langlands.MaxK

/-!
# Adelic GL

Rational inclusion and projections; assembly and single places; standard maximal compact;
finite level groups.
-/

@[expose] public section

noncomputable section

open NumberField Filter Topology Matrix

namespace OAI.NumberTheory.Langlands.MGL

open Langlands

variable {n : ℕ} {F : Type} [Field F] [NumberField F]

/-- Rational inclusion. -/
def rat : MGL n F →* MGL n (Adele F) :=
  GeneralLinearGroup.map (algebraMap F (Adele F))

@[simp]
lemma val_rat_apply (g : MGL n F) (i j : Fin n) :
    (rat g).val i j = algebraMap F _ (g.val i j) := rfl

lemma rat_injective : Function.Injective (rat : MGL n F → MGL n (Adele F)) := by
  intro g h e
  exact Units.ext (Matrix.ext fun i j ↦ (algebraMap F (Adele F)).injective
    (congrArg (fun x ↦ x.val i j) e))

/-- Evaluation at one place. -/
def eval (v : Place F) : MGL n (Adele F) →* MGL n v.Comp :=
  GeneralLinearGroup.map (Adele.eval v).toRingHom

@[simp]
lemma val_eval_apply (v : Place F) (g : MGL n (Adele F)) (i j : Fin n) :
    (eval v g).val i j = g.val i j v := rfl

lemma ext_eval {g h : MGL n (Adele F)} (e : ∀ v : Place F, eval v g = eval v h) :
    g = h :=
  Units.ext (Matrix.ext fun i j ↦ DFunLike.ext _ _ fun v ↦
    congrArg (fun x ↦ x.val i j) (e v))

@[fun_prop]
lemma continuous_eval (v : Place F) : Continuous (eval v (n := n)) := by
  have h : Continuous (fun g : MGL n (Adele F) ↦ (eval v g).val) :=
    continuous_matrix fun i j ↦ (Adele.continuous_eval v).comp
      (show Continuous (fun g : MGL n (Adele F) ↦ g.val i j) by fun_prop)
  exact Units.continuous_iff.mpr ⟨h, by simp_rw [← map_inv]; exact h.comp continuous_inv⟩

private lemma eventually_entries (g : MGL n (Adele F)) :
    ∀ᶠ v : FinPlace F in cofinite, ∀ i j, ‖(eval (v : Place F) g).val i j‖ ≤ 1 := by
  simp only [eventually_all]
  exact fun i j ↦ Place.eventually_iff_finite.mp (g.val i j).eventually

lemma eventually_maxK (g : MGL n (Adele F)) :
    ∀ᶠ v : Place F in cofinite, eval v g ∈ maxK n v.Comp := by
  rw [Place.eventually_iff_finite]
  filter_upwards [eventually_entries g, eventually_entries g⁻¹] with v h h'
  exact mem_maxK_iff.mpr ⟨h, by rwa [← map_inv]⟩

def assembleVal (g : ∀ v : Place F, MGL n v.Comp)
    (h : ∀ᶠ v in cofinite, g v ∈ maxK n v.Comp) : Matrix (Fin n) (Fin n) (Adele F) :=
  of fun i j ↦ ⟨fun v ↦ (g v).val i j, Place.eventually_iff_finite.mpr <| by
    filter_upwards [Place.eventually_iff_finite.mp h] with v hv
    exact norm_le_one_of_mem_maxK hv i j⟩

lemma assembleVal_mul_eq_one (g g' : ∀ v : Place F, MGL n v.Comp)
    (h h') (e : ∀ v, (g v).val * (g' v).val = 1) :
    assembleVal g h * assembleVal g' h' = 1 := by
  refine Matrix.ext fun i j ↦ DFunLike.ext _ _ fun v ↦ ?_
  let f := (Adele.eval v).toRingHom.mapMatrix (m := Fin n)
  change f (_ * _) i j = f 1 i j
  rw [map_mul, map_one]
  exact congrArg (fun A ↦ A i j) (e v)

/-- Assembly from local GL elements, almost everywhere standard. -/
def assemble (g : ∀ v : Place F, MGL n v.Comp)
    (h : ∀ᶠ v in cofinite, g v ∈ maxK n v.Comp) : MGL n (Adele F) where
  val := assembleVal g h
  inv := assembleVal (fun v ↦ (g v)⁻¹) (h.mono fun _ ↦ Subgroup.inv_mem _)
  val_inv := assembleVal_mul_eq_one _ _ _ _ fun v ↦ (g v).val_inv
  inv_val := assembleVal_mul_eq_one _ _ _ _ fun v ↦ (g v).inv_val

@[simp]
lemma eval_assemble (g : ∀ v : Place F, MGL n v.Comp) (h) (v : Place F) :
    eval v (assemble g h) = g v := Units.ext rfl

open Classical in
/-- Inclusion of one local factor. -/
def single (v : Place F) : MGL n v.Comp →* MGL n (Adele F) where
  toFun g := assemble (Pi.mulSingle v g) (by
    filter_upwards [eventually_cofinite_ne v] with w h
    rw [Pi.mulSingle_eq_of_ne h]
    exact Subgroup.one_mem _)
  map_one' := ext_eval fun w ↦ by simp
  map_mul' g h := ext_eval fun w ↦ by simp [Pi.mulSingle_mul]

@[simp]
lemma eval_single (v : Place F) (g : MGL n v.Comp) :
    eval v (single v g) = g := by
  classical
  change eval _ (assemble _ _) = _
  rw [eval_assemble, Pi.mulSingle_eq_same]

@[simp]
lemma eval_single_of_ne {v w : Place F} (h : w ≠ v) (g : MGL n v.Comp) :
    eval w (single v g) = 1 := by
  classical
  change eval _ (assemble _ _) = _
  rw [eval_assemble, Pi.mulSingle_eq_of_ne h]

@[fun_prop]
lemma continuous_single (v : Place F) : Continuous (single v (n := n)) := by
  have he (g : MGL n v.Comp) (i j : Fin n) :
      (single v g).val i j = (1 : MGL n (Adele F)).val i j +
        Adele.single v (g.val i j - (1 : MGL n v.Comp).val i j) := by
    refine DFunLike.ext _ _ fun w ↦ ?_
    change (eval w (single v g)).val i j = (eval w 1).val i j + Adele.single v _ w
    by_cases h : w = v
    · subst w; rw [eval_single, map_one, Adele.single_same, add_sub_cancel]
    rw [eval_single_of_ne h, map_one, Adele.single_of_ne h, add_zero]

  have h : Continuous (fun g : MGL n v.Comp ↦ (single v g).val) := by
    refine continuous_matrix fun i j ↦ ?_
    simp_rw [he]
    fun_prop
  exact Units.continuous_iff.mpr ⟨h, by simp_rw [← map_inv]; exact h.comp continuous_inv⟩

/-- Product subgroup, intersected with adelic GL. -/
def boxSubgroup (s : ∀ v : Place F, Subgroup (MGL n v.Comp)) :
    Subgroup (MGL n (Adele F)) where
  carrier := {g | ∀ v, eval v g ∈ s v}
  one_mem' v := by rw [map_one]; exact Subgroup.one_mem _
  mul_mem' hg hh v := by rw [map_mul]; exact (s v).mul_mem (hg v) (hh v)
  inv_mem' hg v := by rw [map_inv]; exact (s v).inv_mem (hg v)

variable (n F)

/-- Standard maximal compact. -/
def adelK : Subgroup (MGL n (Adele F)) :=
  boxSubgroup fun v ↦ maxK n v.Comp

variable {F}

/-- Local level compact; trivial at infinite places. -/
def levelAt (m : ℕ) : (v : Place F) → Subgroup (MGL n v.Comp)
  | .finite v =>
    if m = 0 then ⊥ else congrK n v.Comp (ordInt (m : v.Comp)).toNat
  | .infinite _ => ⊥

variable (F)

/-- Level subgroup modulo `m`, trivial at infinite places. -/
def levelK (m : ℕ) : Subgroup (MGL n (Adele F)) :=
  boxSubgroup (levelAt n m)

/-- Archimedean factors. -/
abbrev ArchGL := ∀ v : InfinitePlace F, MGL n v.Comp

/-- Finite factors. -/
def FinGL : Subgroup (MGL n (Adele F)) :=
  ⨅ v : InfinitePlace F, (eval v.toPlace).ker

variable {n F}

lemma mem_adelK {g : MGL n (Adele F)} :
    g ∈ adelK n F ↔ ∀ v : Place F, eval v g ∈ maxK n v.Comp := Iff.rfl

lemma mem_levelK {g : MGL n (Adele F)} {m : ℕ} :
    g ∈ levelK n F m ↔ ∀ v : Place F, eval v g ∈ levelAt n m v := Iff.rfl

lemma mem_finGL {g : MGL n (Adele F)} :
    g ∈ FinGL n F ↔ ∀ v : InfinitePlace F, eval v.toPlace g = 1 :=
  Subgroup.mem_iInf

lemma levelK_le_finGL (m : ℕ) :
    levelK n F m ≤ FinGL n F :=
  fun _ h ↦ mem_finGL.mpr fun v ↦ mem_levelK.mp h v.toPlace

/-- Projection at infinity. -/
def arch : MGL n (Adele F) →* ArchGL n F where
  toFun g v := eval v.toPlace g
  map_one' := funext fun _ ↦ map_one _
  map_mul' _ _ := funext fun _ ↦ map_mul _ _ _

def archFamily (g : ArchGL n F) : (v : Place F) → MGL n v.Comp
  | .finite _ => 1
  | .infinite v => g v

/-- Inclusion at infinity. -/
def ofArch : ArchGL n F →* MGL n (Adele F) where
  toFun g := assemble (archFamily g) (Place.eventually_iff_finite.mpr
    (Eventually.of_forall fun v ↦ (maxK n v.Comp).one_mem))
  map_one' := ext_eval fun v ↦ by rw [eval_assemble, map_one]; cases v <;> rfl
  map_mul' _ _ := ext_eval fun v ↦ by
    rw [map_mul, eval_assemble, eval_assemble, eval_assemble]
    cases v
    · exact (one_mul _).symm
    · rfl

@[simp]
lemma arch_apply (g : MGL n (Adele F)) (v : InfinitePlace F) :
    arch g v = eval v.toPlace g := rfl

@[simp]
lemma eval_ofArch_finite (g : ArchGL n F) (v : FinPlace F) :
    eval v.toPlace (ofArch g) = 1 := rfl

@[simp]
lemma eval_ofArch_infinite (g : ArchGL n F) (v : InfinitePlace F) :
    eval v.toPlace (ofArch g) = g v := rfl

@[simp]
lemma arch_ofArch (g : ArchGL n F) : arch (ofArch g) = g := rfl

variable (n) in
/-- Subgroup trivial at the places in `s`. -/
def away (s : Set (Place F)) : Subgroup (MGL n (Adele F)) :=
  ⨅ v ∈ s, (eval v).ker

lemma mem_away {g : MGL n (Adele F)} {s : Set (Place F)} :
    g ∈ away n s ↔ ∀ v ∈ s, eval v g = 1 := by
  simp [away]

end OAI.NumberTheory.Langlands.MGL
