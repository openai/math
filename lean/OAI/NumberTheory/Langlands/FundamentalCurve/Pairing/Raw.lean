module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Kit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.EllPointBasic

/-!
# Raw points in the chart

A legwise raw tuple as used for alignment (cf. P3 `att:marks`) doesn't
need any family; we allow any rationalized elliptic points over the
subalgebras whose matched evaluations depend on the individual leg.
These are automatically stable under all the substitutions we will need.

Of course, to *prove* alignment for certain classes, we still need to
construct approximants from families.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open CategoryTheory Forms

variable {k : Type} [Field k] {n m : ℕ} {K L : Kit k}
  {b : Bunch K.G.Z n} {c : Bunch L.G.Z m}

namespace Kit

variable (K) (b : Bunch K.G.Z n)

/-- Subalgebra where matched evaluation only depends on pose `i`. -/
def legAlg (i : Fin n) : Subalgebra k (K.A b) where
  carrier := {a | ∀ ⦃p q : K.Pose n⦄, p i = q i → K.eval b p a = K.eval b q a}
  add_mem' ha hb _ _ h := by rw [map_add, map_add, ha h, hb h]
  mul_mem' ha hb _ _ h := by rw [map_mul, map_mul, ha h, hb h]
  algebraMap_mem' _ _ _ _ := by rw [AlgHom.commutes, AlgHom.commutes]

theorem mem_legAlg (i : Fin n) (a : K.A b) :
    a ∈ K.legAlg b i ↔ ∀ ⦃p q : K.Pose n⦄, p i = q i → K.eval b p a = K.eval b q a :=
  Iff.rfl

/-- As a bundled algebra. -/
abbrev legA (i : Fin n) : CommAlgCat.{0} k := .of k (K.legAlg b i)

/-- Inclusion of leg algebra. -/
def legIncl (i : Fin n) : K.legA b i ⟶ K.A b := CommAlgCat.ofHom (K.legAlg b i).val

variable [Points k]

/-- Single-leg raw points. -/
def leg (i : Fin n) : Submodule ℚ (Phi (K.A b)) :=
  LinearMap.range (Phi.map (K.legIncl b i))

theorem mem_leg (i : Fin n) (a : Phi (K.A b)) :
    a ∈ K.leg b i ↔ ∃ x, Phi.map (K.legIncl b i) x = a :=
  Iff.rfl

/-- A point is single-leg if it is defined over an algebra mapping in whose
evaluations depend only on that leg. -/
theorem mem_leg_of_map (i : Fin n) {R : CommAlgCat.{0} k} (f : R ⟶ K.A b)
    (h : ∀ x ⦃p q : K.Pose n⦄, p i = q i →
      K.eval b p (f x) = K.eval b q (f x)) (x : Phi R) :
    Phi.map f x ∈ K.leg b i := by
  let g : R ⟶ K.legA b i :=
    CommAlgCat.ofHom (f.hom.codRestrict (K.legAlg b i) h)
  exact (K.mem_leg ..).mpr ⟨Phi.map g x, (Phi.map_comp g (K.legIncl b i) x).symm⟩

theorem mem_leg_unary (b : Bunch K.G.Z 1) (i) (a : Phi (K.A b)) :
    a ∈ K.leg b i := by
  rw [← Phi.map_id a]
  refine K.mem_leg_of_map b i (𝟙 _) (fun _ p q h => ?_) _
  have : p = q := funext fun j => (Subsingleton.elim i j) ▸ h
  rw [this]

theorem leg_i_mem (i : Fin n) {a} (ha : a ∈ K.leg b i) : Phi.i a ∈ K.leg b i := by
  obtain ⟨x, rfl⟩ := ha
  exact ⟨_, Phi.map_i (K.legIncl b i) x⟩

/-- Submodule of legwise tuples. -/
def raw : Submodule ℚ (Fin n → Phi (K.A b)) where
  carrier := {f | ∀ i, f i ∈ K.leg b i}
  add_mem' hx hy i := add_mem (hx i) (hy i)
  zero_mem' _ := zero_mem _
  smul_mem' c _ hx i := Submodule.smul_mem _ c (hx i)

theorem mem_raw (f) : f ∈ K.raw b ↔ ∀ i, f i ∈ K.leg b i := Iff.rfl

/-- Space of raw points (leg tuples). -/
abbrev Raw := (K.raw b : Type)

/-- Projection at leg. -/
def proj (i : Fin n) : K.Raw b →ₗ[ℚ] Phi (K.A b) where
  toFun x := x.1 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem proj_apply (i : Fin n) (x : K.Raw b) : K.proj b i x = x.1 i := rfl

/-- Evaluation as a point on the ordinary chart. -/
def total : K.Raw b →ₗ[ℚ] Phi (K.A b) := ∑ i, K.proj b i

theorem total_apply (x : K.Raw b) : K.total b x = ∑ i, x.1 i :=
  LinearMap.sum_apply _ _ _

/-- Turn all points by `i`. -/
def turn : K.Raw b →ₗ[ℚ] K.Raw b where
  toFun x := ⟨fun i => Phi.i (x.1 i), fun i => K.leg_i_mem b i (x.2 i)⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add Phi.i _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => Phi.i.map_smul _ _)

theorem turn_apply (x : K.Raw b) (i) : (K.turn b x).1 i = Phi.i (x.1 i) := rfl

theorem total_turn (x : K.Raw b) : K.total b (K.turn b x) = Phi.i (K.total b x) := by
  rw [total_apply, total_apply, map_sum]; rfl

/-- Insert a point on one leg. -/
def single (i : Fin n) : K.leg b i →ₗ[ℚ] K.Raw b where
  toFun x := ⟨fun j => if j = i then x.1 else 0, by
    intro j
    change (if j = i then _ else _) ∈ K.leg b j
    split
    · subst j; exact x.2
    · exact zero_mem _⟩
  map_add' x y := Subtype.ext (funext fun j => by
    by_cases h : j = i <;> simp [h])
  map_smul' r x := Subtype.ext (funext fun j => by
    by_cases h : j = i <;> simp [h])

theorem single_apply (i : Fin n) (x) (j) :
    (K.single b i x).1 j = if j = i then x.1 else 0 := rfl

@[simp] theorem total_single (i) (x) : K.total b (K.single b i x) = x.1 := by
  simp [total_apply, single_apply]

/-- Unary single-point tuple. -/
def unary (b : Bunch K.G.Z 1) : Phi (K.A b) →ₗ[ℚ] K.Raw b where
  toFun x := ⟨fun _ => x, fun i => K.mem_leg_unary b i x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem unary_apply (b : Bunch K.G.Z 1) (x : Phi (K.A b)) (i) :
    (K.unary b x).1 i = x := rfl

@[simp] theorem total_unary (b : Bunch K.G.Z 1) (x : Phi (K.A b)) :
    K.total b (K.unary b x) = x := by simp [total_apply, unary_apply]

end Kit

namespace Shift

variable (r : Shift K L b c)

theorem legAlg_mem (i) {a} (ha : a ∈ K.legAlg b i) :
    r.f a ∈ L.legAlg c (r.leg i) := by
  intro p q h
  rw [r.eval, r.eval]
  refine congrArg r.wire (ha ?_)
  simp only [Route.act_apply, h]

/-- Restriction to leg rings. -/
def legMap (i) : K.legA b i ⟶ L.legA c (r.leg i) :=
  CommAlgCat.ofHom (((K.legIncl b i) ≫ r.f).hom.codRestrict
    (L.legAlg c (r.leg i)) (fun x => r.legAlg_mem i x.2))

theorem legMap_comp (i) :
    r.legMap i ≫ L.legIncl c (r.leg i) = K.legIncl b i ≫ r.f := rfl

variable [Points k]

theorem leg_mem (i) {x} (hx : x ∈ K.leg b i) :
    Phi.map r.f x ∈ L.leg c (r.leg i) := by
  obtain ⟨x, rfl⟩ := hx
  rw [← Phi.map_comp, ← r.legMap_comp, Phi.map_comp]
  exact ⟨_, rfl⟩

/-- Pull one coordinate to its leg. -/
def rawLeg (i) : K.Raw b →ₗ[ℚ] L.leg c (r.leg i) :=
  ((Phi.map r.f).comp (K.proj b i)).codRestrict _ fun x => r.leg_mem i (x.2 i)

theorem rawLeg_apply (i) (x) :
    (r.rawLeg i x).1 = Phi.map r.f (x.1 i) := rfl

/-- Shift on raw points. -/
def pullRaw : K.Raw b →ₗ[ℚ] L.Raw c :=
  ∑ i, (L.single c (r.leg i)).comp (r.rawLeg i)

theorem pullRaw_eq (x) :
    r.pullRaw x = ∑ i, L.single c (r.leg i) (r.rawLeg i x) :=
  LinearMap.sum_apply _ _ _

theorem pullRaw_apply (x) (j) :
    (r.pullRaw x).1 j =
      ∑ i, if j = r.leg i then Phi.map r.f (x.1 i) else 0 := by
  rw [← Kit.proj_apply, pullRaw_eq, map_sum]
  rfl

theorem total_pullRaw (x) :
    L.total c (r.pullRaw x) = Phi.map r.f (K.total b x) := by
  rw [pullRaw_eq, map_sum, K.total_apply, map_sum]
  simp only [Kit.total_single, rawLeg_apply]

end Shift

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
