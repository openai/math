module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix
public import OAI.NumberTheory.Transcendence.Torsion.QZ

/-!
# Split coordinates for saturated lattices

`Summand n` consists of an integral basis and a subset thereof.
* `W.over R` is the span after any ring change.
* `W.incl`, `W.coord`, `W.proj` are integer matrices giving split coordinates
  and their projector. `W.Mem x` is defined in arbitrary abelian groups
  as invariance by the projector; in particular `W.tor` uses Q/Z.
* `W.rest`: complement. `W.dual`: annihilator.

See also `Torsion.Lattice` (existence) and `Torsion.WTor`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open Matrix Function

/-- An integral basis with a subset. -/
@[ext] structure Summand (n : Type*) [DecidableEq n] [Fintype n] where
  B : GL n ℤ
  s : Finset n

namespace Summand

variable {n : Type*} [DecidableEq n] [Fintype n]
variable (W : Summand n)

def incl : Matrix n W.s ℤ := W.B.val.submatrix id Subtype.val

def coord : Matrix W.s n ℤ := W.B⁻¹.val.submatrix Subtype.val id

def proj : Matrix n n ℤ := W.incl * W.coord

abbrev rest : Summand n := ⟨W.B, W.sᶜ⟩

abbrev dual : Summand n := ⟨Groups.glDual W.B, W.sᶜ⟩

@[simp] lemma rest_rest : W.rest.rest = W := by simp [rest]
@[simp] lemma dual_dual : W.dual.dual = W := by simp [dual]
lemma rest_dual : W.rest.dual = W.dual.rest := rfl

@[simp] lemma coord_incl : W.coord * W.incl = 1 := by
  rw [coord, incl, ← submatrix_mul _ _ _ _ _ bijective_id, Units.inv_mul,
    submatrix_one _ Subtype.val_injective]

@[simp] lemma coord_proj : W.coord * W.proj = W.coord := by
  rw [proj, ← Matrix.mul_assoc, coord_incl, Matrix.one_mul]

@[simp] lemma proj_incl : W.proj * W.incl = W.incl := by
  rw [proj, Matrix.mul_assoc, coord_incl, Matrix.mul_one]

@[simp] lemma proj_proj : W.proj * W.proj = W.proj :=
  calc W.proj * (W.incl * W.coord)
    _ = W.incl * W.coord := by rw [← Matrix.mul_assoc, proj_incl]

lemma proj_apply (i j : n) :
    W.proj i j = ∑ k ∈ W.s, W.B.val i k * W.B⁻¹.val k j :=
  Finset.sum_attach W.s (fun k => W.B.val i k * W.B⁻¹.val k j)

lemma proj_add_rest : W.proj + W.rest.proj = 1 := by
  ext i j
  rw [Matrix.add_apply, proj_apply, proj_apply]
  exact (Finset.sum_add_sum_compl ..).trans (congrArg (fun M => M i j) W.B.mul_inv)

lemma dual_incl : W.dual.incl = W.rest.coordᵀ := rfl
lemma dual_coord : W.dual.coord = W.rest.inclᵀ := rfl
lemma dual_proj : W.dual.proj = W.rest.projᵀ :=
  (transpose_mul ..).symm

variable {R S M N : Type*} [AddCommGroup M] [AddCommGroup N] [CommRing R] [CommRing S]

def Mem (x : n → M) : Prop := mv W.proj x = x

lemma mem_proj (x : n → M) : W.Mem (mv W.proj x) := by rw [Mem, ← mul_mv, proj_proj]

lemma mem_incl (x : W.s → M) : W.Mem (mv W.incl x) := by rw [Mem, ← mul_mv, proj_incl]

@[simp] lemma coord_mv_incl (x : W.s → M) :
    mv W.coord (mv W.incl x) = x := by rw [← mul_mv, coord_incl, one_mv]

lemma mem_iff_incl {x : n → M} :
    W.Mem x ↔ mv W.incl (mv W.coord x) = x := by rw [← mul_mv]; rfl

lemma mem_iff_exists {x : n → M} : W.Mem x ↔ ∃ y, mv W.incl y = x :=
  ⟨fun h => ⟨_, W.mem_iff_incl.mp h⟩, by rintro ⟨y, rfl⟩; exact W.mem_incl y⟩

lemma mem_iff_rest_proj {x : n → M} :
    W.Mem x ↔ mv W.rest.proj x = 0 := by
  have h : mv W.proj x + mv W.rest.proj x = x := by rw [← add_mv, proj_add_rest, one_mv]
  rw [Mem]
  constructor
  · intro hx
    simpa [hx] using h
  · intro hx
    rwa [hx, add_zero] at h

lemma mem_iff_rest_coord {x : n → M} :
    W.Mem x ↔ mv W.rest.coord x = 0 := by
  rw [mem_iff_rest_proj]
  constructor
  · intro h
    rw [← coord_proj, mul_mv, h, mv_zero]
  · intro h
    rw [proj, mul_mv, h, mv_zero]

lemma mem_iff_B {x : n → M} :
    W.Mem x ↔ ∀ i ∉ W.s, mv W.B⁻¹.val x i = 0 := by
  rw [mem_iff_rest_coord]
  constructor
  · intro h i hi
    exact congrFun h ⟨i, Finset.mem_compl.mpr hi⟩
  · exact fun h => funext (fun i => h i (Finset.mem_compl.mp i.2))

variable {W} in
lemma Mem.map {x : n → M} (h : W.Mem x) (f : M →+ N) : W.Mem (f ∘ x) := by
  rw [Mem, ← mv_intCast_map, h]

lemma mem_map_iff (f : M →+ N) (hf : Injective f) (x : n → M) :
    W.Mem (f ∘ x) ↔ W.Mem x := by
  refine ⟨fun h => ?_, fun h => h.map f⟩
  rw [Mem, ← mv_intCast_map] at h
  exact funext (fun i => hf (congrFun h i))

lemma mem_iff_lift (f : M →+ N) (hf : Surjective f) (y : n → N) :
    W.Mem y ↔ ∃ x : n → M, W.Mem x ∧ f ∘ x = y := by
  constructor
  · intro h
    choose x hx using fun i => hf (y i)
    refine ⟨_, W.mem_proj x, ?_⟩
    rwa [mv_intCast_map, show f ∘ x = y from funext hx]
  · rintro ⟨x, hx, rfl⟩
    exact hx.map f

variable (R M) in
/-- Membership as submodule. -/
def submodule [Module R M] : Submodule R (n → M) where
  carrier := {x | W.Mem x}
  zero_mem' := mv_zero _
  add_mem' := fun {x y} hx hy =>
    show mv W.proj (x+y) = x+y from (mv_add ..).trans (congrArg₂ _ hx hy)
  smul_mem' := fun _ _ hx => (mv_smul ..).trans (congrArg _ hx)

/-- Base change to a ring. -/
def over (R : Type*) [CommRing R] : Submodule R (n → R) :=
  W.submodule R R

/-- Torsion subgroup. -/
def tor : Submodule ZHat (n → QZ) :=
  W.submodule ZHat QZ

lemma mem_over {x : n → R} : x ∈ W.over R ↔ W.Mem x := Iff.rfl
lemma mem_tor {x : n → QZ} : x ∈ W.tor ↔ W.Mem x := Iff.rfl

lemma map_mem_over (f : R →+* S) {x : n → R} (hx : x ∈ W.over R) :
    f ∘ x ∈ W.over S :=
  (W.mem_over.mp hx).map f.toAddMonoidHom

lemma map_mem_over_iff (f : R →+* S) (hf : Injective f) (x : n → R) :
    f ∘ x ∈ W.over S ↔ x ∈ W.over R :=
  W.mem_map_iff f.toAddMonoidHom hf x

variable (R M) in
/-- Coordinate equivalence to tuples indexed by the subset. -/
def coordEquiv [Module R M] : W.submodule R M ≃ₗ[R] (W.s → M) where
  toFun x := mv W.coord x
  invFun y := ⟨_, W.mem_incl y⟩
  map_add' _ _ := mv_add ..
  map_smul' _ _ := mv_smul ..
  left_inv x := Subtype.ext (W.mem_iff_incl.mp x.2)
  right_inv y := W.coord_mv_incl y

lemma finrank_over [StrongRankCondition R] : Module.finrank R (W.over R) = W.s.card := by
  rw [over, (W.coordEquiv R R).finrank_eq, Module.finrank_pi, Fintype.card_coe]

lemma card_over : Nat.card (W.over R) = Nat.card R ^ W.s.card := by
  rw [over, Nat.card_congr (W.coordEquiv R R).toEquiv, Nat.card_fun,
    @Nat.card_eq_fintype_card ↥W.s _, Fintype.card_coe]

lemma over_eq_range :
    W.over R = (W.incl.map (Int.castRingHom R)).mulVecLin.range := by
  ext x
  rw [mem_over, mem_iff_exists, LinearMap.mem_range]
  simp only [Matrix.mulVecLin_apply, ← mv_eq_mulVec, mv_intCast]

lemma over_eq_span :
    W.over R = Submodule.span R (Set.range (W.incl.map (Int.castRingHom R)).col) := by
  rw [over_eq_range, Matrix.range_mulVecLin]

lemma over_int_eq_span : W.over ℤ = Submodule.span ℤ (Set.range W.incl.col) := by
  rw [over_eq_span, show W.incl.map (Int.castRingHom ℤ) = W.incl by ext; simp]

lemma col_mem_over (i : W.s) : (W.incl.map (Int.castRingHom R)).col i ∈ W.over R := by
  rw [over_eq_span]
  exact Submodule.subset_span ⟨i, rfl⟩

lemma col_mem_int (i : W.s) : W.incl.col i ∈ W.over ℤ := by
  rw [over_int_eq_span]
  exact Submodule.subset_span ⟨i, rfl⟩

lemma over_eq_span_map (f : R →+* S) :
    W.over S = Submodule.span S ((fun x => f ∘ x) '' (W.over R : Set (n → R))) := by
  apply le_antisymm
  · rw [over_eq_span, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨_, W.col_mem_over i, by ext; simp⟩
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact W.map_mem_over f hx

lemma over_le_of (f : R →+* S) {V : Submodule S (n → S)}
    (h : ∀ x ∈ W.over R, f ∘ x ∈ V) :
    W.over S ≤ V := by
  rw [W.over_eq_span_map f, Submodule.span_le]
  exact Set.image_subset_iff.mpr h

variable {W} {W' : Summand n}

lemma over_le_map (f : R →+* S) (h : W.over R ≤ W'.over R) : W.over S ≤ W'.over S :=
  W.over_le_of f (fun _ hx => W'.map_mem_over f (h hx))

lemma over_le_map_iff (f : R →+* S) (hf : Injective f) :
    W.over S ≤ W'.over S ↔ W.over R ≤ W'.over R :=
  ⟨fun h x hx => (W'.map_mem_over_iff f hf x).mp (h (W.map_mem_over f hx)), over_le_map f⟩

lemma over_le_iff [CharZero R] : W.over R ≤ W'.over R ↔ W.over ℤ ≤ W'.over ℤ :=
  over_le_map_iff (Int.castRingHom R) Int.cast_injective

lemma over_le [CharZero R] (h : W.over R ≤ W'.over R) : W.over S ≤ W'.over S :=
  over_le_map (Int.castRingHom _) (over_le_iff.mp h)

lemma over_eq [CharZero R] (h : W.over R = W'.over R) : W.over S = W'.over S :=
  le_antisymm (over_le h.le) (over_le h.ge)

lemma over_le_iff_proj :
    W.over ℤ ≤ W'.over ℤ ↔ W'.proj * W.incl = W.incl := by
  rw [over_int_eq_span, Submodule.span_le, Set.range_subset_iff]
  exact ⟨fun h => Matrix.ext (fun i j => congrFun (W'.mem_over.mp (h j)) i),
    fun h j => show W'.Mem _ from funext (fun i => Matrix.ext_iff.mpr h i j)⟩

lemma Mem.mono {x : n → M} (hx : W.Mem x) [CharZero R] (h : W.over R ≤ W'.over R) :
    W'.Mem x := by
  obtain ⟨y, rfl⟩ := W.mem_iff_exists.mp hx
  rw [Mem, ← mul_mv, over_le_iff_proj.mp (over_le_iff.mp h)]

lemma tor_le [CharZero R] (h : W.over R ≤ W'.over R) : W.tor ≤ W'.tor :=
  fun _ hx => (W.mem_tor.mp hx).mono h

lemma tor_eq [CharZero R] (h : W.over R = W'.over R) : W.tor = W'.tor :=
  le_antisymm (tor_le h.le) (tor_le h.ge)

variable (W)

lemma mem_tor_ofZMod {k : ℕ} [NeZero k] (x : n → ZMod k) :
    QZ.ofZMod k ∘ x ∈ W.tor ↔ x ∈ W.over (ZMod k) :=
  W.mem_map_iff _ (QZ.injective_ofZMod k) x

lemma mem_tor_iff_lift (x : n → QZ) :
    x ∈ W.tor ↔ ∃ y ∈ W.over ℚ, QZ.mk ∘ y = x :=
  W.mem_iff_lift QZ.mk QZ.surjective_mk _

lemma mem_over_proj (x : n → R) :
    x ∈ W.over R ↔ W.proj.map (Int.castRingHom R) *ᵥ x = x := by
  rw [← mv_eq_mulVec, mv_intCast]; rfl

lemma mem_over_dual (x : n → R) :
    x ∈ W.over R ↔ ∀ y ∈ W.dual.over R, y ⬝ᵥ x = 0 := by
  rw [mem_over, mem_iff_rest_coord, ← mv_intCast (R := R), mv_eq_mulVec]
  constructor
  · intro hx y hy
    rw [over_eq_range, LinearMap.mem_range] at hy
    obtain ⟨z, rfl⟩ := hy
    rw [dual_incl, transpose_map, Matrix.mulVecLin_apply, Groups.transpose_mulVec_dotProduct,
      hx, dotProduct_zero]
  · intro h
    exact funext fun i => h _ (W.dual.col_mem_over i)

/-- The trivial sublattice. -/
def empty (n : Type*) [DecidableEq n] [Fintype n] : Summand n := ⟨1, ∅⟩

/-- The full lattice. -/
def full (n : Type*) [DecidableEq n] [Fintype n] : Summand n := ⟨1, Finset.univ⟩

@[simp] lemma mem_empty (x : n → M) : (empty n).Mem x ↔ x = 0 := by
  simp [mem_iff_B, empty, funext_iff]

@[simp] lemma mem_full (x : n → M) : (full n).Mem x := by
  simp [mem_iff_B, full]

@[simp] lemma empty_over : (empty n).over R = ⊥ := by ext; simp [mem_over]
@[simp] lemma full_over : (full n).over R = ⊤ := by ext; simp [mem_over]
@[simp] lemma empty_tor : (empty n).tor = ⊥ := by ext; simp [mem_tor]
@[simp] lemma full_tor : (full n).tor = ⊤ := by ext; simp [mem_tor]

end Summand
end OAI.NumberTheory.Transcendence
