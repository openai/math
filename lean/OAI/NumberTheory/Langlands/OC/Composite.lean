module

public import OAI.NumberTheory.Langlands.OC.Persistent
import OAI.NumberTheory.Langlands.OC.Divisor.DivisorMap
import OAI.NumberTheory.Langlands.OC.Space.SpaceRank

/-!
# Slicing ordinary data

For composite coordinate scales in the ordinary data persistence
theorem (Paper 1). Notation: composite scale `t` of scales `s i`
over ultrafilter `U`.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections


variable {I : Type} {U : UFrame I} {s : I → Scale}
local notation "t" => Scale.sigma U s

private theorem limit_limits {f : (t).ι → ℝ} {g : I → ℝ} {a : ℝ}
    (hf : Tendsto f (t).U (𝓝 a))
    (hg : ∀ᶠ i in U.f, Tendsto (fun j => f ⟨i,j⟩) (s i).U (𝓝 (g i))) :
    Tendsto g U.f (𝓝 a) := by
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.mpr ?_
  intro r hr
  have h : ∀ᶠ i in U.f, ∀ᶠ j in (s i).U, f ⟨i,j⟩ ∈ Metric.closedBall a r :=
    hf (Metric.closedBall_mem_nhds a hr)
  filter_upwards [hg, h] with i hi hf'
  exact Metric.isClosed_closedBall.mem_of_tendsto hi hf'

variable {F E : LField} {X Y Z W : Space (Scale.sigma U s)}

namespace Divisor

variable {m n : Divisor (Scale.sigma U s) F}
variable {x y : ∀ i, Divisor (s i) F} {d : Raw (Scale.sigma U s) F}

abbrev sliceRaw (d : Raw t F) (i : I) : Raw (s i) F :=
  fun j => d ⟨i,j⟩

theorem Valid.slice (h : Valid d) :
    ∀ᶠ i in U.f, Valid (sliceRaw d i) := by
  have h1 : ∀ᶠ i in U.f, ∀ᶠ j in (s i).U,
      Raster ((s i).K j) (sliceRaw d i j) := h.raster
  obtain ⟨c, hc⟩ := h.bound
  change ∀ᶠ i in U.f, ∀ᶠ j in (s i).U, total |sliceRaw d i j| ≤ c at hc
  exact (h1.and hc).mono fun _ ⟨r, b⟩ => ⟨r, c, b⟩

/-- A slicing choice, independent up to vanishing mass in the outer limit. -/
def Slices (m : Divisor t F) (x : ∀ i, Divisor (s i) F) : Prop :=
  ∃ d, m.Rep d ∧ ∀ᶠ i in U.f, (x i).Rep (sliceRaw d i)

theorem Rep.slices (h : m.Rep d) : Slices m (fun i => of (sliceRaw d i)) :=
  ⟨d, h, h.valid.slice.mono fun _ hi => hi.isRep⟩

theorem exists_slices (m : Divisor t F) : ∃ x, m.Slices x := ⟨_, m.isRep.slices⟩

namespace Slices

theorem zero : (0 : Divisor t F).Slices (fun _ => 0) :=
  ⟨0, Rep.zero, .of_forall fun _ => Rep.zero⟩

theorem add (h : m.Slices x) (k : n.Slices y) :
    (m+n).Slices (fun i => x i + y i) := by
  obtain ⟨_, hm, hx⟩ := h
  obtain ⟨_, hn, hy⟩ := k
  exact ⟨_, hm.add hn, (hx.and hy).mono fun _ he => he.1.add he.2⟩

theorem neg (h : m.Slices x) : (-m).Slices (fun i => -x i) := by
  obtain ⟨_, hm, hx⟩ := h
  exact ⟨_, hm.neg, hx.mono fun _ he => he.neg⟩

theorem sup (h : m.Slices x) (k : n.Slices y) :
    (m ⊔ n).Slices (fun i => x i ⊔ y i) := by
  obtain ⟨_, hm, hx⟩ := h
  obtain ⟨_, hn, hy⟩ := k
  exact ⟨_, hm.sup hn, (hx.and hy).mono fun _ he => he.1.sup he.2⟩

theorem inf (h : m.Slices x) (k : n.Slices y) :
    (m ⊓ n).Slices (fun i => x i ⊓ y i) := by
  obtain ⟨_, hm, hx⟩ := h
  obtain ⟨_, hn, hy⟩ := k
  exact ⟨_, hm.inf hn, (hx.and hy).mono fun _ he => he.1.inf he.2⟩

theorem pull (h : m.Slices x) (le : F ≤ E) :
    (m.pull le).Slices (fun i => (x i).pull le) := by
  obtain ⟨_, hm, hx⟩ := h
  exact ⟨_, hm.map _, hx.mono fun _ he => he.map _⟩

theorem single (v : Place F) (a : ℝ) :
    (Divisor.single t v a).Slices (fun i => .single (s i) v a) :=
  ⟨_, rep_single .., .of_forall fun _ => rep_single ..⟩

theorem degree (h : m.Slices x) :
    Tendsto (fun i => (x i).deg) U.f (𝓝 m.deg) := by
  obtain ⟨_, hm, hx⟩ := h
  exact limit_limits hm.deg (hx.mono fun _ he => he.deg)

end Slices
end Divisor

open Function

/-- Slice a composite-scale space. Basis embeds, bijectively often.
No space dimension control required off a large set. -/
structure Space.Slice (X : Space t) where
  space (i : I) : Space (s i)
  grade (i : I) : (space i).grade = X.grade
  basis (i : I) (j : (s i).ι) : (space i).basis j → X.basis ⟨i,j⟩
  injective (i : I) (j : (s i).ι) : Injective (basis i j)
  eventually : ∀ᶠ i in U.f, ∀ᶠ j in (s i).U, Bijective (basis i j)

set_option backward.isDefEq.respectTransparency.types false in
theorem Space.has_slice (X : Space t) : Nonempty X.Slice := by
  classical
  obtain ⟨C, hC⟩ := X.bound
  let ok (k : (t).ι) := Fintype.card (X.basis k) ≤ C * (t).K k ^ X.grade
  let b (k : (t).ι) := {x : X.basis k // ok k}
  let (k : (t).ι) : Fintype (b k) := Fintype.ofFinite _
  let Y (i : I) : Space (s i) :=
    { grade := X.grade
      basis := fun j => b ⟨i,j⟩
      bound := by
        refine ⟨C, .of_forall fun j => ?_⟩
        by_cases h : ok ⟨i,j⟩
        · exact (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans h
        · have : IsEmpty (b ⟨i,j⟩) := ⟨fun x => h x.prop⟩
          rw [Fintype.card_eq_zero]
          exact Nat.zero_le _ }
  refine ⟨⟨Y, fun _ => rfl, fun _ _ => Subtype.val, fun _ _ => Subtype.val_injective, ?_⟩⟩
  change ∀ᶠ i in U.f, ∀ᶠ j in (s i).U, ok ⟨i,j⟩ at hC
  exact hC.mono fun _ hi => hi.mono fun _ hj => ⟨Subtype.val_injective, fun x => ⟨⟨x,hj⟩, rfl⟩⟩

namespace Space.Slice

abbrev unit : (Space.unit t).Slice where
  space i := .unit (s i)
  grade _ := rfl
  basis _ _ := id
  injective _ _ := injective_id
  eventually := .of_forall fun _ => .of_forall fun _ => bijective_id

variable (x : X.Slice) (y : Y.Slice) (z : Z.Slice)

abbrev tensor : (X.tensor Y).Slice where
  space i := (x.space i).tensor (y.space i)
  grade i := congrArg₂ (· + ·) (x.grade i) (y.grade i)
  basis i j := Prod.map (x.basis i j) (y.basis i j)
  injective i j := (x.injective i j).prodMap (y.injective i j)
  eventually := by
    filter_upwards [x.eventually, y.eventually] with i hx hy
    exact (hx.and hy).mono fun _ h => h.1.prodMap h.2

set_option backward.isDefEq.respectTransparency.types false in
theorem rank : Tendsto (fun i => (x.space i).rank) U.f (𝓝 X.rank) := by
  apply limit_limits X.tendsto_rank
  filter_upwards [x.eventually] with i hi
  refine (x.space i).tendsto_rank.congr' ?_
  filter_upwards [hi] with j hj
  rw [x.grade i, Fintype.card_congr (Equiv.ofBijective _ hj)]
  rfl

abbrev matrix (M : Mat X Y F) (i : I) : Mat (x.space i) (y.space i) F :=
  fun j => (M ⟨i,j⟩).submatrix (y.basis i j) (x.basis i j)

theorem budget {M : Mat X Y F} {m} (h : M.Budget m) :
    ∃ d, m.Slices d ∧ ∀ᶠ i in U.f, (x.matrix y M i).Budget (d i) := by
  obtain ⟨e, he, hf⟩ := h.witness
  refine ⟨_, he.slices, ?_⟩
  have g : ∀ᶠ i in U.f, (x.matrix y M i).Fits (Divisor.sliceRaw e i) := by
    unfold Mat.Fits
    change ∀ᶠ i in U.f, ∀ᶠ j in (s i).U, ∀ (v : Place F) b a,
      v.abv (M ⟨i, j⟩ b a) ≤ Real.exp (e ⟨i, j⟩ v * (s i).K j) at hf
    exact hf.mono fun _ hi => hi.mono fun _ hj v _ _ => hj v _ _
  filter_upwards [he.valid.slice, g] with i hi hg
  exact ⟨by rw [x.grade, y.grade, h.grade], _, hi.isRep, hg⟩

theorem admissible {M : Mat X Y F} (h : M.Admissible) :
    ∀ᶠ i in U.f, (x.matrix y M i).Admissible := by
  obtain ⟨_, _, hg⟩ := x.budget y h.choose_spec
  exact hg.mono fun _ hi => hi.admissible

theorem congr {M N : Mat X Y F} (h : ∀ᶠ k in (t).U, M k = N k) :
    ∀ᶠ i in U.f, ∀ᶠ j in (s i).U, x.matrix y M i j = x.matrix y N i j := by
  change ∀ᶠ i in U.f, ∀ᶠ j in (s i).U, M ⟨i, j⟩ = N ⟨i, j⟩ at h
  exact h.mono fun _ hi => hi.mono fun _ hj => by rw [matrix, matrix, hj]

set_option backward.isDefEq.respectTransparency.types false in
theorem seq (M : Mat X Y F) (N : Mat Y Z F) :
    ∀ᶠ i in U.f, ∀ᶠ j in (s i).U,
      x.matrix z (M.seq N) i j = (x.matrix y M i).seq (y.matrix z N i) j := by
  filter_upwards [y.eventually] with i hi
  filter_upwards [hi] with j hj
  rw [matrix, Mat.seq_apply, Mat.seq_apply, matrix, matrix]
  exact (Matrix.submatrix_mul_equiv _ _ _ (Equiv.ofBijective _ hj) _).symm

theorem ofFn (i : I) (f : ∀ k, X.basis k → Y.basis k)
    (g : ∀ j, (x.space i).basis j → (y.space i).basis j)
    (hg : ∀ j a, f ⟨i,j⟩ (x.basis i j a) = y.basis i j (g j a)) :
    x.matrix (F := F) y (.ofFn f) i = .ofFn g := by
  funext j b a
  erw [matrix, Matrix.submatrix_apply, Mat.ofFn_apply, Mat.ofFn_apply]
  classical
  refine if_congr ?_ rfl rfl
  rw [hg]
  exact (y.injective i j).eq_iff

theorem id (i : I) : x.matrix (F := F) x (.id _) i = .id _ := x.ofFn x _ _ _ (fun _ _ => rfl)

theorem braid (i : I) :
    (x.tensor y).matrix (F := F) (y.tensor x) (.braid _ _) i = .braid _ _ :=
  ofFn _ _ _ _ _ (fun _ _ => rfl)

theorem assoc (i : I) :
    ((x.tensor y).tensor z).matrix (F := F) (x.tensor (y.tensor z)) (.assoc _ _ _) i =
      .assoc _ _ _ :=
  ofFn _ _ _ _ _ (fun _ _ => rfl)

theorem lUnit (i : I) :
    (unit.tensor x).matrix (F := F) x (.lUnit _) i = .lUnit _ :=
  ofFn _ _ _ _ _ (fun _ _ => rfl)

theorem rUnit (i : I) :
    (x.tensor unit).matrix (F := F) x (.rUnit _) i = .rUnit _ :=
  ofFn _ _ _ _ _ (fun _ _ => rfl)

end Space.Slice
end OAI.NumberTheory.Langlands.OC
