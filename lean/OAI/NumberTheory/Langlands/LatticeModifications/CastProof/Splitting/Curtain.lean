module

public import OAI.NumberTheory.Langlands.LatticeModifications.CastProof.Pivots
public import OAI.NumberTheory.Langlands.AG.GrassBasic
public import OAI.NumberTheory.Langlands.AG.QC.QSum
public import OAI.NumberTheory.Langlands.AG.QC.QCLocus
import OAI.NumberTheory.Langlands.Diagonals
import OAI.NumberTheory.Langlands.HasRankExact

/-!
# Grassmannian and pivot opens
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.CastProof
open CategoryTheory AG Space Columns Function

variable {k : Type} [CommRing k] {X : Space k} {M : QC X} {ι : Type}
  [Fintype ι] {r : ℕ} {A B : CommAlgCat.{0} k}

structure Splitting (ι : Type) [Fintype ι] (M : QC X) where
  D : ι → QC X
  line (i) : (D i).HasRank 1
  bar (i) : D i ⟶ M
  total {A : _} (x : X A) : Bijective (block (fun i => (bar i).appL x) Finset.univ)

namespace Splitting
variable (d : Splitting ι M)

def c (x : Grass M r A) (i) :=
  x.pt.kernel.mkQ.comp ((d.bar i).appL x.base)

def deck (r) (t : Finset ι) :
    QC.qsum (fun i : t => (QC.pull (Grass.π M r)).obj (d.D i)) ⟶ Grass.Q M r :=
  QC.sumDesc fun i => (QC.pull _).map (d.bar i) ≫ Grass.q M r

lemma deck_eq (x : Grass M r A) (t) :
    (d.deck r t).appL x = block (d.c x) t :=
  LinearMap.ext fun v => (QC.sumDesc_app ..).trans (block_apply (d.c x) t v).symm

def curtain (r) (t : Finset ι) : Set (Grass M r).Pt := QC.surjLocus (d.deck r t)

lemma curtain_open (r) (t) : IsOpen (d.curtain r t) :=
  (Grass.hasRank_Q ..).isBundle.isFinite.isOpen_surjLocus _

def Pivot (t : Finset ι) (x : Grass M r A) : Prop :=
  t.card = r ∧ Bijective (block (d.c x) t)

variable {d} {t : Finset ι} {x : Grass M r A}

lemma pivot_surj (e : t.card = r) :
    d.Pivot t x ↔ Surjective (block (d.c x) t) := by
  refine ⟨fun h => h.2.2, fun h => ⟨e, ?_, h⟩⟩
  have g := HasRank.piLine (fun i : t => d.line i x.base)
  exact g.injective_of_surjective (by simpa [e] using x.pt.hasRank) h

lemma pivot_curtain (e : t.card = r) :
    d.Pivot t x ↔ ∀ p, point x p ∈ d.curtain r t := by
  rw [pivot_surj e, ← deck_eq]
  exact (Grass.hasRank_Q ..).isBundle.isFinite.surj_iff (d.deck r t) x

lemma Pivot.map (h : d.Pivot t x) (φ : A ⟶ B) :
    d.Pivot t ((Grass M r).map φ x) := by
  rw [pivot_curtain h.1]
  intro p
  rw [point_map]
  exact (pivot_curtain h.1).mp h _

namespace Pivot

def coeff (h : d.Pivot t x) (i : t) : M.obj x.base →ₗ[A] (d.D i).obj x.base :=
  (row h.2 i).comp x.pt.kernel.mkQ

def entry (h : d.Pivot t x) (i : t) (j : ι) :
    (d.D j).obj x.base →ₗ[A] (d.D i).obj x.base :=
  (h.coeff i).comp ((d.bar j).appL x.base)

set_option backward.isDefEq.respectTransparency.types false in
lemma row_map (h : d.Pivot t x) (i : t) (φ : A ⟶ B) (y) :
    row (h.map φ).2 i ((Grass.Q M r).map φ rfl y) =
      (d.D i).map φ rfl (row h.2 i y) := by
  obtain ⟨u, rfl⟩ := h.2.2 y
  rw [row_block]
  have e := (d.deck r t).naturality (x := x) φ rfl u
  simp only [← QC.Hom.appL_apply, deck_eq] at e
  erw [← e, row_block]
  rfl

lemma entry_map (h : d.Pivot t x) (i : t) (j : ι) (φ : A ⟶ B) (y) :
    (h.map φ).entry i j ((d.D j).map φ rfl y) = (d.D i).map φ rfl (h.entry i j y) := by
  have e := (d.bar j).naturality (x := x.base) φ rfl y
  exact (congrArg ((h.map φ).coeff i) e).trans
    (row_map h i φ (d.c x j y))

lemma mem (h : d.Pivot t x) (m) :
    m ∈ x.pt.kernel ↔ ∀ i, h.coeff i m = 0 := by
  change _ ↔ ∀ i, row h.2 i (x.pt.kernel.mkQ m) = 0
  rw [← show x.pt.kernel.mkQ m = 0 ↔ m ∈ x.pt.kernel by simp]
  constructor
  · intro e
    simp [e]
  · intro e
    exact (Columns.total h.2 _).symm.trans (Finset.sum_eq_zero fun _ _ => by rw [e, map_zero])

lemma ext {a : X A} {x y : QuotientPoint A (M.obj a) r}
    (hx : d.Pivot t (Grass.Point.mk a x)) (hy : d.Pivot t (Grass.Point.mk a y))
    (h : ∀ i j, j ∉ t → hx.entry i j = hy.entry i j) :
    x = y := by
  have e (i : t) (j) (z) :
      hx.coeff i ((d.bar j).appL a z) = hy.coeff i ((d.bar j).appL a z) := by
    by_cases u : j ∈ t
    · obtain rfl | ne := eq_or_ne i.val j
      · exact (hit hx.2 i z).trans (hit hy.2 i z).symm
      · exact (miss hx.2 i u ne z).trans (miss hy.2 i u ne z).symm
    · exact LinearMap.congr_fun (h i j u) z
  apply QuotientPoint.ext
  ext v
  obtain ⟨u, rfl⟩ := (d.total a).2 v
  rw [block_apply]
  refine (hx.mem _).trans (Iff.trans ?_ (hy.mem _).symm)
  simp_rw [map_sum, e]

end Pivot

set_option backward.isDefEq.respectTransparency.types false in
lemma prescribe (d : Splitting ι M) (e : t.card = r) (a : X A)
    (f : ∀ (i : t) (j : ι), (d.D j).obj a →ₗ[A] (d.D i).obj a) :
    ∃ (x : QuotientPoint A (M.obj a) r) (h : d.Pivot t (Grass.Point.mk a x)),
      ∀ i j, j ∉ t → h.entry i j = f i j := by
  classical
  let b := fun j => (d.bar j).appL a
  let j' (j : ι) : (Finset.univ : Finset ι) := ⟨j, Finset.mem_univ _⟩
  let g j : (d.D j).obj a →ₗ[A] ∀ i : t, (d.D i).obj a :=
    if w : j ∈ t then LinearMap.single _ (fun i : t => (d.D i).obj a) ⟨j, w⟩ else LinearMap.pi fun i => f i j
  let p := ∑ j, (g j).comp (row (d.total a) (j' j))
  have pp (j y) : p (b j y) = g j y := by
    rw [LinearMap.sum_apply, Finset.sum_eq_single j]
    · exact congrArg (g j) (hit (d.total a) (j' j) y)
    · intro k _ w
      exact (congrArg (g k) (miss (d.total a) (j' k) (j' j).property w y)).trans (map_zero _)
    · simp
  have ps (x) : p (block b t x) = x := by
    rw [block_apply, map_sum]
    simp [pp, g]
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ s; simp [s.symm]
    · simp
  let E := p.quotKerEquivOfSurjective (fun x => ⟨_, ps x⟩)
  let q : QuotientPoint A (M.obj a) r :=
    ⟨p.ker, by simpa [e] using (HasRank.piLine (fun i : t => d.line i a)).equiv E.symm⟩
  let x : Grass M r A := ⟨a, q⟩
  have w (v) : E (block (d.c x) t v) = v := by
    rw [block_apply, map_sum]
    exact (show (∑ i : t, p (b i (v i))) = v by rw [← map_sum, ← block_apply, ps])
  have h : d.Pivot t x := (pivot_surj e).mpr (fun y => ⟨E y, E.injective (w _)⟩)
  refine ⟨q, h, fun i j n => LinearMap.ext fun y => ?_⟩
  have h1 : E (d.c x j y) = g j y := pp _ _
  change row h.2 i (d.c x j y) = _
  rw [E.injective (h1.trans (w _).symm), row_block]
  simp [g, n]

variable {β : Type} [LinearOrder β]

def patch (d : Splitting ι M) (s : ι ↪ β) (r) (t : Finset ι) : Set (Grass M r).Pt :=
  {z ∈ d.curtain r t | ∀ u, u.card = r → Earlier s u t → z ∉ d.curtain r u}

section
variable {s : ι ↪ β} {K : Type} [Field K] [Algebra k K] {y : Grass M r (CommAlgCat.of k K)}

lemma curtain_field : point y ⊥ ∈ d.curtain r t ↔ Surjective (block (d.c y) t) := by
  rw [← deck_eq]
  exact QC.surjLocus_field _ _

lemma curtain_cover (d : Splitting ι M) (z : (Grass M r).Pt) :
    ∃ t, t.card = r ∧ z ∈ d.curtain r t := by
  induction z using Pt.inductionField with
  | point K y =>
    have s : Surjective (block (d.c y) Finset.univ) := by
      intro a
      obtain ⟨m, rfl⟩ := y.pt.kernel.mkQ_surjective a
      obtain ⟨v, rfl⟩ := (d.total y.base).2 m
      exact ⟨v, by rw [block_apply, block_apply, map_sum]; rfl⟩
    obtain ⟨t, h⟩ := Columns.pivot (fun i => d.line i y.base) s
    exact ⟨t, Columns.width (fun i => d.line i y.base) y.pt.hasRank h,
      curtain_field.mpr h.2⟩

lemma Pivot.patch_field (h : d.Pivot t y) :
    point y ⊥ ∈ d.patch s r t ↔
      ∀ (i : t) (j : ι), j ∉ t → s j < s i → ∀ v, h.entry i j v = 0 := by
  constructor
  · intro hy
    exact drop (fun i => d.line i y.base) h.2 (fun u e l hu =>
      hy.2 u (e.trans h.1) l (curtain_field.mpr hu))
  · intro hr
    exact ⟨curtain_field.mpr h.2.2, fun u e l hu =>
      first (fun i => d.line i y.base) h.2 hr u l
        ((pivot_surj e).mpr (curtain_field.mp hu)).2⟩

end
end Splitting
end OAI.NumberTheory.Langlands.LatticeModifications.CastProof
