module

public import OAI.NumberTheory.Langlands.GM.Shift
public import OAI.NumberTheory.Langlands.GM.TorSpan

/-!
# Root decomposition.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)


structure Diadem : Prop where
  royal : Royal G
  cut : HasCut G
  adjoint : ∀ g ∈ G, star g ∈ G

variable {G}

def HasCut.space (h : HasCut G) : Submodule ℂ A where
  carrier := {X | Tangent G X}
  add_mem' := fun hx hy => h.add hx hy
  zero_mem' := tangent_zero G
  smul_mem' := fun z _ hx => Tangent.smul hx z

/-- Root vector (or Cartan vector for weight zero). -/
structure Ray (α : Weight G) (X : A) : Prop where
  tan : Tangent G X
  shift : Shift (eps G) α X

structure Root (α : Weight G) : Prop where
  ne : α ≠ 0
  vector : ∃ X, Ray α X ∧ X ≠ 0

variable {α β : Weight G} {X Y : Matrix ι ι ℂ}

lemma Ray.adj (h : Diadem G) (hx : Ray α X) : Ray (-α) Xᴴ :=
  ⟨hx.tan.adjoint h.adjoint, hx.shift.adj⟩

lemma Ray.bracket (h : Diadem G) (hx : Ray α X) (hy : Ray β Y) :
    Ray (α+β) (X*Y-Y*X) :=
  ⟨h.cut.bracket hx.tan hy.tan, hx.shift.bracket hy.shift⟩

lemma Ray.smul (hx : Ray α X) (z : ℂ) : Ray α (z • X) :=
  ⟨hx.tan.smul z, Pattern.smul hx.shift z⟩

lemma Ray.nilpotent (hx : Ray α X) (ha : α ≠ 0) : IsNilpotent X := hx.shift.nilpotent ha

lemma Ray.root (hx : Ray α X) (ha : α ≠ 0) (hne : X ≠ 0) : Root α :=
  ⟨ha, X, hx, hne⟩

lemma Ray.diag (h : Diadem G) (hx : Ray (0 : Weight G) X) : X.IsDiag := by
  apply h.royal _ hx.tan
  intro T ht hd
  obtain ⟨z,rfl⟩ := h.cut.exists_ht ht hd
  exact sub_eq_zero.mp (by simp [Shift.iff_dHt.mp hx.shift z])

lemma Ray.commute (h : Diadem G) (hx : Ray α X) (hy : Ray β Y)
    (hne : α+β ≠ 0) (hn : ¬ Root (α+β)) : Commute X Y :=
  sub_eq_zero.mp (not_ne_iff.mp (mt ((hx.bracket h hy).root hne) hn))

lemma Root.neg (h : Diadem G) (ha : Root α) : Root (-α) := by
  obtain ⟨X,hx,hne⟩ := ha.vector
  exact (hx.adj h).root (neg_ne_zero.mpr ha.ne) (by simpa using hne)

lemma Root.diff_eps (ha : Root α) : ∃ i j, eps G i - eps G j = α := by
  obtain ⟨X,hx,hne⟩ := ha.vector
  by_contra! hn
  exact hne (Matrix.ext fun i j => not_ne_iff.mp (mt (hx.shift i j) (hn i j)))

lemma finite_root : {α : Weight G | Root α}.Finite :=
  (Set.finite_range (fun p : ι × ι => eps G p.1 - eps G p.2)).subset fun _ ha =>
    let ⟨i,j,h⟩ := Root.diff_eps ha
    ⟨(i,j),h⟩

def roots (G : Subgroup (Aˣ)) : Finset (Weight G) := finite_root.toFinset
lemma mem_roots : α ∈ roots G ↔ Root α := Set.Finite.mem_toFinset _

def facet (α : Weight G) (X : A) : A :=
  Matrix.of fun i j => if eps G i - eps G j = α then X i j else 0

lemma shift_facet (α : Weight G) (X : A) : Shift (eps G) α (facet α X) :=
  fun i j h => by_contra fun e => h (by simp [facet, e])

lemma HasCut.facet_ray (h : HasCut G) (hx : Tangent G X) (α : Weight G) :
    Ray α (facet α X) := by
  let S := insert α (Finset.univ.image (fun p : ι × ι => eps G p.1 - eps G p.2))
  have hh : ∑ β ∈ S, facet β X = X := by
    ext i j
    have he : eps G i - eps G j ∈ S :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩)
    simp [Matrix.sum_apply, facet, he]
  refine ⟨wt_coeff_mem S (fun β => facet β X) h.space ?_ α (Finset.mem_insert_self ..),
    shift_facet _ _⟩
  intro t
  have he : ∑ β ∈ S, t β • facet β X =
      (torPoint t).val * X * (torPoint t)⁻¹.val := by
    simp_rw [← fun β => (shift_facet β X).tor t]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hh]
  rw [he]
  exact hx.conj (h.tor_mem t)

lemma HasCut.entry_root (h : HasCut G) (hx : Tangent G X) {i j} (hxij : X i j ≠ 0)
    (hne : eps G i - eps G j ≠ 0) : Root (eps G i - eps G j) :=
  (h.facet_ray hx _).root hne fun e => hxij (by
    simpa [facet] using congrArg (fun M : A => M i j) e)

lemma Diadem.offdiag_root (h : Diadem G) (hx : Tangent G X) {i j} (hne : i ≠ j)
    (hxij : X i j ≠ 0) : Root (eps G i - eps G j) := by
  apply h.cut.entry_root hx hxij
  intro he
  exact hxij (by simpa [facet, he] using (h.cut.facet_ray hx 0).diag h hne)

lemma HasCut.facet_sum (h : HasCut G) (hx : Tangent G X) :
    ∑ α ∈ insert 0 (roots G), facet α X = X := by
  ext i j
  by_cases hz : X i j = 0
  · simp [Matrix.sum_apply, facet, hz]
  have hm : eps G i - eps G j ∈ insert 0 (roots G) :=
    Finset.mem_insert.mpr (or_iff_not_imp_left.mpr
      fun hn => mem_roots.mpr (h.entry_root hx hz hn))
  rw [Matrix.sum_apply]
  simp only [facet, of_apply, Finset.sum_ite_eq, ite_eq_left hm]
