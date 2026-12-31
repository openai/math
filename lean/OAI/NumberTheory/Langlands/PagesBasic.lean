module

public import OAI.NumberTheory.Langlands.Partition

/-!
# Pages, readings as points, signed readings

* `Page.read s` is the reading revealing the digits in `s`
* `Reading.point`: visible digits scored one, others zero
* `Reading.negPoint`: visible digits scored zero, **hidden** digits scored minus one
* `Reading.exists_page`, `Page.point_indicator`, `Page.point_indicator_sub_one`
* `BookPoint.const`, `BookPoint.shift`, `BookPoint.scale`
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

variable {Ω Ω' ι κ : Type}

namespace Page

variable (p : Page Ω ι)

@[simp]
theorem same_part {s : Set ι} {a b : Ω} :
    (p.part s).same a b ↔ ∀ i ∈ s, p.enc a i = p.enc b i := by
  simp [part, funext_iff]

@[simp] theorem part_empty : p.part ∅ = ⊥ := by ext; simp

@[simp] theorem part_univ : p.part Set.univ = ⊤ := by
  ext
  simp [← funext_iff]

theorem part_union (s t : Set ι) :
    p.part (s ∪ t) = p.part s ⊔ p.part t := by
  ext
  simp only [same_part, Partn.same_sup, Set.mem_union, or_imp, forall_and]

theorem part_mono : Monotone p.part := by
  intro s t h
  rw [Partn.le_def]
  intro a b
  simp only [same_part]
  exact fun h' i hi => h' i (h hi)

open scoped Classical in
/-- Split an encoding into a pair of subwords. -/
def split (s : Set ι) :
    Ω ≃ (∀ i : s, p.Letter i) × (∀ i : ↥(sᶜ), p.Letter i) :=
  p.enc.trans (Equiv.piEquivPiSubtypeProd (· ∈ s) _)

def read (s : Set ι) : Reading Ω where
  part := p.part s
  balanced := Partn.balanced_of_equiv (p.split s) (fun _ _ => Iff.rfl)

@[simp] theorem part_read (s : Set ι) : (p.read s).part = p.part s := rfl

@[simp] theorem read_univ : p.read Set.univ = ⊤ := Reading.ext p.part_univ

@[simp] theorem read_empty : p.read ∅ = ⊥ := Reading.ext p.part_empty

theorem read_mono : Monotone p.read := p.part_mono

theorem cut_point [Fintype ι] (x : ι → ℝ) (t) :
    (p.point x).cut t = p.part {i | t ≤ x i} := rfl

instance [Nonempty Ω] (i : ι) : Nonempty (p.Letter i) := ⟨p.enc (Classical.ofNonempty) i⟩

instance [Finite Ω] [Nonempty Ω] (i : ι) : Finite (p.Letter i) := by
  classical
  refine Finite.of_surjective (fun a => p.enc a i) ?_
  intro z
  exact ⟨p.enc.symm (Function.update (p.enc (Classical.ofNonempty)) i z), by simp⟩

@[simp] theorem enc_comap (e : Ω' ≃ Ω) (x : Ω') :
    (p.comap e).enc x = p.enc (e x) := rfl

theorem read_comap (e : Ω' ≃ Ω) (s : Set ι) :
    (p.comap e).read s = (p.read s).comap e := rfl

/-- Encoding the whole word as a single digit. -/
def one (Ω : Type) : Page Ω Unit :=
  ⟨fun _ => Ω, (Equiv.funUnique Unit Ω).symm⟩

@[simp] theorem enc_one (x : Ω) (i : Unit) : (one Ω).enc x i = x := rfl

/-- Product of encodings, on a product alphabet. -/
def prod (q : Page Ω' κ) : Page (Ω × Ω') (ι ⊕ κ) :=
  ⟨Sum.elim p.Letter q.Letter,
   (Equiv.prodCongr p.enc q.enc).trans
     (Equiv.sumPiEquivProdPi (Sum.elim p.Letter q.Letter)).symm⟩

@[simp] theorem enc_prod_inl (q : Page Ω' κ) (x) (i) :
    (p.prod q).enc x (.inl i) = p.enc x.1 i := rfl

@[simp] theorem enc_prod_inr (q : Page Ω' κ) (x) (i) :
    (p.prod q).enc x (.inr i) = q.enc x.2 i := rfl

end Page

theorem Reading.exists_page [Finite Ω] (r : Reading Ω) :
    ∃ (ι : Type) (_ : Fintype ι) (p : Page Ω ι) (s : Set ι), r = p.read s := by
  refine ⟨_, inferInstance, ((Page.one _).prod (Page.one _)).comap r.split, {.inl ()}, ?_⟩
  ext
  simp
  exact Partn.label_eq.symm

namespace BookPoint

def const (a : ℝ) : BookPoint Ω where
  cut t := if t ≤ a then ⊤ else ⊥
  realizable := by
    refine ⟨Unit, inferInstance, Page.one Ω, fun _ => a, ?_⟩
    ext t
    by_cases h : t ≤ a <;> simp [h]

instance : Zero (BookPoint Ω) := ⟨const 0⟩

theorem cut_const (a t : ℝ) :
    (const a : BookPoint Ω).cut t = if t ≤ a then ⊤ else ⊥ := rfl

@[simp] theorem const_zero : (const 0 : BookPoint Ω) = 0 := rfl

@[simp] theorem cut_zero (t) : (0 : BookPoint Ω).cut t = if t ≤ 0 then ⊤ else ⊥ := rfl

/-- Translate by a constant. -/
def shift (z : BookPoint Ω) (a : ℝ) : BookPoint Ω where
  cut t := z.cut (t - a)
  realizable := by
    obtain ⟨ι, h, p, x, rfl⟩ := z.exists_page
    exact ⟨ι, h, p, fun i => x i + a, by simp only [Page.cut_point, sub_le_iff_le_add]⟩

@[simp] theorem cut_shift (z : BookPoint Ω) (a t : ℝ) :
    (z.shift a).cut t = z.cut (t - a) := rfl

/-- Nonnegative dilation (clamped for negative factors). -/
def scale (z : BookPoint Ω) (a : ℝ) : BookPoint Ω where
  cut t := if 0 < a then z.cut (t / a) else (0 : BookPoint Ω).cut t
  realizable := by
    by_cases ha : 0 < a
    · obtain ⟨ι, h, p, x, rfl⟩ := z.exists_page
      exact ⟨ι, h, p, a • x, by simp [ha, Page.cut_point, div_le_iff₀' ha]⟩
    · simp only [ha, ↓reduceIte]
      exact realizable _

theorem cut_scale (z : BookPoint Ω) (a t : ℝ) :
    (z.scale a).cut t = if 0 < a then z.cut (t / a) else (0 : BookPoint Ω).cut t := rfl

theorem cut_comap (z : BookPoint Ω) (e : Ω' ≃ Ω) (t) :
    (z.comap e).cut t = (z.cut t).comap e := rfl

end BookPoint

namespace Page
variable [Fintype ι] (p : Page Ω ι)

theorem point_const (a : ℝ) : p.point (fun _ => a) = BookPoint.const a := by
  ext t
  by_cases h : t ≤ a <;> simp [cut_point, BookPoint.cut_const, h]

@[simp] theorem point_zero : p.point 0 = 0 := p.point_const 0

@[simp] theorem point_one : p.point 1 = BookPoint.const 1 := p.point_const 1

theorem point_shift (x : ι → ℝ) (a : ℝ) :
    p.point (fun i => x i + a) = (p.point x).shift a := by
  ext
  simp only [cut_point, BookPoint.cut_shift, sub_le_iff_le_add]

theorem point_smul (x : ι → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    p.point (a • x) = (p.point x).scale a := by
  ext
  rcases ha.eq_or_lt with rfl | ha
  · simp [BookPoint.cut_scale]
  · simp [BookPoint.cut_scale, cut_point, ha, div_le_iff₀' ha]

private theorem cut_indicator (s : Set ι) (t : ℝ) :
    (p.point (s.indicator 1)).cut t =
      if t ≤ 0 then ⊤ else if t ≤ 1 then p.part s else ⊥ := by
  rw [cut_point]
  split
  next h =>
    have : {i | t ≤ s.indicator (1 : ι → ℝ) i} = Set.univ := by
      ext i; by_cases hi : i ∈ s <;> simp [hi, h, h.trans zero_le_one]
    rw [this, part_univ]
  next h =>
    split
    next h' =>
      congr 1
      ext i
      by_cases hi : i ∈ s <;> simp [hi, h, h']
    next h' =>
      have : {i | t ≤ s.indicator (1 : ι → ℝ) i} = ∅ := by
        ext i; by_cases hi : i ∈ s <;> simp [hi, h, h']
      rw [this, part_empty]

end Page

namespace Reading
variable [Finite Ω]

/-- Visible digits scored one. -/
def point (r : Reading Ω) : BookPoint Ω where
  cut t := if t ≤ 0 then ⊤ else if t ≤ 1 then r.part else ⊥
  realizable := by
    obtain ⟨ι, h, p, s, rfl⟩ := r.exists_page
    exact ⟨ι, h, p, s.indicator 1, funext fun t => (p.cut_indicator s t).symm⟩

/-- Hidden digits scored minus one. **Not** the opposite of `point`. -/
def negPoint (r : Reading Ω) : BookPoint Ω := r.point.shift (-1)

theorem cut_point (r : Reading Ω) (t) :
    r.point.cut t = if t ≤ 0 then ⊤ else if t ≤ 1 then r.part else ⊥ := rfl

@[simp] theorem point_bot : (⊥ : Reading Ω).point = 0 := by ext; simp [cut_point]

@[simp] theorem point_top : (⊤ : Reading Ω).point = BookPoint.const 1 := by
  ext t
  by_cases h : t ≤ 0
  · simp [cut_point, h, h.trans zero_le_one, BookPoint.cut_const]
  · simp [cut_point, h, BookPoint.cut_const]

@[simp] theorem negPoint_bot : (⊥ : Reading Ω).negPoint = BookPoint.const (-1) := by
  ext t
  simp [negPoint, BookPoint.cut_const, ← le_sub_iff_add_le]

@[simp] theorem negPoint_top : (⊤ : Reading Ω).negPoint = 0 := by
  ext t
  simp [negPoint, BookPoint.cut_const]

end Reading

namespace Page
variable [Finite Ω] [Fintype ι] (p : Page Ω ι)

theorem point_indicator (s : Set ι) :
    p.point (s.indicator 1) = (p.read s).point :=
  BookPoint.ext (funext (p.cut_indicator s))

theorem point_indicator_sub_one (s : Set ι) :
    p.point (s.indicator 1 - 1) = (p.read s).negPoint := by
  rw [Reading.negPoint, ← point_indicator, ← point_shift, sub_eq_add_neg]
  rfl

end Page
end OAI.NumberTheory.Langlands
