module

public import OAI.NumberTheory.Langlands.Dot

/-!
# Products, relabeling and restricting books
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

variable {Ω Ω' ι κ : Type}

namespace Partn

def prod (p : Partn Ω) (q : Partn Ω') : Partn (Ω × Ω') := p.comap Prod.fst ⊔ q.comap Prod.snd

@[simp] theorem same_prod (p : Partn Ω) (q : Partn Ω') (a b) :
    (p.prod q).same a b ↔ p.same a.1 b.1 ∧ q.same a.2 b.2 := Iff.rfl

@[simp] theorem cell_prod (p : Partn Ω) (q : Partn Ω') (a) :
    (p.prod q).cell a = p.cell a.1 ×ˢ q.cell a.2 := rfl

@[simp] theorem prod_top_top : (⊤ : Partn Ω).prod (⊤ : Partn Ω') = ⊤ := by
  ext
  simp [Prod.ext_iff]

@[simp] theorem prod_bot_bot : (⊥ : Partn Ω).prod (⊥ : Partn Ω') = ⊥ := by ext; simp

theorem count_prod (p : Partn Ω) (q : Partn Ω') :
    (p.prod q).count = p.count * q.count := by
  calc
    _ = Nat.card (p.Label × q.Label) := by
      refine count_eq (f := Prod.map p.label q.label) ?_
        (p.label_surjective.prodMap q.label_surjective)
      ext
      simp [Prod.ext_iff]
    _ = _ := Nat.card_prod _ _

@[simp] theorem comap_equiv_top (e : Ω' ≃ Ω) : (⊤ : Partn Ω).comap e = ⊤ := by ext; simp

@[simp] theorem comap_bot (f : Ω' → Ω) : (⊥ : Partn Ω).comap f = ⊥ := by ext; simp

end Partn

def Reading.prod (r : Reading Ω) (s : Reading Ω') : Reading (Ω × Ω') where
  part := r.part.prod s.part
  balanced x y := by simp [Set.ncard_prod, r.balanced x.1 y.1, s.balanced x.2 y.2]

@[simp] theorem Reading.part_prod (r : Reading Ω) (s : Reading Ω') :
    (r.prod s).part = r.part.prod s.part := rfl

namespace Page

variable (p : Page Ω ι) (q : Page Ω' κ)

theorem part_prod (s) :
    (p.prod q).part s = (p.part (Sum.inl ⁻¹' s)).prod (q.part (Sum.inr ⁻¹' s)) := by
  ext
  simp
  rfl

@[simp] theorem weight_prod_inl (i) : (p.prod q).weight (.inl i) = p.weight i := rfl

@[simp] theorem weight_prod_inr (j) : (p.prod q).weight (.inr j) = q.weight j := rfl

@[simp] theorem weight_comap (e : Ω' ≃ Ω) : (p.comap e).weight = p.weight := rfl

@[simp] theorem dot_comap [Fintype ι] (e : Ω' ≃ Ω) : (p.comap e).dot = p.dot := rfl

variable [Fintype ι] [Fintype κ]

theorem dot_prod (x y x' y') :
    (p.prod q).dot (Sum.elim x y) (Sum.elim x' y') = p.dot x x' + q.dot y y' := by
  simp [dot, Fintype.sum_sum_type]

private theorem cut_prod (x y t) :
    ((p.prod q).point (Sum.elim x y)).cut t = ((p.point x).cut t).prod ((q.point y).cut t) := by
  simp only [cut_point]
  exact part_prod ..

end Page

def BookPoint.prod (z : BookPoint Ω) (w : BookPoint Ω') : BookPoint (Ω × Ω') where
  cut t := (z.cut t).prod (w.cut t)
  realizable := by
    obtain ⟨ι, _, p, x, rfl⟩ := z.exists_page
    obtain ⟨κ, _, q, y, rfl⟩ := w.exists_page
    exact ⟨_, inferInstance, p.prod q, Sum.elim x y, funext fun _ => (p.cut_prod ..).symm⟩

theorem Page.point_prod [Fintype ι] [Fintype κ] (p : Page Ω ι) (q : Page Ω' κ) (x y) :
    (p.prod q).point (Sum.elim x y) = (p.point x).prod (q.point y) :=
  BookPoint.ext (funext (p.cut_prod q x y))

namespace BookPoint

@[simp]
theorem cut_prod (z : BookPoint Ω) (w : BookPoint Ω') (t) :
    (z.prod w).cut t = (z.cut t).prod (w.cut t) := rfl

theorem prod_const (a) :
    (const a : BookPoint Ω).prod (const a : BookPoint Ω') = const a := by
  ext t
  by_cases h : t ≤ a <;> simp [cut_const, h]

@[simp] theorem prod_zero_zero : (0 : BookPoint Ω).prod (0 : BookPoint Ω') = 0 := prod_const 0

theorem comap_const (e : Ω' ≃ Ω) (a) : (const a).comap e = const a := by
  ext t
  by_cases h : t ≤ a <;> simp [cut_const, cut_comap, h]

@[simp] theorem comap_zero (e : Ω' ≃ Ω) : (0 : BookPoint Ω).comap e = 0 := comap_const e 0

theorem prod_shift (z : BookPoint Ω) (w : BookPoint Ω') (a) :
    (z.shift a).prod (w.shift a) = (z.prod w).shift a := rfl

theorem comap_shift (e : Ω' ≃ Ω) (z : BookPoint Ω) (a) :
    (z.shift a).comap e = (z.comap e).shift a := rfl

theorem prod_comap (e : ι ≃ Ω) (f : κ ≃ Ω') (z : BookPoint Ω) (w : BookPoint Ω') :
    (z.comap e).prod (w.comap f) = (z.prod w).comap (e.prodCongr f) := rfl

variable [Finite Ω] [Finite Ω'] [Nonempty Ω] [Nonempty Ω']

@[simp]
theorem energy_prod (z : BookPoint Ω) (w : BookPoint Ω') :
    (z.prod w).energy = z.energy + w.energy := by
  obtain ⟨ι, _, p, x, rfl⟩ := z.exists_page
  obtain ⟨κ, _, q, y, rfl⟩ := w.exists_page
  simp [← Page.point_prod, Page.energy_point, Page.dot_prod]

@[simp]
theorem energy_comap (z : BookPoint Ω) (e : Ω' ≃ Ω) :
    (z.comap e).energy = z.energy := by
  obtain ⟨ι, _, p, x, rfl⟩ := z.exists_page
  simp [← Page.point_comap, Page.energy_point]

end BookPoint

namespace Reading
variable [Finite Ω] [Finite Ω'] (r : Reading Ω) (s : Reading Ω')

theorem point_prod : (r.prod s).point = r.point.prod s.point := by
  ext t
  by_cases h : t ≤ 0 <;> by_cases h' : t ≤ 1 <;> simp [cut_point, h, h']

theorem negPoint_prod : (r.prod s).negPoint = r.negPoint.prod s.negPoint := by
  simp only [negPoint, point_prod, BookPoint.prod_shift]

theorem point_comap (e : Ω' ≃ Ω) : (r.comap e).point = r.point.comap e := by
  ext t
  by_cases h : t ≤ 0 <;> by_cases h' : t ≤ 1 <;> simp [cut_point, BookPoint.cut_comap, h, h']

theorem negPoint_comap (e : Ω' ≃ Ω) : (r.comap e).negPoint = r.negPoint.comap e := by
  simp only [negPoint, point_comap, BookPoint.comap_shift]

end Reading

namespace Book

variable {X : Type*} [Dist X] [Zero X]

def relabel (B : Book Ω X) (e : Ω ≃ Ω') : Book Ω' X where
  rate := B.rate
  rate_nonneg := B.rate_nonneg
  toFun z := B (z.comap e)
  pairing_point' p x y := by rw [← Page.point_comap, ← Page.point_comap, B.pairing_point]; rfl

variable (B : Book (Ω × Ω') X)

def left : Book Ω X where
  rate := B.rate
  rate_nonneg := B.rate_nonneg
  toFun z := B (z.prod 0)
  pairing_point' p x y := by
    rw [← (Page.one Ω').point_zero, ← Page.point_prod, ← Page.point_prod, B.pairing_point,
        Page.dot_prod, Page.dot_zero_right, add_zero]

def right : Book Ω' X where
  rate := B.rate
  rate_nonneg := B.rate_nonneg
  toFun z := B ((0 : BookPoint Ω).prod z)
  pairing_point' p x y := by
    rw [← (Page.one Ω).point_zero, ← Page.point_prod, ← Page.point_prod, B.pairing_point,
        Page.dot_prod, Page.dot_zero_right, zero_add]

@[simp] theorem rate_left : B.left.rate = B.rate := rfl
@[simp] theorem rate_right : B.right.rate = B.rate := rfl
@[simp] theorem rate_relabel (B : Book Ω X) (e : Ω ≃ Ω') : (B.relabel e).rate = B.rate := rfl

theorem left_apply (z) : B.left z = B (z.prod 0) := rfl
theorem right_apply (z) : B.right z = B ((0 : BookPoint Ω).prod z) := rfl
theorem relabel_apply (B : Book Ω X) (e : Ω ≃ Ω') (z) : B.relabel e z = B (z.comap e) := rfl

end Book

end OAI.NumberTheory.Langlands
