module

public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.DetectorBox
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.Sign
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Map
import Mathlib.Tactic.LinearCombination

/-!
# Parallel-face cubes

`Vertex.cell n` is the indexing cell for our parallel-face cube: oriented
as in `MumfordTate.Refine.Sign` but taking a difference of low and high faces,
and with signs based on remaining directions rather than completed directions.

We calculate with total cochains. `Echo` axiomatizes a residue-like functional
on such cochains; see `Echo.total_d` for the key divisibility result.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector

open CategoryTheory

variable {n : ℕ}

namespace Vertex

open Opposite FreeAbelianGroup ZArrow

instance : Fintype (Vertex n) := Fintype.ofFinite _
instance (a b : Vertex n) : Fintype (a ⟶ b) := Fintype.ofFinite _

def deg (a : Vertex n) : ℕ := a.isEnd.card
def rem (a : Vertex n) : Finset (Fin n) := a.isEndᶜ

@[simp] lemma deg_full : (full n).deg = 0 := rfl
@[simp] lemma rem_full : (full n).rem = Finset.univ := by simp [rem, full]

lemma deg_rem (a : Vertex n) : a.deg + a.rem.card = n := by
  simp [rem, deg, Finset.card_add_card_compl]

def asCube : Vertex n ≃ Cube (Fin n) where
  toFun a := op a.rem
  invFun x := ⟨x.unopᶜ⟩
  left_inv _ := Vertex.ext (compl_compl _)
  right_inv _ := unop_injective (compl_compl _)

def delta (a b : Vertex n) : ℤ := Cube.δ (asCube a) (asCube b)

variable {a b c : Vertex n}

lemma deg_of_delta (h : delta a b ≠ 0) : b.deg = a.deg + 1 := by
  have h' : a.rem.card = b.rem.card + 1 := Cube.card_of_δ h
  have := a.deg_rem
  have := b.deg_rem
  omega

lemma sub_of_delta (h : delta a b ≠ 0) : a.isEnd ⊆ b.isEnd :=
  compl_le_compl_iff_le.mp (Cube.subset_of_δ h)

def endAt (a : Vertex n) (i : Fin n) : Vertex n :=
  ⟨insert i a.isEnd⟩

lemma rem_endAt (a : Vertex n) (i) : (a.endAt i).rem = a.rem.erase i := by
  ext; simp [rem, endAt]

lemma endAt_injOn (a : Vertex n) : Set.InjOn a.endAt a.rem := by
  intro i hi j hj h
  apply a.rem.erase_injOn hi hj
  rw [← rem_endAt, h, rem_endAt]

lemma asCube_endAt (a : Vertex n) (i) :
    asCube (a.endAt i) = Cube.erase (asCube a) i :=
  congrArg op (rem_endAt a i)

lemma delta_support (h : delta a b ≠ 0) : ∃ i ∈ a.rem, b = a.endAt i := by
  obtain ⟨i,hi,e⟩ := Cube.δ_support h
  exact ⟨i,hi, asCube.injective (by rw [asCube_endAt, e])⟩

def parity (f : a ⟶ b) : ℤ := (-1) ^ (Face.shift f).card

lemma parity_comp (f : a ⟶ b) (g : b ⟶ c) : parity (f ≫ g) = parity f * parity g := by
  have hd : Disjoint (Face.shift f) (Face.shift g) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    exact (Finset.mem_sdiff.mp (Face.sub g hi')).2 (Finset.mem_sdiff.mp (Face.sub f hi)).1
  change (-1 : ℤ) ^ (Face.shift f ∪ Face.shift g).card = _
  rw [Finset.card_union_of_disjoint hd, pow_add]; rfl

def faceEquiv (h : a.isEnd ⊆ b.isEnd) (k : b.isEnd ⊆ c.isEnd) :
    (b ⟶ c) × (a ⟶ b) ≃ (a ⟶ c) where
  toFun x := x.2 ≫ x.1
  invFun f :=
    (⟨Face.shift f \ b.isEnd, k, by
       intro i hi
       obtain ⟨hi,hj⟩ := Finset.mem_sdiff.mp hi
       exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (Face.sub f hi)).1,hj⟩⟩,
     ⟨Face.shift f ∩ b.isEnd, h, by
       intro i hi
       obtain ⟨hi,hj⟩ := Finset.mem_inter.mp hi
       exact Finset.mem_sdiff.mpr ⟨hj,(Finset.mem_sdiff.mp (Face.sub f hi)).2⟩⟩)
  right_inv f := Face.ext (by
    change Face.shift f ∩ b.isEnd ∪ Face.shift f \ b.isEnd = Face.shift f
    ext; simp; tauto)
  left_inv := by
    rintro ⟨g,f⟩
    have h₁ : Face.shift f ⊆ b.isEnd := (Face.sub f).trans Finset.sdiff_subset
    have h₂ {i} (hi : i ∈ Face.shift g) : i ∉ b.isEnd :=
      (Finset.mem_sdiff.mp (Face.sub g hi)).2
    apply Prod.ext <;> apply Face.ext
    · change (Face.shift f ∪ Face.shift g) \ b.isEnd = Face.shift g
      ext i; simp
      specialize @h₁ i; specialize @h₂ i; tauto
    · change (Face.shift f ∪ Face.shift g) ∩ b.isEnd = Face.shift f
      ext i; simp
      specialize @h₁ i; specialize @h₂ i; tauto

/-- The multi-difference of all parallel faces. -/
def diff (a b : Vertex n) : op b ⟶ℤ op a :=
  ∑ f : a ⟶ b, parity f • of f.op

lemma diff_comp (h : a.isEnd ⊆ b.isEnd) (k : b.isEnd ⊆ c.isEnd) :
    ZArrow.comp (diff b c) (diff a b) = diff a c := by
  unfold diff
  rw [sum_comp]
  simp_rw [comp_sum, zsmul_comp, comp_zsmul, of_comp_of]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (faceEquiv h k) _ _ (fun (g,f) => ?_)
  change _ = parity (f ≫ g) • _
  rw [parity_comp, mul_smul, smul_comm]
  rfl

def boundary (b a : Vertex n) : op b ⟶ℤ op a :=
  Cx.sign a.deg • delta a b • diff a b

lemma boundary_comp (a b c : Vertex n) :
    ZArrow.comp (boundary c b) (boundary b a) =
      (delta a b * delta b c) • -diff a c := by
  by_cases h : delta a b = 0
  · simp [boundary, h]
  by_cases k : delta b c = 0
  · simp [boundary, k]
  simp_rw [boundary, zsmul_comp, comp_zsmul,
    diff_comp (sub_of_delta h) (sub_of_delta k), ← mul_smul]
  rw [deg_of_delta h, Nat.cast_add, Nat.cast_one, Cx.sign_add, Cx.sign_one,
    smul_neg, ← neg_smul]
  congr 1
  linear_combination -(delta a b * delta b c) * Cx.sign_mul_self a.deg

@[implicit_reducible] def cell (n : ℕ) : Cell (Vertex n)ᵒᵖ where
  ι := Vertex n
  deg a := a.deg
  X := op
  d := boundary
  d_deg b a h := by
    have e : delta a b = 0 := by
      by_contra z
      have := deg_of_delta z
      omega
    simp [boundary, e]
  dd c a := by
    simp_rw [boundary_comp, ← Finset.sum_smul]
    have := Cube.δδ (asCube a) (asCube c)
    rw [← asCube.sum_comp] at this
    change ∑ b, delta a b * delta b c = 0 at this
    rw [this, zero_smul]

variable {i : Fin n}

lemma deg_endAt (hi : i ∈ a.rem) : (a.endAt i).deg = a.deg + 1 :=
  Finset.card_insert_of_notMem (Finset.mem_compl.mp hi)

lemma endAt_sdiff (hi : i ∈ a.rem) : (a.endAt i).isEnd \ a.isEnd = {i} := by
  ext j
  have : i ∉ a.isEnd := Finset.mem_compl.mp hi
  by_cases e : j = i <;> simp [endAt, e, this]

def low (a : Vertex n) (i) : a ⟶ a.endAt i :=
  ⟨∅, Finset.subset_insert .., Finset.empty_subset _⟩

def high (hi : i ∈ a.rem) : a ⟶ a.endAt i :=
  ⟨{i}, Finset.subset_insert .., (endAt_sdiff hi).symm.le⟩

lemma boundary_endAt (hi : i ∈ a.rem) :
    boundary (a.endAt i) a =
      Cx.sign a.deg • Cube.sign (asCube a) i • (of (low a i).op - of (high hi).op) := by
  classical
  have hu : Finset.univ = {low a i, high hi} := by
    ext f
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have := Face.sub f
    rw [endAt_sdiff hi, Finset.subset_singleton_iff] at this
    exact this.imp Face.ext Face.ext
  have hn : low a i ∉ ({high hi} : Finset _) := by
    intro h
    have : (∅ : Finset _) = {i} := congrArg Face.shift (Finset.mem_singleton.mp h)
    simp at this
  rw [boundary, delta, asCube_endAt, Cube.δ_erase (a := asCube a) hi, diff, hu,
    Finset.sum_insert hn, Finset.sum_singleton]
  simp [parity, low, high, sub_eq_add_neg]

variable {C : Type*} [Category* C]

lemma map_const_d (x : C) (a b : Vertex n) :
    ((cell n).map ((Functor.const _).obj x)).d b a = 0 := by
  change mapZ _ (boundary b a) = 0
  by_cases h : delta a b = 0
  · simp [boundary, h]
  obtain ⟨i,hi,rfl⟩ := delta_support h
  rw [boundary_endAt hi]
  simp

end Vertex
open Vertex Opposite

universe u

abbrev BoxPresheaf (n : ℕ) := (Vertex n)ᵒᵖᵒᵖ ⥤ Cx.{u}

def Vertex.arity (a : Vertex n) : ℤ := a.rem.card

/-- Model: `base` evaluates a form on the derivations in the base direction
and the remaining directions, then takes residue at index j. `body` is
similar with the base direction omitted. -/
structure Echo (P : BoxPresheaf n) (T : Type*) [CommRing T] (j : T) where
  base (a : Vertex n) (q : ℤ) : (P.obj (op (op a))).E q →+ T
  body (a : Vertex n) (q : ℤ) : (P.obj (op (op a))).E q →+ T
  vert (a) (x : (P.obj (op (op a))).E (arity a)) :
    base a (arity a + 1) ((P.obj (op (op a))).d rfl x) = j * body a _ x
  face (a) {i} (hi : i ∈ rem a) (x : (P.obj (op (op a))).E (arity a)) :
    base (a.endAt i) _ ((P.map (high hi).op.op).f _ x) =
      base (a.endAt i) _ ((P.map (low a i).op.op).f _ x) +
      Cube.sign (asCube a) i • body a _ x

namespace Echo

variable {P : BoxPresheaf n} {T : Type*} [CommRing T] {j : T} (e : Echo P T j)

def weight (j : T) (a : Vertex n) : T := a.rem.card.factorial * j ^ a.deg

/-- Total echo of a would-be cohomology representative. -/
def total : ((cell n).coh P).E ((n:ℤ)+1) →+ T where
  toFun x := ∑ a, weight j a * e.base a (arity a + 1) (x.val a _)
  map_zero' := by simp
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]

variable (y : ((cell n).coh P).E (n:ℤ))

/-- Horizontal contribution from y at a, to b. -/
def hor (a b : Vertex n) (q : ℤ) : T :=
  e.base b q ((ZArrow.act P (boundary b a)).f _ (y.val a q))

lemma hor_endAt (a : Vertex n) {i} (hi : i ∈ a.rem) :
    e.hor y a (a.endAt i) (arity (a.endAt i) + 1) =
      -(Cx.sign a.deg : T) * e.body a (arity a) (y.val a _) := by
  have h : arity (a.endAt i) + 1 = arity a := by
    rw [arity, rem_endAt, arity]
    exact_mod_cast Finset.card_erase_add_one hi
  rw [h, hor, boundary_endAt hi]
  simp
  rw [e.face, sub_add_cancel_left, zsmul_eq_mul, mul_neg, ← mul_assoc (↑(Cube.sign _ _) : T),
    ← Int.cast_mul, Cube.sign_sq]
  simp

def vertical (a : Vertex n) : T :=
  weight j a * Cx.sign a.deg * j * e.body a (arity a) (y.val a _)

lemma total_d_expand :
    e.total (((cell n).coh P).d rfl y) =
      ∑ a, ((∑ b, weight j b * e.hor y a b (arity b + 1)) + e.vertical y a) := by
  rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_add_distrib]
  unfold total
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  apply Finset.sum_congr rfl
  intro b _
  rw [Cell.val_d' _ _ _ (hq := rfl), map_add, map_sum, mul_add, Finset.mul_sum, map_zsmul]
  apply congrArg₂ (· + ·)
  · rfl
  · erw [e.vert b (y.val b _)]
    rw [vertical, zsmul_eq_mul]
    simp only [← mul_assoc]
    rfl

def tips (n : ℕ) : Vertex n := ⟨Finset.univ⟩

@[simp] lemma deg_tips : (tips n).deg = n := by simp [tips, deg]
@[simp] lemma rem_tips : (tips n).rem = ∅ := by simp [tips, rem]

def last : T :=
  Cx.sign n * e.body (tips n) (arity (tips n)) (y.val (tips n) _)

theorem total_d :
    e.total (((cell n).coh P).d rfl y) = j^(n+1) * e.last y := by
  rw [total_d_expand, ← Fintype.sum_ite_eq' (tips n)
    (fun _ => j^(n+1) * e.last y)]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Finset.sum_subset (Finset.subset_univ (a.rem.image a.endAt)),
    Finset.sum_image a.endAt_injOn]
  swap
  · intro b _ hb
    have h : delta a b = 0 := by
      by_contra hn
      obtain ⟨i,hi,rfl⟩ := delta_support hn
      exact hb (Finset.mem_image_of_mem _ hi)
    simp [hor, boundary, h]
  by_cases ha : a = tips n
  · subst a
    simp [vertical, last, weight]
    ring
  have hc : a.rem.card ≠ 0 := by
    simpa [rem, tips] using (mt Vertex.ext ha)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hc
  rw [ite_eq_right ha, Finset.sum_congr rfl (g := fun _ =>
    (k.factorial : T) * j^(a.deg+1) *
      (-(Cx.sign a.deg : T) * e.body a (arity a) (y.val a _))) ?_]
  · rw [vertical, weight, Finset.sum_const, hk, Nat.factorial_succ, Nat.cast_mul,
      nsmul_eq_mul]
    ring
  · intro i hi
    rw [hor_endAt e y a hi, weight, deg_endAt hi, rem_endAt,
      Finset.card_erase_of_mem hi, hk, Nat.succ_sub_one]

variable {P' : BoxPresheaf n} {T' : Type*} [CommRing T'] {j' : T'} (e' : Echo P' T' j')

lemma total_map (f : T →+* T') (hj : f j = j')
    (x : ((cell n).coh P).E ((n:ℤ)+1)) (x' : ((cell n).coh P').E ((n:ℤ)+1))
    (h : ∀ a q, f (e.base a q (x.val a q)) = e'.base a q (x'.val a q)) :
    f (e.total x) = e'.total x' := by
  simp [total, weight, h, hj]

lemma total_mul (s : T) (x x' : ((cell n).coh P).E ((n:ℤ)+1))
    (h : ∀ a q, e.base a q (x'.val a q) = s * e.base a q (x.val a q)) :
    e.total x' = s * e.total x := by
  simp only [total, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm ..)

lemma total_frob {j' : T} (s : T) (e' : Echo P' T j') (hj : j' = s * j)
    (x : ((cell n).coh P).E ((n:ℤ)+1)) (x' : ((cell n).coh P').E ((n:ℤ)+1))
    (h : ∀ a q, e'.base a q (x'.val a q) = s^(a.rem.card+1) * e.base a q (x.val a q)) :
    e'.total x' = s^(n+1) * e.total x := by
  simp only [total, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [weight, weight, show s^(n+1)=s^(a.deg+a.rem.card+1) by rw [a.deg_rem]]
  subst j'
  ring

lemma total_single (x : ((cell n).coh P).E ((n:ℤ)+1))
    (h : ∀ a : Vertex n, a ≠ full n → ∀ q, x.val a q = 0) :
    e.total x = (n.factorial : T) * e.base (full n) (n+1) (x.val (full n) _) := by
  simp only [total, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Fintype.sum_eq_single (full n) (fun a ha => by simp [h a ha])]
  have hr : arity (full n) = n := by simp [arity]
  rw [hr]
  simp [weight]

end Echo

end OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector
