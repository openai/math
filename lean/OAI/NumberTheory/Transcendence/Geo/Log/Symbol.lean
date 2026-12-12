module

public import OAI.NumberTheory.Transcendence.Geo.Log.WeightWords
public import OAI.NumberTheory.Transcendence.Geo.Log.Hol
public import OAI.NumberTheory.Transcendence.Geo.Cx.Subquot
public import OAI.NumberTheory.Transcendence.Deep.CDGA.Cx
import OAI.NumberTheory.Transcendence.Geo.Log.UnitDlog

/-!
# Symbol maps into weight gr

Holomorphic ring case. For each label subset t of cardinality m, we
define a morphism of complexes
```
  symbol_z,t : ord(A)[-m] → gr_m log(A)
```
by left multiplication by the word on t using the local equations z.
In a free chart, the images of these generate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.LogResidue

open Analytic Diff Prelog Function

variable {A B : Type} [CommRing A] [Algebra ℂ A] [HolRing A] {P : Prelog A}
  [CommRing B] [Algebra ℂ B] [HolRing B] {Q : Prelog B}

abbrev ord (A : Type) [CommRing A] [Algebra ℂ A] [HolRing A] :=
  hol (units A)

def opull (f : HolRing.Hom A B) : (ord A).cdga.Hom (ord B).cdga :=
  (allows_hol f (unitsMap _)).map

variable (hp : P.IsLog)

def incl : (ord A).cdga.Hom (hol P).cdga :=
  (allows_hol (HolRing.Hom.id _) (unitsHom hp _)).map

@[simp] lemma opull_of (f : HolRing.Hom A B) (a) :
    (opull f).f ((ord A).of a) = (ord B).of (f a) :=
  (allows_hol f (unitsMap _)).map_of a

@[simp] lemma opull_Dx (f : HolRing.Hom A B) (a) :
    (opull f).f ((ord A).Dx a) = (ord B).Dx (f a) :=
  (allows_hol f (unitsMap _)).map_Dx a

@[simp] lemma incl_of (a) :
    (incl hp).f ((ord A).of a) = (hol P).of a :=
  (allows_hol (HolRing.Hom.id _) (unitsHom hp _)).map_of a

@[simp] lemma incl_Dx (a) :
    (incl hp).f ((ord A).Dx a) = (hol P).Dx a :=
  (allows_hol (HolRing.Hom.id _) (unitsHom hp _)).map_Dx a

lemma opull_inverse {f : HolRing.Hom A B} {g : HolRing.Hom B A} (h : LeftInverse g f) (x) :
    (opull g).f ((opull f).f x) = x := by
  induction x using units_forms_induction with
  | of | Dx => simp [h _]
  | mul _ _ i k | add _ _ i k => simp [i, k]

set_option backward.isDefEq.respectTransparency false in
lemma map_incl (hq : Q.IsLog) (f : HolRing.Hom A B) (φ : P.Hom Q f.toRingHom) (x) :
    (allows_hol f φ).map.f ((incl hp).f x) = (incl hq).f ((opull f).f x) := by
  induction x using units_forms_induction with
  | of | Dx => simp
  | mul _ _ i k | add _ _ i k => simp only [map_mul, map_add]; rw [i, k]

lemma incl_weight (x) : (hol P).Weight 0 ((incl hp).f x) := by
  induction x using units_forms_induction with
  | of => rw [incl_of]; exact .of _ le_rfl
  | Dx => rw [incl_Dx]; exact .Dx _ le_rfl
  | mul _ _ i k => rw [map_mul]; exact i.mul_zero_weight k
  | add _ _ i k => rw [map_add]; exact i.add k

lemma incl_surj {x} (h : (hol P).Weight 0 x) : ∃ y, (incl hp).f y = x := by
  generalize hm : (0 : ℤ) = m at h
  induction h with
  | zero => exact ⟨0, map_zero _⟩
  | one => exact ⟨1, map_one _⟩
  | add _ _ i k =>
    obtain ⟨y, rfl⟩ := i hm
    obtain ⟨z, rfl⟩ := k hm
    exact ⟨_, map_add _ y z⟩
  | of_mul a _ i =>
    obtain ⟨y, rfl⟩ := i hm
    rw [← incl_of hp]; exact ⟨_, map_mul ..⟩
  | Dx_mul a _ i =>
    obtain ⟨y, rfl⟩ := i hm
    rw [← incl_Dx hp]; exact ⟨_, map_mul ..⟩
  | Dlog_mul _ ha _ =>
    rw [ha.eq_zero (by omega), mul_zero]
    exact ⟨0, map_zero _⟩

abbrev ordShift (A : Type) [CommRing A] [Algebra ℂ A] [HolRing A] (m : ℤ) :=
  (ord A).cdga.cx.shift (-m)

def pullShift (f : HolRing.Hom A B) (m : ℤ) : ordShift A m ⟶ₖ ordShift B m :=
  (opull f).cx.shift _

def weight (P : Prelog A) (m : ℤ) : (hol P).cdga.cx.Subcomplex where
  obj i := ((hol P).weightPiece i m).toAddSubgroup
  d_mem := by rintro i _ rfl x hx; exact Weight.d hx

abbrev gr (P : Prelog A) (m : ℤ) :=
  (weight P m).subquot (weight P (m-1))

abbrev π (P : Prelog A) (m : ℤ) :=
  (weight P m).πsq (weight P (m-1))

abbrev Index (ι : Type*) (m : ℤ) := {t : Finset ι // (t.card : ℤ) = m}

variable {ι : Type*} [LinearOrder ι] (z : ι → P.M) {m : ℤ} (t : Index ι m)

def lst := t.val.sort (· ≤ ·)

lemma length_lst : ((lst t).length : ℤ) = m := by simp [lst, t.property]

abbrev factor := (hol P).word z (lst t)

lemma factor_mem : factor z t ∈ (hol P).cdga.deg m := by
  simpa only [length_lst] using (hol P).word_mem z (lst t)

lemma factor_weight : (hol P).Weight m (factor z t) :=
  (hol P).weight_mem (factor_mem ..)

def mark : ordShift A m ⟶ₖ (weight P m).cx where
  f i := {
    toFun x := ⟨⟨factor z t * (incl hp).f x.val,
      (hol P).cdga.mul_mem_of_add_eq (by omega) (factor_mem ..) ((incl hp).map_mem x.property)⟩,
      (factor_weight z t).mul_zero_weight (incl_weight hp _)⟩
    map_zero' := by
      refine Subtype.ext (GA.Piece.ext ?_)
      change factor z t * (incl hp).f 0 = 0
      rw [map_zero, mul_zero]
    map_add' x y := by
      refine Subtype.ext (GA.Piece.ext ?_)
      change factor z t * (incl hp).f (x.val + y.val) = _ + _
      rw [map_add, mul_add]
  }
  comm := by
    rintro i _ rfl x
    refine Subtype.ext (GA.Piece.ext ?_)
    change (hol P).cdga.d (factor z t * (incl hp).f x.val) =
      factor z t * (incl hp).f (Cx.sign (-m) • (ord A).cdga.d x.val)
    rw [CDGA.d_mul_degree (factor_mem ..), d_word, zero_mul, zero_add,
      map_zsmul, (incl hp).map_d, Cx.sign_neg, mul_smul_comm]

def tag : ordShift A m ⟶ₖ gr P m :=
  (π P m).comp (mark hp z t)

variable {i : ℤ}

lemma tag_zero (x : (ordShift A m).E i) :
    (tag hp z t).f i x = 0 ↔ (hol P).Weight (m-1) (factor z t * (incl hp).f x.val) :=
  (weight P m).πsq_eq_zero (weight P (m-1)) _

lemma tag_congr (z' : ι → P.M) (h : ∀ j ∈ t.val, ∃ u, IsUnit (P.α u) ∧ z j = u * z' j) :
    tag hp z t = tag hp z' t := by
  refine Cx.Hom.ext fun i x => sub_eq_zero.mp ?_
  change ((π P m).f i) _ - ((π P m).f i) _ = 0
  rw [← map_sub]
  refine ((weight P m).πsq_eq_zero (weight P (m-1)) _).mpr ?_
  change (hol P).Weight (m-1)
    (factor z t * (incl hp).f x.val - factor z' t * (incl hp).f x.val)
  rw [← sub_mul]
  exact Weight.mul_zero_weight
    (by simpa only [length_lst] using (hol P).word_congr z z' (lst t) (by simpa [lst] using h))
    (incl_weight hp _)

lemma tag_induction (hz : P.IsFreeChart z) (p : (gr P m).E i → Prop) (zero : p 0)
    (add : ∀ x y, p x → p y → p (x+y)) (sym : ∀ t x, p ((tag hp z t).f i x))
    (x) : p x := by
  obtain ⟨x, rfl⟩ := (weight P m).πsq_surjective (weight P (m-1)) i x
  let q (a : (hol P).Forms) := ∀ y : (weight P m).cx.E i,
    y.val.val = (hol P).graded.proj i a → p ((π P m).f i y)
  let project (a : (hol P).Forms) (ha : (hol P).Weight m a) : (weight P m).cx.E i :=
    ⟨⟨_, (hol P).graded.proj_mem i a⟩, ha.proj i⟩
  refine weight_induction hp hz (a := x.val.val) x.property q ?_ ?_ ?_
    x (by rw [(hol P).graded.proj_single x.val.property, ite_eq_left rfl])
  · intro a ha y e
    have : (π P m).f i y = 0 := ((weight P m).πsq_eq_zero _ _).mpr
      (show (hol P).Weight (m-1) y.val.val from e.symm ▸ ha.proj i)
    rw [this]
    exact zero
  · intro a b ha hb qa qb y e
    rw [map_add] at e
    rw [show y = project a ha + project b hb from Subtype.ext (GA.Piece.ext e), map_add]
    exact add _ _ (qa _ rfl) (qb _ rfl)
  · intro s hs b hb y e
    let t : Index ι m := ⟨s, hs⟩
    obtain ⟨w, rfl⟩ := incl_surj hp hb
    let a : (ordShift A m).E i := ⟨_, (ord A).graded.proj_mem (i + -m) w⟩
    have : y = (mark hp z t).f i a := by
      refine Subtype.ext (GA.Piece.ext (e.trans ?_))
      change (hol P).graded.proj i (factor z t * (incl hp).f w) =
        factor z t * (incl hp).f ((ord A).graded.proj (i + -m) w)
      rw [(incl hp).map_proj (ord A).graded (hol P).graded,
        ← (hol P).graded.proj_mul_left (factor_mem ..), show m + (i + -m) = i by omega]
    rw [this]
    exact sym t a

def labelIdeal : Ideal A := Ideal.span {a | ∃ j ∈ t.val, P.α (z j) = a}

lemma factor_of {a : A} (ha : a ∈ labelIdeal z t) :
    (hol P).Weight (m-1) (factor z t * (hol P).of a) := by
  simpa only [length_lst] using (hol P).span_word z (l := lst t) (a := a) (by
    simpa [lst, labelIdeal] using ha)

lemma tag_dead (h : ∃ j ∈ t.val, IsUnit (P.α (z j))) (x : (ordShift A m).E i) :
    (tag hp z t).f i x = 0 := by
  obtain ⟨j, hj, hu⟩ := h
  have ht : labelIdeal z t = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨j, hj, rfl⟩) hu
  have w := factor_of z t (a := 1) (by simp [ht])
  rw [map_one, mul_one] at w
  exact (tag_zero ..).mpr (w.mul_zero_weight (incl_weight hp _))

lemma weight_sub {f : HolRing.Hom A B} {g : HolRing.Hom B A}
    (h : ∀ a, a - g (f a) ∈ labelIdeal z t) (w) :
    (hol P).Weight (m-1) (factor z t *
      ((incl hp).f w - (incl hp).f ((opull g).f ((opull f).f w)))) := by
  induction w using units_forms_induction with
  | of a =>
    rw [opull_of, opull_of, incl_of, incl_of, ← map_sub]
    exact factor_of z t (h a)
  | Dx a =>
    rw [opull_Dx, opull_Dx, incl_Dx, incl_Dx, ← map_sub, ← d_of]
    exact Weight.word_d_right z (factor_of z t (h a))
  | add _ _ x y =>
    simp only [map_add]
    rw [add_sub_add_comm, mul_add]
    exact x.add y
  | mul a b x y =>
    obtain ⟨c, hc, e⟩ := word_move z (incl_weight hp a) (lst t)
    change factor z t * _ = c * factor z t at e
    simp only [map_mul]
    rw [show ∀ a b c d : (hol P).Forms,
      a*b - c*d = a*(b-d) + (a-c)*d from fun _ _ _ _ => by rw [mul_sub, sub_mul]; abel,
      mul_add, ← mul_assoc, e, mul_assoc]
    refine ((hc.mul y).mono (zero_add _).le).add ?_
    rw [← mul_assoc]
    exact x.mul_zero_weight (incl_weight hp _)

structure Face (f : HolRing.Hom A B) : Prop where
  kernel : RingHom.ker f.toRingHom = labelIdeal z t
  split : ∃ g : HolRing.Hom B A, RightInverse g f
  domain : IsDomain B
  free : Module.Free B (ord B).Omega

namespace Face

variable {z t} {f : HolRing.Hom A B}

omit [LinearOrder ι] in
lemma pull_surjective (h : Face z t f) (i) : Surjective ((pullShift f m).f i) := by
  obtain ⟨g, hg⟩ := h.split
  intro x
  exact ⟨(pullShift g m).f i x, GA.Piece.ext (opull_inverse hg x.val)⟩

lemma tag_kernel (h : Face z t f) (x : (ordShift A m).E i)
    (hx : (pullShift f m).f i x = 0) : (tag hp z t).f i x = 0 := by
  obtain ⟨g, hg⟩ := h.split
  have he : (opull f).f x.val = 0 := congrArg GA.Piece.val hx
  have w := weight_sub hp z t (f := f) (g := g) (fun a => by
    rw [← h.kernel]; exact (show f (a - g (f a)) = 0 by rw [map_sub, hg (f a), sub_self])) x.val
  exact (tag_zero ..).mpr (by rwa [he, map_zero, map_zero, sub_zero] at w)

omit [LinearOrder ι] in
lemma vanishes (h : Face z t f) {j} (hj : j ∈ t.val) : f (P.α (z j)) = 0 := by
  change _ ∈ RingHom.ker f.toRingHom
  rw [h.kernel]
  exact Ideal.subset_span ⟨j, hj, rfl⟩

end Face

end OAI.NumberTheory.Transcendence.LogResidue
