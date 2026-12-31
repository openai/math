module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Ink

/-!
# Ink representation

Linear action of actors on free ink. Proof uses the joint (src,dst) matrix
embedding.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

lemma Step.Across.split {n : ℕ} {E A : Type} [CommRing A] {s : Step n E}
    {t : A} {x y : MatFamily n E A} (h : s.Across t x y) :
    ∃ z, s.near t z = x ∧ s.rev.near t z = y := by
  refine ⟨fun e => Matrix.of fun i j => if s.High e j then x e i j else y e i j, ?_⟩
  simp only [funext_iff,← Matrix.ext_iff,near,high_rev,Matrix.of_apply]
  rw [← forall_and]
  intro e
  rw [← forall_and]
  intro i
  rw [← forall_and]
  intro j
  have r := (s.across_iff_entries.mp h) e i j
  by_cases hi : s.High e i <;> by_cases hj : s.High e j <;> simp [hi,hj] at r ⊢ <;> grind

namespace Wall.Shape.Ink

variable {R : Roster} {S : Shape R} {A B : Type} [CommRing A] [CommRing B]

def far (t : S.Panel → A) (x : S.Ink A) : S.Ink A
  | .inl p => ((S.profile p.1).step p.2).rev.near (t p) (x (.inl p))
  | .inr i => x (.inr i)


def test (t : S.Panel → A) : S.Ink A →ₗ[A] S.Ink A × S.Ink A where
  toFun x := (near t x, far t x)
  map_add' x y := by
    ext (b|i) <;> simp [near,far,Step.near] <;> split <;> simp [mul_add]
  map_smul' a x := by
    ext (b|i) <;> simp [near,far,Step.near] <;> split <;> simp [mul_left_comm]

lemma test_injective (t : S.Panel → A) : Function.Injective (test t) := by
  intro x y h
  funext b
  have e₁ := congrFun (congrArg Prod.fst h) b
  have e₂ := congrFun (congrArg Prod.snd h) b
  cases b with
  | inl _ => exact Step.near_both_injective _ e₁ e₂
  | inr _ => exact e₁

lemma draw_one : draw (1 : S.Changes A) = 1 := by
  funext b
  cases b with
  | inl p =>
    ext e i j
    simp only [draw, Matrix.of_apply]
    split <;> rfl
  | inr _ => rfl

lemma test_one (t : S.Panel → A) : test t 1 = 1 := by
  ext (b|i) <;> simp [test,near,far,Step.near, Matrix.one_apply]; all_goals grind


def inkHom (f : A →+* B) : S.Ink A →+* S.Ink B where
  toFun := map f
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

def testHom (f : A →+* B) : S.Ink A × S.Ink A →+* S.Ink B × S.Ink B :=
  ((inkHom f).comp (RingHom.fst ..)).prod ((inkHom f).comp (RingHom.snd ..))

lemma map_test (f : A →+* B) {t : S.Panel → A} {t' : S.Panel → B}
    (h : ∀ p, f (t p) = t' p) (x : S.Ink A) :
    testHom f (test t x) = test t' (map f x) := by
  refine Prod.ext (map_near f h x) ?_
  change map f (far t x) = far t' (map f x)
  funext b
  cases b with
  | inl p => simp [map,far,Step.map_near,h]
  | inr _ => rfl

lemma test_mul (t : S.Panel → A) (x y : S.Ink A) :
    ∃ z, test t z = test t x * test t y := by
  have hx (x : S.Ink A) (p : S.Panel) := ((S.profile p.1).step p.2).across_near (t p) (x (.inl p))
  choose z hz using fun p => Step.Across.split (s := ((S.profile p.1).step p.2))
    ⟨(hx x p).1.mul_right (hx y p).1,(hx x p).2.mul_right (hx y p).2⟩
  refine ⟨fun | .inl p => z p | .inr i => x (.inr i) * y (.inr i), ?_⟩
  apply Prod.ext <;> funext b <;> cases b
  · exact (hz _).1
  · rfl
  · exact (hz _).2
  · rfl

variable {t : S.Panel → A} {a b : S.Changes A}

private lemma near_draw (ha : a.Fit t) (p : S.Panel) :
    near t (draw a) (.inl p) = Gauge.matrix ((a p.1).1 p.2).1 :=
  (edge ha p).near_raw

private lemma far_draw (ha : a.Fit t) (p : S.Panel) :
    far t (draw a) (.inl p) = Gauge.matrix ((a p.1).1 p.2).2 :=
  (edge ha p).rev_near_raw

lemma test_draw_mul (ha : a.Fit t) (hb : b.Fit t) :
    test t (draw (a * b)) = test t (draw a) * test t (draw b) := by
  apply Prod.ext <;> funext c <;> cases c <;>
    simp only [test, LinearMap.coe_mk, AddHom.coe_mk,
      Prod.fst_mul,Prod.snd_mul,Pi.mul_apply,
      near_draw (ha.mul hb),near_draw ha,near_draw hb,
      far_draw (ha.mul hb),far_draw ha,far_draw hb] <;> rfl

def spin (t : S.Panel → A) (a : S.Changes A) (x : S.Ink A) : S.Ink A :=
  (test_mul t (draw a) x).choose

lemma test_spin (t : S.Panel → A) (a : S.Changes A) (x : S.Ink A) :
    test t (spin t a x) = test t (draw a) * test t x :=
  (test_mul ..).choose_spec


lemma spin_draw (ha : a.Fit t) (hb : b.Fit t) :
    spin t a (draw b) = draw (a * b) :=
  test_injective t <| by rw [test_spin,test_draw_mul ha hb]

lemma spin_mul (ha : a.Fit t) (hb : b.Fit t) (x : S.Ink A) :
    spin t (a * b) x = spin t a (spin t b x) :=
  test_injective t <| by rw [test_spin,test_spin,test_spin,test_draw_mul ha hb,mul_assoc]

lemma map_spin (f : A →+* B) {t' : S.Panel → B} (h : ∀ p, f (t p) = t' p)
    (a : S.Changes A) (x : S.Ink A) :
    map f (spin t a x) = spin t' (Changes.map f a) (map f x) :=
  test_injective t' <| by
    rw [← map_test _ h,test_spin,map_mul,map_test _ h,map_test _ h,test_spin,draw_map]

variable (t)

lemma spin_one (x : S.Ink A) : spin t 1 x = x :=
  test_injective t <| by rw [test_spin,draw_one,test_one,one_mul]

def spinLinear (a : S.Changes A) : S.Ink A →ₗ[A] S.Ink A where
  toFun := spin t a
  map_add' x y := test_injective t <| by simp only [test_spin,map_add,mul_add]
  map_smul' c x := test_injective t <| by simp only [test_spin,map_smul,mul_smul_comm,RingHom.id_apply]

lemma tint_mul (x y : S.Ink A) : tint (x * y) = tint x * tint y := by
  simp [tint, Matrix.det_mul,Finset.prod_mul_distrib]

lemma tint_spin (a : S.Changes A) (x : S.Ink A) :
    tint (near t (spin t a x)) = tint (near t (draw a)) * tint (near t x) := by
  rw [show near t (spin t a x) = near t (draw a) * near t x from
     congrArg Prod.fst (test_spin t a x), tint_mul]

def arches (S : Shape R) : ℕ := ∑ b : S.Block, ∑ _e : b.Factors, b.count

lemma tint_smul (c : A) (x : S.Ink A) :
    tint (near t (c • x)) = c ^ arches S * tint (near t x) := by
  rw [show near t (c • x) = c • near t x from congrArg Prod.fst ((test t).map_smul c x)]
  simp only [tint,Pi.smul_apply,Matrix.det_smul,Fintype.card_fin,Finset.prod_mul_distrib,
    arches,Finset.prod_pow_eq_pow_sum]

variable {t}

private lemma ink_square {f : A →+* B} (hz : ∀ x y, f x = 0 → f y = 0 → x * y = 0)
    (x y : S.Ink A) (hx : map f x = 0) (hy : map f y = 0) :
    x * y = 0 := by
  ext b e i j
  simp only [Pi.mul_apply, Matrix.mul_apply,Pi.zero_apply,Matrix.zero_apply]
  exact Finset.sum_eq_zero fun k _ => hz _ _
    (congrArg (fun z => z b e i k) hx) (congrArg (fun z => z b e k j) hy)


lemma draw_mul_square (ha : a.Fit t) (hb : b.Fit t)
    {f : A →+* B} (hz : ∀ x y, f x = 0 → f y = 0 → x * y = 0)
    (h : map f (draw a) = 1) (k : map f (draw b) = 1) :
    draw (a * b) = draw a + (draw b - 1) := by
  apply test_injective t
  rw [test_draw_mul ha hb,map_add,map_sub,test_one]
  have aux (x : S.Ink A) (hx : map f x = 1) :
      testHom f (test t x - 1) = 0 := by
    rw [map_sub,map_one,map_test f (t' := f ∘ t) (fun _ => rfl),hx,test_one,sub_self]
  have q : (test t (draw a) - 1) * (test t (draw b) - 1) = 0 := by
    exact Prod.ext
      (ink_square hz _ _ (congrArg Prod.fst (aux _ h)) (congrArg Prod.fst (aux _ k)))
      (ink_square hz _ _ (congrArg Prod.snd (aux _ h)) (congrArg Prod.snd (aux _ k)))
  rw [sub_mul,mul_sub,mul_one,one_mul] at q
  rwa [← sub_eq_zero,← sub_sub]

def unpack : S.Ink A ≃ₗ[A] (S.Entry → A) where
  toFun x := fun | ⟨b,e,i,j⟩ => x b e i j
  invFun v b e := Matrix.of fun i j => v ⟨b,e,i,j⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma unpack_map (f : A →+* B) (x : S.Ink A) :
    unpack (map f x) = f ∘ unpack x := rfl

lemma map_pack (f : A →+* B) (v : S.Entry → A) :
    map f (unpack.symm v) = unpack.symm (f ∘ v) := rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Ink
