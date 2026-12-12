import OAI.RepresentationTheory.Graded.CobarGenerators

/-!
Extending maps on homogeneous generators to the graded category, with control in low degrees.
-/

namespace OAI.RepresentationTheory.Graded

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Algebraic
open scoped TensorProduct
open MatrixKernel CurrentAlgebra

universe v u

variable {I G N : Type} [Group G] [Group N]
variable {O : CoordinateRing G} {R : DilationGroup N} {X : I → MatrixModule O} {i j k : I}
variable {K : ReductiveAction R O}

variable {A B : Morita.IndexedCategory I}

namespace FreeExtension

lemma compose_assoc {l : I} (x : A.homComplex k l) (y : A.homComplex j k) (z : A.homComplex i j) :
    (x ⋈ y) ⋈ z = x ⋈ y ⋈ z := (A.assoc ..).symm

lemma compose_grade {d e : Degree} {x : A.homComplex j k} {y : A.homComplex i j}
    (hx : x ∈ (A.homComplex j k).G d) (hy : y ∈ (A.homComplex i j).G e) :
    x ⋈ y ∈ (A.homComplex i k).G (d+e) := (A.compPair ..).deg hx hy

structure ScalarAction (X : I → MatrixModule O) (A : Morita.IndexedCategory I) where
  includeScalars {i j : I} : ScalarIntertwiner X i j →ₗ[ℂ] A.homComplex i j
  unit (i : I) : includeScalars (identityMatrix X i) = A.id i
  mul {i j k : I} (x : ScalarIntertwiner X j k) (y : ScalarIntertwiner X i j) :
    includeScalars (compose x y) = includeScalars x ⋈ includeScalars y
  grade {i j : I} (x : ScalarIntertwiner X i j) : includeScalars x ∈ (A.homComplex i j).G 0
  closed {i j : I} (x : ScalarIntertwiner X i j) : (A.homComplex i j).d (includeScalars x) = 0

def canonicalAction (K : ReductiveAction R O) (X : I → MatrixModule O) :
    ScalarAction X (K.cobarCategory X) where
  includeScalars := K.cobarHomScalar X
  unit i := by
    classical
    apply Subtype.ext
    change (identityMatrix X i).val.map (algebraMap ℂ _) =
      ((X i).ident (K.equivariantDGA False).acts).val
    rw [identityMatrix_val, MatrixModule.ident_val, Matrix.map_one] <;> simp
  mul x y := Subtype.ext (Matrix.map_mul (L := x.val) (M := y.val)
    (f := algebraMap ℂ _))
  grade _ := MatrixModule.includeScalar_gr ..
  closed _ := MatrixModule.includeScalar_d ..

variable {p : ScalarAction X A} {q : ScalarAction X B}

namespace ScalarAction
variable (p)

lemma left_grade (x : ScalarIntertwiner X j k)
    {d} {y : A.homComplex i j} (hy : y ∈ (A.homComplex i j).G d) :
    p.includeScalars x ⋈ y ∈ (A.homComplex i k).G d :=
  (zero_add d) ▸ compose_grade (p.grade _) hy

lemma right_grade (x : ScalarIntertwiner X i j)
    {d} {y : A.homComplex j k} (hy : y ∈ (A.homComplex j k).G d) :
    y ⋈ p.includeScalars x ∈ (A.homComplex i k).G d :=
  (add_zero d) ▸ compose_grade hy (p.grade _)

def scalarBimodule : ScalarBimodule X (fun i j => (A.homComplex i j).V) where
  left := across A ∘ₗ p.includeScalars
  right := (across A).flip ∘ₗ p.includeScalars
  left_identityMatrix _ := by rw [LinearMap.comp_apply,p.unit]; exact A.id_comp ..
  right_identityMatrix _ := by rw [LinearMap.comp_apply,p.unit]; exact A.comp_id ..
  left_compose _ _ _ := by rw [LinearMap.comp_apply,p.mul]; exact compose_assoc ..
  right_compose _ _ _ := by rw [LinearMap.comp_apply,p.mul]; exact A.assoc ..
  left_right _ _ _ := A.assoc ..

end ScalarAction

structure BimoduleMap (p : ScalarAction X A) (q : ScalarAction X B) where
  app {i j : I} : A.homComplex i j →ₗ[ℂ] B.homComplex i j
  left {i j k : I} (x : ScalarIntertwiner X j k) (y : A.homComplex i j) :
    app (p.includeScalars x ⋈ y) = q.includeScalars x ⋈ app y
  right {i j k : I} (x : A.homComplex j k) (y : ScalarIntertwiner X i j) :
    app (x ⋈ p.includeScalars y) = app x ⋈ q.includeScalars y

namespace BimoduleMap

def PreservesDegree (f : BimoduleMap p q) :=
  ∀ ⦃i j d⦄, ∀ x ∈ (A.homComplex i j).G d, f.app x ∈ (B.homComplex i j).G d

def comp {C : Morita.IndexedCategory I} {r : ScalarAction X C} (g : BimoduleMap q r)
    (f : BimoduleMap p q) :
    BimoduleMap p r where
  app := g.app ∘ₗ f.app
  left _ _ := by rw [LinearMap.comp_apply,f.left,g.left]; rfl
  right _ _ := by rw [LinearMap.comp_apply,f.right,g.right]; rfl

def d (p : ScalarAction X A) : BimoduleMap p p where
  app := (A.homComplex _ _).d
  left x y := by
    unfold across
    rw [Pairing.diff _ (p.grade x), p.closed, Algebra.BigradedComplex.sign_zero]; simp
  right _ _ := by unfold across; rw [Pairing.deriv,p.closed]; simp

lemma invert (p : ScalarAction X A) (t : Reductive O) :
    ∃ f : BimoduleMap p p, ∀ ⦃i j⦄ (x : A.homComplex i j),
      (A.homComplex i j).d (f.app ((A.homComplex i j).d x)) = (A.homComplex i j).d x := by
  have h : p.scalarBimodule.Respects p.scalarBimodule (fun _ _ => (d p).app) :=
    ⟨(d p).left, fun x y => (d p).right y x⟩
  obtain ⟨g, r, e⟩ := h.pseudoinverse t
  exact ⟨⟨g _ _, r.left, fun x y => r.right y x⟩, fun _ _ _ => e ..⟩

def proj (p : ScalarAction X A) (d : Degree) : BimoduleMap p p where
  app := (A.homComplex _ _).cx.proj d
  left {i j k} x y := by
    induction y using (A.homComplex i j).cx.induction with
    | H e y hy =>
      by_cases h : d = e
      · subst e
        rw [(A.homComplex i k).cx.mem_component.mp (p.left_grade x hy),
            (A.homComplex i j).cx.mem_component.mp hy]
      · rw [Grading.proj_eq_zero_of_ne _ h (p.left_grade x hy), Grading.proj_eq_zero_of_ne _ h hy,
            map_zero]
    | A => simp [*]
  right {i j k} x y := by
    induction x using (A.homComplex j k).cx.induction with
    | H e x hx =>
      by_cases h : d = e
      · subst e
        rw [(A.homComplex i k).cx.mem_component.mp (p.right_grade y hx),
            (A.homComplex j k).cx.mem_component.mp hx]
      · rw [Grading.proj_eq_zero_of_ne _ h (p.right_grade y hx), Grading.proj_eq_zero_of_ne _ h hx,
          map_zero, LinearMap.zero_apply]
    | A => simp [*]

lemma vary' (f : Degree → BimoduleMap p q) :
    ∃ g : BimoduleMap p q, ∀ ⦃i j d⦄, ∀ x ∈ (A.homComplex i j).G d, g.app x = (f d).app x := by
  choose g e using fun i j => vary (A.homComplex i j).cx.toGrading (fun d => (f d).app)
  refine ⟨⟨g _ _, ?_, ?_⟩, fun _ _ _ _ => e _ _ _ _⟩
  · intro i j k x y
    induction y using (A.homComplex i j).cx.induction with
    | H d y hy =>
      rw [e _ _ _ _ (p.left_grade x hy), e _ _ _ _ hy, (f d).left]
    | A => simp [*]
  · intro i j k x y
    induction x using (A.homComplex j k).cx.induction with
    | H d x hx =>
      rw [e _ _ _ _ (p.right_grade y hx), e _ _ _ _ hx, (f d).right]
    | A => simp [*]

lemma vgraded (f : Degree → BimoduleMap p q) :
    ∃ g : BimoduleMap p q, g.PreservesDegree ∧ ∀ ⦃i j d⦄, ∀ x ∈ (A.homComplex i j).G d,
      g.app x = (B.homComplex i j).cx.proj d ((f d).app x) := by
  obtain ⟨g, e⟩ := vary' (fun d => (proj q d).comp (f d))
  exact ⟨g, fun _ _ _ _ h => by rw [e _ h]; exact ⟨_, rfl⟩, e⟩

open Filter

lemma exists_eventual_gradedMap {T : Type*} (l : Filter T) [l.NeBot] (f : T → BimoduleMap p q)
    (hf : ∀ t, (f t).PreservesDegree)
    (h : ∀ ⦃i j d⦄, ∀ x ∈ (A.homComplex i j).G d, ∃ y, ∀ᶠ t in l, (f t).app x = y) :
    ∃ g : BimoduleMap p q, g.PreservesDegree ∧ ∀ ⦃i j⦄ (x : A.homComplex i j), ∀ᶠ t in l, (f t).app x =
      g.app x := by
  choose g e using fun i j =>
    exists_eventual_linearMap (A.homComplex i j).cx.toGrading l (fun t => (f t).app) fun _ x hx => h x hx
  have hk {i j d} (x : A.homComplex i j) (hx : x ∈ (A.homComplex i j).G d) :
      g i j x ∈ (B.homComplex i j).G d := by
    obtain ⟨t, e⟩ := (e i j x).exists
    rw [← e]; exact hf t x hx
  refine ⟨⟨g _ _, ?_, ?_⟩, @hk, e⟩
  · intro i j k x y
    obtain ⟨t, a, b⟩ := ((e _ _ (p.includeScalars x ⋈ y)).and (e _ _ y)).exists
    rw [← a, ← b, (f t).left]
  · intro i j k x y
    obtain ⟨t, a, b⟩ := ((e _ _ (x ⋈ p.includeScalars y)).and (e _ _ x)).exists
    rw [← a, ← b, (f t).right]

end BimoduleMap

lemma TensorGeneration.splice (S : TensorGeneration K X)
    {P : K.cobarHom X i k → Prop}
    (bill : ∀ x, P ((canonicalAction K X).includeScalars x))
    (add : ∀ x y, P x → P y → P (x+y))
    (step : ∀ j (x : K.cobarHom X j k) m,
      ∀ y ∈ (K.cobarHom X i j).G (bidegree 1 m),
        P (x ⋈ y)) : ∀ z, P z := by
  have z : P 0 := by simpa using bill 0
  refine fun x => (K.cobarHom X i k).cx.induction x ?_ add
  intro d y hy
  by_cases n : y = 0
  · rwa [n]
  obtain ⟨(_|a),b,rfl,_,h⟩ := K.mat_within hy n
  · obtain rfl := h rfl
    obtain ⟨_, rfl⟩ := K.mat_zero hy
    exact bill _
  · exact S.splitLast hy z add fun _ _ _ _ _ _ _ _ _ hx _ => step _ _ _ _ hx

lemma splitLast_includeScalars (x : ScalarIntertwiner X i j) :
    splitLastMap ((canonicalAction K X).includeScalars x) = 0 := by
  apply Subtype.ext; apply Matrix.ext; intro a b
  change splitLastGenerator R (algebraMap ℂ _ _) = 0
  rw [Algebra.algebraMap_eq_smul_one, map_smul, pullGenerator_one, smul_zero]

abbrev ExtensionMap (K : ReductiveAction R O) (q : ScalarAction X B) :=
  BimoduleMap (canonicalAction K X) q

lemma TensorGeneration.extension_mul_generator (S : TensorGeneration K X) (f : ExtensionMap K q) :
    ∃ g : ExtensionMap K q, ∀ ⦃i j k m⦄ (x : K.cobarHom X j k),
      ∀ y ∈ (K.cobarHom X i j).G (bidegree 1 m),
        g.app (x ⋈ y) = f.app x ⋈ f.app y := by
  have a (i k : I) :
      ∃ l : tensorHom K X i k →ₗ[ℂ] B.homComplex i k,
        ∀ j (x : K.cobarHom X j k) y, l (fuse x y) = f.app x ⋈ f.app y := by
    refine S.read (fun _ => ((across B).compl₂ f.app) ∘ₗ f.app) ?_
    intro j j' x s y
    change f.app (x ⋈ (canonicalAction K X).includeScalars s) ⋈ f.app y =
      f.app x ⋈ f.app ((canonicalAction K X).includeScalars s ⋈ y)
    rw [f.right, f.left, compose_assoc]
  choose l e using a
  let g {i k} := l i k ∘ₗ splitLastMap
  have z {i j} (x : ScalarIntertwiner X i j) : g ((canonicalAction K X).includeScalars x) = 0 := by
    rw [show g _ = l i j (splitLastMap _) from rfl, splitLast_includeScalars, map_zero]
  have h {i j k m} (x : K.cobarHom X j k) (y : K.cobarHom X i j)
      (hy : y ∈ (K.cobarHom X i j).G (bidegree 1 m)) :
      g (x ⋈ y) = f.app x ⋈ f.app y := by
    unfold g; rw [LinearMap.comp_apply, fuse_letter _ hy, e]
  refine ⟨⟨g, ?_, ?_⟩, @h⟩
  · intro i j k x
    refine S.splice ?_ (by intros; simp [*]) ?_
    · intro y
      rw [← (canonicalAction K X).mul, z, z, map_zero]
    · intro _ u _ v hv
      rw [← compose_assoc, h _ _ hv, h _ _ hv, f.left, compose_assoc]
  · intro i j k x y
    revert x; refine S.splice ?_ (by intros; simp [*]) ?_
    · intro x
      rw [← (canonicalAction K X).mul, z, z, map_zero, LinearMap.zero_apply]
    · intro _ u _ v hv
      rw [compose_assoc, h _ _ ((canonicalAction K X).right_grade y hv),
        h _ _ hv, f.right, compose_assoc]

variable (w : ExtensionMap K q) (r : BimoduleMap q q)

structure Step (f g : ExtensionMap K q) : Prop where
  low {i j d} (hd : d.2 ≤ 2) {x : K.cobarHom X i j} (hx : x ∈ (K.cobarHom X i j).G d) :
    g.app x = w.app x
  lift {i j m} (hm : 1 < m) {x : K.cobarHom X i j} (hx : x ∈ (K.cobarHom X i j).G (bidegree 1 m)) :
    g.app x = (B.homComplex i j).cx.proj (bidegree 1 m) (r.app (f.app ((K.cobarHom X i j).d x)))
  mul {i j k d a b} (hd : 0 < d)
    {x : K.cobarHom X j k} {y : K.cobarHom X i j}
    (hx : x ∈ (K.cobarHom X j k).G (bidegree d a))
    (hy : y ∈ (K.cobarHom X i j).G (bidegree 1 b)) :
    g.app (x ⋈ y) = f.app x ⋈ f.app y

lemma TensorGeneration.step (S : TensorGeneration K X) (hw : w.PreservesDegree)
    (f : ExtensionMap K q) (hf : f.PreservesDegree) :
    ∃ g : ExtensionMap K q, g.PreservesDegree ∧ Step w r f g := by
  obtain ⟨l, t⟩ := S.extension_mul_generator f
  obtain ⟨g, h, e⟩ := BimoduleMap.vgraded fun d =>
    if 1 < totalDegree d then l else if d.2 ≤ 2 then w
      else r.comp (f.comp (BimoduleMap.d _))
  refine ⟨g, h, ⟨?_, ?_, ?_⟩⟩
  · intro i j d hd x hx
    by_cases n : x = 0
    · rw [n, map_zero, map_zero]
    have v : ¬ 1 < totalDegree d := by
      obtain ⟨a, b, rfl, le, _⟩ := K.mat_within hx n
      change 2 * (b : ℤ) ≤ 2 at hd
      rw [δ_bidegree]
      omega
    rw [e _ hx, ite_eq_right v, ite_eq_left hd, (B.homComplex i j).cx.mem_component.mp (hw x hx)]
  · intro i j m hm x hx
    rw [e _ hx, ite_eq_right (by rw [δ_bidegree]; omega), ite_eq_right (by
      change ¬ 2 * (m : ℤ) ≤ 2; omega)]
    rfl
  · intro i j k d a b hd x y hx hy
    rw [e _ (compose_grade hx hy), ite_eq_left (by rw [bidegree_add, δ_bidegree]; omega),
      t _ _ hy, (B.homComplex i k).cx.mem_component.mp (compose_grade (hf x hx) (hf y hy))]

end FreeExtension

end

end OAI.RepresentationTheory.Graded

/-! Free extension with boundary-resolving property. -/

namespace OAI.RepresentationTheory.Graded

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Algebraic
open scoped TensorProduct
open MatrixKernel CurrentAlgebra
open FreeExtension

universe v u

open Filter

variable {I G N : Type} [Group G] [Group N]
variable {O : CoordinateRing G} {R : DilationGroup N} {X : I → MatrixModule O} {i j k : I}
variable {K : ReductiveAction R O}

variable {B : Morita.IndexedCategory I} {q : ScalarAction X B}

lemma ReductiveAction.cobarHom_bound (K : ReductiveAction R O) {d m : ℕ}
    {x : K.cobarHom X i j} (hx : x ∈ (K.cobarHom X i j).G (bidegree d m)) (hn : x ≠ 0) :
    d ≤ m ∧ (d = 0 → m = 0) := by
  obtain ⟨_, _, e, g⟩ := K.mat_within hx hn
  obtain ⟨rfl, rfl⟩ := bidegree_inj.mp e
  exact g

variable {w : ExtensionMap K q} {r : BimoduleMap q q}

lemma FreeExtension.TensorGeneration.settled (S : TensorGeneration K X)
    (f : ℕ → ExtensionMap K q) (hf : ∀ n, Step w r (f n) (f (n+1)))
    {d : Degree} {x : K.cobarHom X i j} (hx : x ∈ (K.cobarHom X i j).G d) :
    ∃ y, ∀ᶠ n in atTop, (f n).app x = y := by
  have z {i j} : ∃ y, ∀ᶠ n in atTop, (f n).app (0 : K.cobarHom X i j) = y :=
    ⟨_, Eventually.of_forall fun _ => map_zero _⟩
  suffices h : ∀ (m : ℕ) {i j d} {x : K.cobarHom X i j},
      x ∈ (K.cobarHom X i j).G (bidegree d m) → ∃ y, ∀ᶠ n in atTop, (f n).app x = y by
    by_cases n : x = 0
    · rw [n]; exact z
    obtain ⟨_, _, rfl, _⟩ := K.mat_within hx n
    exact h _ hx
  clear d x hx
  intro m
  induction m using Nat.strongRecOn
  rename_i m ih
  have high {i j d} (hd : 0 < d) {x : K.cobarHom X i j}
      (hx : x ∈ (K.cobarHom X i j).G (bidegree (d+1) m)) :
      ∃ y, ∀ᶠ n in atTop, (f n).app x = y := by
    refine S.splitLast hx (P := fun x => ∃ y, ∀ᶠ n in atTop, (f n).app x = y) z ?_ ?_
    · rintro x y ⟨u, e⟩ ⟨v, g⟩
      exact ⟨u+v, (e.and g).mono fun _ ⟨a, b⟩ => by rw [map_add, a, b]⟩
    · intro a b p e k u hu nz v hv _
      have le := (K.cobarHom_bound hu nz).1
      obtain ⟨x', h⟩ := ih a (by omega) hu
      obtain ⟨y', g⟩ := ih b (by omega) hv
      refine ⟨x' ⋈ y', ?_⟩
      rw [← map_add_atTop_eq_nat 1, eventually_map]
      filter_upwards [h, g] with n a b
      rw [(hf n).mul hd hu hv, a, b]
  intro i j d x hx
  by_cases hm : 1 < m
  · match d with
    | 0 =>
      by_cases n : x = 0
      · rw [n]; exact z
      have := (K.cobarHom_bound hx n).2 rfl
      omega
    | 1 =>
      have hy := (K.cobarHom X i j).cx.d_mem hx
      rw [bidegree_step] at hy
      obtain ⟨y, h⟩ := high (by decide) hy
      refine ⟨(B.homComplex i j).cx.proj (bidegree 1 m) (r.app y), ?_⟩
      rw [← map_add_atTop_eq_nat 1, eventually_map]
      filter_upwards [h] with n e
      rw [(hf n).lift hm hx, e]
    | d+2 => exact high (by omega) hx
  · refine ⟨w.app x, ?_⟩
    rw [← map_add_atTop_eq_nat 1, eventually_map]
    exact Eventually.of_forall fun n =>
      (hf n).low (by change 2 * (m : ℤ) ≤ 2; omega) hx

lemma FreeExtension.TensorGeneration.fixed (S : TensorGeneration K X) (hw : w.PreservesDegree)
    (r : BimoduleMap q q) :
    ∃ g : ExtensionMap K q, g.PreservesDegree ∧ Step w r g g := by
  let T := {f : ExtensionMap K q // f.PreservesDegree}
  have h (f : T) : ∃ g : T, Step w r f.1 g.1 := by
    obtain ⟨_, p, e⟩ := S.step w r hw _ f.2
    exact ⟨⟨_, p⟩, e⟩
  choose F e using h
  let f' : ℕ → T := Nat.rec ⟨w, hw⟩ fun _ => F
  let f n := (f' n).1
  have hf (n) : Step w r (f n) (f (n+1)) := e _
  obtain ⟨g, p, t⟩ :=
    FreeExtension.BimoduleMap.exists_eventual_gradedMap atTop f (fun n => (f' n).2)
    (fun _ _ _ _ h => S.settled f hf h)
  have u {i j} (x : K.cobarHom X i j) : ∀ᶠ n in atTop, (f (n+1)).app x = g.app x :=
    (tendsto_add_atTop_nat 1).eventually (t x)
  refine ⟨g, p, ⟨?_, ?_, ?_⟩⟩
  · intro i j d hd x hx
    obtain ⟨n, a⟩ := (u x).exists
    rw [← a, (hf n).low hd hx]
  · intro i j m hm x hx
    obtain ⟨n, a, b⟩ := ((u x).and (t ((K.cobarHom X i j).d x))).exists
    rw [← a, ← b, (hf n).lift hm hx]
  · intro i j k d a b hd x y hx hy
    obtain ⟨n, c, e, g⟩ := ((u (x ⋈ y)).and ((t x).and (t y))).exists
    rw [← c, ← e, ← g, (hf n).mul hd hx hy]

lemma FreeExtension.TensorGeneration.multiplies (S : TensorGeneration K X) (g : ExtensionMap K q)
    (s : Step w r g g)
    (c : ∀ ⦃i j⦄ (x : ScalarIntertwiner X i j), g.app ((canonicalAction K X).includeScalars x) =
        q.includeScalars x) :
    ∀ ⦃i j k⦄ (x : K.cobarHom X j k) (y : K.cobarHom X i j),
      g.app (x ⋈ y) = g.app x ⋈ g.app y := by
  have a {i j k b} (x : K.cobarHom X j k) {y : K.cobarHom X i j}
      (hy : y ∈ (K.cobarHom X i j).G (bidegree 1 b)) :
      g.app (x ⋈ y) = g.app x ⋈ g.app y := by
    induction x using (K.cobarHom X j k).cx.induction with
    | H d x hx =>
      by_cases n : x = 0
      · simp [n]
      obtain ⟨(_|d),a,rfl,_,h⟩ := K.mat_within hx n
      · obtain rfl := h rfl
        obtain ⟨u, hu⟩ := K.mat_zero hx
        rw [← show (canonicalAction K X).includeScalars u = x from hu, g.left, c]
      · exact s.mul (by omega) hx hy
    | A => simp [*]
  intro i j k x y
  induction y using (K.cobarHom X i j).cx.induction with
  | A => simp [*]
  | H e y hy =>
    by_cases n : y = 0
    · simp [n]
    obtain ⟨d, m, rfl, -⟩ := K.mat_within hy n
    clear n
    induction d generalizing m i with
    | zero =>
      by_cases n : y = 0
      · simp [n]
      obtain rfl := (K.cobarHom_bound hy n).2 rfl
      obtain ⟨u, hu⟩ := K.mat_zero hy
      rw [← show (canonicalAction K X).includeScalars u = y from hu, g.right, c]
    | succ d ih =>
      refine S.splitLast hy (P := fun y => g.app (x ⋈ y) = g.app x ⋈ g.app y)
        (by simp) (by intros; simp [*]) ?_
      intro _ _ _ _ _ u hu _ v hv _
      rw [← compose_assoc, a _ hv, ih u _ hu, a _ hv, compose_assoc]

structure FreeExtension.InitialMap (K : ReductiveAction R O) (X : I → MatrixModule O)
    (B : Morita.IndexedCategory I) where
  app {i j : I} : Hom (K.cobarHom X i j) (B.homComplex i j)
  unit (i : I) : app ((K.cobarCategory X).id i) = B.id i
  left {i j k : I} (x : ScalarIntertwiner X j k) (y : K.cobarHom X i j) :
    app (K.cobarHomScalar X x ⋈ y) = app (K.cobarHomScalar X x) ⋈ app y
  right {i j k : I} (x : K.cobarHom X j k) (y : ScalarIntertwiner X i j) :
    app (x ⋈ K.cobarHomScalar X y) = app x ⋈ app (K.cobarHomScalar X y)

structure FreeExtension.ExtendedMap (w : InitialMap K X B) where
  app {i j : I} : K.cobarHom X i j →ₗ[ℂ] B.homComplex i j
  graded {i j d} {x : K.cobarHom X i j} (hx : x ∈ (K.cobarHom X i j).G d) :
    app x ∈ (B.homComplex i j).G d
  low {i j d} (hd : d.2 ≤ 2) {x : K.cobarHom X i j} (hx : x ∈ (K.cobarHom X i j).G d) :
    app x = w.app x
  mul {i j k : I} (x : K.cobarHom X j k) (y : K.cobarHom X i j) :
    app (x ⋈ y) = app x ⋈ app y
  resolve {i j m} (hm : 1 < m) {x : K.cobarHom X i j} (hx : x ∈ (K.cobarHom X i j).G (bidegree 1 m))
    (h : app ((K.cobarHom X i j).d x) ∈ (B.homComplex i j).d.range) :
    (B.homComplex i j).d (app x) = app ((K.cobarHom X i j).d x)

def FreeExtension.InitialMap.scalarAction (f : FreeExtension.InitialMap K X B) : ScalarAction X B where
  includeScalars := f.app.map ∘ₗ (canonicalAction K X).includeScalars
  unit _ := by rw [LinearMap.comp_apply,(canonicalAction K X).unit]; exact f.unit _
  mul _ _ := by rw [LinearMap.comp_apply,(canonicalAction K X).mul]; exact f.left _ _
  grade _ := f.app.preservesDegree ((canonicalAction K X).grade _)
  closed x := by
    rw [LinearMap.comp_apply, ← f.app.comm, (canonicalAction K X).closed, map_zero]

def FreeExtension.InitialMap.start (f : FreeExtension.InitialMap K X B) : ExtensionMap K f.scalarAction where
  app := f.app.map
  left := f.left
  right := f.right

theorem FreeExtension.TensorGeneration.turn (S : TensorGeneration K X) (f : FreeExtension.InitialMap K X B) :
    Nonempty (FreeExtension.ExtendedMap f) := by
  obtain ⟨r, e⟩ := FreeExtension.BimoduleMap.invert f.scalarAction K.reductive
  have h : f.start.PreservesDegree := fun _ _ _ _ hx => f.app.preservesDegree hx
  obtain ⟨g, hg, s⟩ := S.fixed h r
  have c {i j} (x : ScalarIntertwiner X i j) :
      g.app ((canonicalAction K X).includeScalars x) = f.scalarAction.includeScalars x :=
    s.low (by decide) ((canonicalAction K X).grade _)
  refine ⟨⟨g.app, fun hx => hg _ hx, s.low, fun x y => S.multiplies g s @c x y, ?_⟩⟩
  rintro i j m hm x hx ⟨y, hy⟩
  rw [s.lift hm hx, (B.homComplex i j).proj_d, ← hy, e, hy]
  exact (B.homComplex i j).cx.mem_component.mp (hg _ ((K.cobarHom X i j).cx.d_mem hx))

abbrev FreeExtension.AgreesLow {A B : Cochain} (f g : A →ₗ[ℂ] B) :=
  ∀ {d : Degree}, d.2 ≤ 2 → ∀ x ∈ A.G d, f x = g x

lemma FreeExtension.agreesLow_map {A B C D : Cochain} (a : Supported A) (b : Supported B)
    {f f' : A →ₗ[ℂ] C} {g g' : B →ₗ[ℂ] D}
    (e : AgreesLow f f') (h : AgreesLow g g') :
    AgreesLow (A := tensor A B) (B := tensor C D)
      (TensorProduct.map f g) (TensorProduct.map f' g') := by
  intro d hd t ht
  refine Tensor.on_degree A B
    (fun t => TensorProduct.map f g t = TensorProduct.map f' g' t)
    (by simp) ?_ (by intros; simp [*]) ht
  rintro i j rfl x hx y hy
  by_cases p : x = 0
  · simp [p]
  by_cases q : y = 0
  · simp [q]
  obtain ⟨_, m, rfl, -⟩ := a hx p
  obtain ⟨_, n, rfl, -⟩ := b hy q
  change 2 * (m : ℤ) + 2 * n ≤ 2 at hd
  change f x ⊗ₜ[ℂ] g y = f' x ⊗ₜ[ℂ] g' y
  rw [e (by change 2 * (m : ℤ) ≤ 2; omega) _ hx,
    h (by change 2 * (n : ℤ) ≤ 2; omega) _ hy]

end

end OAI.RepresentationTheory.Graded
