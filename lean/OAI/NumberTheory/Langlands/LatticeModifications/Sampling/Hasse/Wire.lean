module

public import OAI.NumberTheory.Langlands.Hasse
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.AG.QC.Line.IsFrame

/-! # Cut equations in an ambient affine chart -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Hasse

open Langlands
open Langlands.AG Space GD _root_.CategoryTheory

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {s : Pixel G} {d : ℕ}
variable (H : Hasse s d) (ι : X ⟶ Y)
variable {A B C : CommAlgCat.{0} k}

abbrev elm (i : Fin d) := (Pixel.narrow (H.sub i.val))

structure Jig (y : Y A) where
  frame {B : _} (x : s.space B) (f : A ⟶ B) (e : Y.map f y = ι.app (s.inc.app x)) :
    H.L.val.Frame x
  natural {B C : _} (x : s.space B) (f : A ⟶ B) (e) (g : B ⟶ C) :
    (frame x f e).map g rfl = frame (s.space.map g x) (f ≫ g)
      (by rw [Y.map_comp,e,s.inc.naturality,ι.naturality])

variable {H ι} {y : Y A} (J : H.Jig ι y)

/-- A lift `v` of coefficient `i` agrees on the pullback of cut-stage `i`. -/
def Jig.Right (i : Fin d) (v : A) : Prop :=
  ∀ {B} (x : (H.step i.val).space B) (f : A ⟶ B)
    (e : Y.map f y = ι.app ((H.step i.val).inc.app x)),
    f v = (J.frame ((H.elm i).app x) f e).coeff ((H.sec i.castSucc).eval x)

/-- Choice of lifts. -/
structure Wire (H : Hasse s d) (ι : X ⟶ Y) (y : Y A) extends H.Jig ι y where
  val (i : Fin d) : A
  read (i : Fin d) : toJig.Right i (val i)

def Jig.map (φ : A ⟶ B) : H.Jig ι (Y.map φ y) where
  frame x f e := J.frame x (φ ≫ f) (by rw [Y.map_comp,e])
  natural x f _ g := J.natural x (φ ≫ f) _ g

lemma Jig.Right.map {J : H.Jig ι y} {i v} (h : J.Right i v) (φ : A ⟶ B) :
    (J.map φ).Right i (φ v) :=
  fun x f e => h x (φ ≫ f) (by rw [Y.map_comp,e])

def Wire.map (w : H.Wire ι y) (φ : A ⟶ B) : H.Wire ι (Y.map φ y) where
  toJig := w.toJig.map φ
  val i := φ (w.val i)
  read i := Jig.Right.map (w.read i) φ

set_option backward.isDefEq.respectTransparency.types false in
lemma closed_table (h : ClosedImm ι) (y : Y A) :
    ∃ B, ∃ x : X B, ∃ p : A ⟶ B,
      Y.map p y = ι.app x ∧ Function.Surjective p ∧
      ∀ {C} (z : X C) (f : A ⟶ C), Y.map f y = ι.app z →
        ∃ g, X.map g x = z ∧ p ≫ g = f := by
  obtain ⟨B,p,i,e⟩ := Affine.exists_sq h.affine (ofPoint y)
  refine ⟨_,i.app (𝟙 _),p,?_,h.ring e,?_⟩
  · simpa using congrArg (fun f => f.app (𝟙 _)) e.w.symm
  intro C z f c
  obtain ⟨g,hg,hf⟩ := e.exists_app z f c.symm
  refine ⟨g, ?_, hf⟩
  simpa [hg] using (i.naturality g (𝟙 _)).symm

lemma Jig.exists_right (i : Fin d) (h : ClosedImm ((H.step i.val).inc ≫ ι)) :
    ∃ v, J.Right i v := by
  obtain ⟨B,x,p,e,surj,t⟩ := closed_table h y
  obtain ⟨v,hv⟩ := surj ((J.frame ((H.elm i).app x) p e).coeff ((H.sec i.castSucc).eval x))
  refine ⟨v, fun {C} z f c => ?_⟩
  obtain ⟨g,rfl,rfl⟩ := t z f c
  erw [ConcreteCategory.comp_apply,hv,← QC.Line.Frame.coeff_map _ g rfl,J.natural]
  exact congrArg _ ((H.sec i.castSucc).naturality g rfl)


lemma jig_local (H : Hasse s d) (h : ClosedImm (s.inc ≫ ι)) (y : Y A)
    (P : PrimeSpectrum A) :
    ∃ a ∉ P.asIdeal, ∀ {B} (f : A ⟶ B), IsUnit (f a) →
      Nonempty (H.Jig ι (Y.map f y)) := by
  obtain ⟨C,x,p,e,surj,t⟩ := closed_table h y
  obtain ⟨m,l,a,ha,he⟩ :
      ∃ (m : H.L.val.sheaf.obj x) (l : H.L.val.sheaf.obj x →ₗ[C] C),
        ∃ a ∉ P.asIdeal, p a = l m := by
    by_contra! bad
    apply (Ideal.ne_top_iff_one _).mp P.isPrime.ne_top
    refine H.L.val.pair_induction_one x (fun z => ∀ a, p a = z → a ∈ P.asIdeal)
      (fun l m a e => by_contra fun n => bad m l a n e) ?_ _ (map_one _)
    intro b c hb hc a ha
    obtain ⟨b,rfl⟩ := surj b
    exact (sub_add_cancel a b) ▸ P.asIdeal.add_mem (hc (a-b) (by simp [ha])) (hb b rfl)
  refine ⟨a,ha,fun {B} f hf => ?_⟩
  have Hfrm {D} (z : s.space D) (g : B ⟶ D) (hz : Y.map g (Y.map f y) = ι.app (s.inc.app z)) :
      ∃ F : H.L.val.Frame z, ∀ u (hu : s.space.map u x = z), p ≫ u = f ≫ g →
        F.vec = H.L.val.sheaf.map u hu m := by
    obtain ⟨u,rfl,eu⟩ := t z (f ≫ g) (by rw [Y.map_comp]; exact hz)
    have hunit : IsUnit (u (l m)) := by
      rw [← he, ← ConcreteCategory.comp_apply, eu]
      exact hf.map g.hom
    obtain ⟨F,hF⟩ := H.L.val.isFrame_map_of_pair m l u rfl hunit
    refine ⟨F,fun v _ ev => ?_⟩
    have : u = v := by
      ext c
      obtain ⟨a,rfl⟩ := surj c
      exact ConcreteCategory.congr_hom (eu.trans ev.symm) a
    subst v
    exact hF
  choose F eF using @Hfrm
  refine ⟨F,?_⟩
  intro D E z g hz q
  obtain ⟨u,rfl,eu⟩ := t z (f ≫ g) (by rw [Y.map_comp]; exact hz)
  apply QC.Line.Frame.ext
  rw [QC.Line.Frame.vec_map, eF _ _ _ u rfl eu, eF _ _ _ (u ≫ q) (s.space.map_comp ..)
      (by rw [← Category.assoc, eu, Category.assoc])]
  simp

variable {n : ℤ} (w : H.Wire ι y) {K : Type} [Field K] [Algebra k K]
    {x : X (CommAlgCat.of k K)} {f : A ⟶ CommAlgCat.of k K}

lemma Wire.vanish (P : H.Proper n) (e : Y.map f y = ι.app x)
    {i : Fin d} (hi : point x ⊥ ∈ (H.step i.val).set) :
    point x ⊥ ∈ (H.step (i.val + 1)).set ↔ f (w.val i) = 0 := by
  let z : (H.step i.val).space (CommAlgCat.of k K) :=
    ⟨x,(mem_red_iff _).mpr fun p => Subsingleton.elim (α := PrimeSpectrum K) ⊥ p ▸ hi⟩
  change point ((H.step _).inc.app z) ⊥ ∈ _ ↔ _
  rw [← ptMap_point, ← Set.mem_preimage]
  change point z ⊥ ∈ ptMap (H.step i.castSucc.val).inc ⁻¹' (H.step (i.castSucc.val+1)).set ↔ _
  rw [P.zero, w.read i z f e]
  refine ((H.sec i.castSucc).zeroSet_field z).trans ?_
  exact (map_eq_zero_iff _ (w.frame ((H.elm i).app z) f e).coeffL.injective).symm

lemma Wire.cut (P : H.Proper n) (e : Y.map f y = ι.app x)
    (hx : point x ⊥ ∈ s.set) {m : ℕ} (hm : m ≤ d) :
    point x ⊥ ∈ (H.step m).set ↔ ∀ i : Fin d, i.val < m → f (w.val i) = 0 := by
  constructor
  · intro h i hi
    have g : ∀ q ≤ m, point x ⊥ ∈ (H.step q).set := fun q hq => Pixel.le_iff.mp (P.anti hq) h
    exact (w.vanish P e (g _ hi.le)).mp (g _ hi)

  induction m with
  | zero => simpa [P.start]
  | succ m ih =>
    intro h
    exact (w.vanish P e (i := ⟨m,hm⟩) (ih (by omega) (fun i hi => h i (by omega)))).mpr
      (h ⟨m,hm⟩ (Nat.lt_succ_self _))

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Hasse
