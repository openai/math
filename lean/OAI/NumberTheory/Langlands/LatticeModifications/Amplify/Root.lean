module

import Mathlib.Algebra.Order.Archimedean.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.Amplify.Ordinary
public import OAI.NumberTheory.Langlands.AG.AffineLimitAPI
public import OAI.NumberTheory.Langlands.AG.Space
import OAI.NumberTheory.Langlands.AG.PerfectionStage
import OAI.NumberTheory.Langlands.AG.FTSepTools
import OAI.NumberTheory.Langlands.AG.QC.Line

/-! # Extension on a perfected projective scheme

Across a closed subscheme inclusion, sections of an ample line extend
after perfection. Indeed a given section on the subscheme perfection
already comes from a finite root stage. On all high stages extension
is automatic: up to base change by a field automorphism the line is a
high power.
-/

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Amplify

open AG Space QC Filter

variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
  {X Y : Space k}

-- The comparison of lines is as in PerfectAmpleProof.cut_step.
lemma root {f : Y ⟶ X} (L : Line X) (h : Extends f (L.pow p)) :
    Extends (f.baseChange (rootTwist p)) (L.pull (X.rootProjHom p)) := by
  let B := QC.baseChange (X := X) (rootTwist p)
  let C := QC.baseChange (X := Y) (rootTwist p)
  let M := L.pow p
  let N : Line (X.baseChange (rootTwist p)) :=
    ⟨B.obj M.sheaf, fun A x => M.isLine (A := rootAlg p A) x⟩
  have e : (L.pull (X.rootProjHom p)).cls = N.cls := by
    apply (Line.cls_eq_iff _ _).mpr
    change Nonempty ((pull _).obj _ ≅ _)
    rw [← frobPull_baseChange]
    exact ⟨B.mapIso (L.frobPowerIso p)⟩
  refine Extends.cls ?_ e.symm
  intro t
  obtain ⟨u, hu⟩ := C.map_surjective (show C.obj (unit Y) ⟶ C.obj ((pull f).obj M.sheaf)
    from t.hom)
  obtain ⟨s, es⟩ := h (Sec.ofHom u)
  refine ⟨Sec.ofHom (B.map s.hom), ?_⟩
  have eu : (pull f).map s.hom = u :=
    (show (s.pull f).hom = u from by rw [es, Sec.hom_ofHom])
  rw [← t.ofHom_hom, (show t.hom = C.map u from hu.symm), ← eu]
  rfl

lemma stage {f : Y ⟶ X} (L : Line X) (i : ℕ) (h : Extends f (L.pow (p ^ i))) :
    Extends (f.rootStage p i) (L.pull (X.rootMap p i.zero_le)) := by
  induction i generalizing L with
  | zero =>
    rw [rootMap_refl]
    exact show Extends f L from h.cls (by rw [Line.cls_pow, pow_zero, one_smul])
  | succ i ih =>
    rw [rootMap_step _ _ i.zero_le]
    refine root p (L.pull (X.rootMap p i.zero_le)) ?_
    have hi := ih (L.pow p) (h.cls (by rw [Line.cls_pow, Line.cls_pow, Line.cls_pow,
      pow_succ, mul_smul]))
    exact hi.cls (by erw [Line.cls_pow, ← Pic.pull_cls, Line.cls_pow, map_zsmul, Pic.pull_cls])

lemma square (f : Y ⟶ X) {i j : ℕ} (a : i ≤ j) :
    f.rootStage p j ≫ X.rootMap p a = Y.rootMap p a ≫ f.rootStage p i := by
  induction a with
  | refl => simp
  | @step j a ih =>
    have eq : f.rootStage p (j + 1) ≫ X.rootStep p j =
        Y.rootStep p j ≫ f.rootStage p j :=
      Space.hom_ext fun _ y => ((f.rootStage p j).naturality (rootProj p _) y).symm
    rw [rootMap_step _ _ a, rootMap_step _ _ a, ← Category.assoc, eq,
      Category.assoc, ih, Category.assoc]

lemma restrict {W : Space k} {L : Line X} {y : Y ⟶ X} {w : W ⟶ X}
    {f : Y ⟶ W} (h : Extends f (L.pull w)) (e : f ≫ w = y) :
    Function.Surjective (Sec.res f (M := L.sheaf) e) := by
  cases e
  exact h

lemma res_comp {V W : Space k} (g : Y ⟶ X) {a : W ⟶ Y} {b : V ⟶ Y}
    (f : V ⟶ W) (e : f ≫ a = b)
    (M : QC X) (t : ((pull (a ≫ g)).obj M).Sec) :
    t.res f (b := b ≫ g) (by rw [← Category.assoc, e]) =
      Sec.res f (M := (pull g).obj M) e t := by
  cases e; rfl

variable [AffineLimitLaw] [TargetLocal (k := k) Affine]

lemma limit [QcqsScheme Y] (f : Y ⟶ X) {i : ℕ} (L : Line (X.rootStage p i))
    (h : ∀ j (a : i ≤ j), Extends (f.rootStage p j) (L.pull (X.rootMap p a))) :
    Extends (f.perfection p) (L.pull (perfection.π p X i)) := by
  intro t
  obtain ⟨j, a, v, ev⟩ :=
    (AffineLimitLaw.properties (perfection.isAffineLimit p Y)).lift_sec (i := i)
      (M := (pull (f.rootStage p i)).obj L.sheaf) t
  obtain ⟨s, rfl⟩ := restrict (h j a) (square p f a) v
  have cx : perfection.π p X j ≫ X.rootMap p a = perfection.π p X i :=
    (perfection.isLimit p X).comm a
  have cy : perfection.π p Y j ≫ Y.rootMap p a = perfection.π p Y i :=
    (perfection.isLimit p Y).comm a
  refine ⟨s.res _ cx, ?_⟩
  refine Eq.trans ?_ ev
  refine Eq.trans ?_ (res_comp (f.rootStage p i) _ cy L.sheaf _)
  rw [Sec.res_res]
  exact Sec.res_res _ (f.perfection p) s cx (c := perfection.π p Y i ≫ f.rootStage p i) rfl

public lemma extends_perfection [HigherAPI] [SerreAPI] [AmpleAPI] [FTSep X]
    {f : Y ⟶ X} (hp : Proper (toPt X)) (hf : ClosedImm f) {L : Line X} (ha : Ample L) :
    Extends (f.perfection p) (L.pull (perfection.proj p X)) := by
  have := hf.ftSep
  obtain ⟨n, hn⟩ := eventually_atTop.1 (serre hp hf ha)
  have one : (1 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt n one
  have eq : perfection.π p X i ≫ X.rootMap p i.zero_le = perfection.proj p X :=
    (perfection.isLimit p X).comm _
  rw [← eq]
  refine limit p f (L.pull (X.rootMap p i.zero_le)) (fun j a => ?_)
  change Extends _ (L.pull (X.rootMap p a ≫ X.rootMap p i.zero_le))
  erw [rootMap_trans]
  exact stage p L j (hn _ (hi.le.trans (pow_le_pow_right₀ one.le a)))

end OAI.NumberTheory.Langlands.LatticeModifications.Amplify
