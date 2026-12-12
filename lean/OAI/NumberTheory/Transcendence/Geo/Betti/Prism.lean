module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Test
public import OAI.NumberTheory.Transcendence.Geo.Simplicial.Shuffle
public import OAI.NumberTheory.Transcendence.Geo.Cx.Fiber
public import Mathlib.Topology.Homotopy.Basic

/-!
# Prism homotopy

Natural cochain homotopy for singular and test cochains.
-/

@[expose] public section
noncomputable section

open CategoryTheory Simplicial
namespace OAI.NumberTheory.Transcendence.Betti

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
  {i j : ℤ} {m n : ℕ}

namespace SS
variable {K : SSet.{0}}

def ofEval : {i : ℤ} → (∀ n : ℕ, (n : ℤ) = i → K _⦋n⦌ → A) → (cochain A K).E i
  | .ofNat n => fun f => f n rfl
  | .negSucc _ => fun _ => 0

@[simp] lemma eval_ofEval (f : ∀ n : ℕ, (n : ℤ) = i → K _⦋n⦌ → A)
    (h : (n : ℤ) = i) : eval n h (ofEval f) = f n h := by subst i; rfl

lemma eval_ext {x y : (cochain A K).E i}
    (h : ∀ (n : ℕ) (e : (n : ℤ) = i) s, eval n e x s = eval n e y s) :
    x = y := by
  cases i with
  | ofNat n => exact ext n rfl (h n rfl)
  | negSucc _ => exact Subsingleton.elim ..

@[simp] lemma eval_reindex (h : (n : ℤ) = j) (e : i=j) (x : (cochain A K).E i) :
    eval n h ((cochain A K).reindex e x) = eval n (by omega) x := by subst i; rfl

end SS

lemma Test.by_eval {X : Test} {s t : X.K _⦋n⦌} (h : ∀ x, X.eval s x = X.eval t x) :
    s = t := X.inj n (ContinuousMap.ext h)

namespace Test.Prism
open SimplexCategory

variable {X Y X' Y' : Test} {F : C(unitInterval × X, Y)} (p : X.Prism Y F)

include p

/-- One tile of the prism, specified by a pair of simplex maps. -/
def tile (s : X.K _⦋n⦌) (a : ⦋m⦌ ⟶ ⦋1⦌) (b : ⦋m⦌ ⟶ ⦋n⦌) :
    Y.K _⦋m⦌ :=
  (p ((X.ok_eval s).op b) a).lift

lemma tile_eval (s : X.K _⦋n⦌) (a : ⦋m⦌ ⟶ ⦋1⦌) (b : ⦋m⦌ ⟶ ⦋n⦌) (x) :
    Y.eval (p.tile s a b) x = F (clock a x, X.eval s (simplexMap b x)) := by
  rw [tile, OK.eval_lift]; rfl

lemma tile_face (s : X.K _⦋n⦌) a b (k : Fin (m+2)) :
    Y.K.δ k (p.tile s a b) = p.tile s (δ k ≫ a) (δ k ≫ b) := by
  refine by_eval fun x => ?_
  rw [Y.eval_δ, ContinuousMap.comp_apply, tile_eval, tile_eval]
  rw [face, clock_simplexMap, ← ContinuousMap.comp_apply (simplexMap b), ← simplexMap_comp]
  rfl


lemma tile_of_face (s : X.K _⦋n+1⦌) (k : Fin (n+2)) (a : ⦋m⦌ ⟶ ⦋1⦌) b :
    p.tile (X.K.δ k s) a b = p.tile s a (b ≫ δ k) := by
  refine by_eval fun x => ?_
  rw [tile_eval, tile_eval, X.eval_δ, ContinuousMap.comp_apply,
    face, ← ContinuousMap.comp_apply (simplexMap _) (simplexMap b), ← simplexMap_comp]
  rfl

lemma tile_zero (f : X ⟶ Y) (h : ∀ x, F (0,x) = f.map x)
    (s : X.K _⦋n⦌) (a : ⦋n⦌ ⟶ ⦋0⦌) :
    p.tile s (a ≫ δ 1) (𝟙 _) = f.app.app _ s := by
  refine by_eval fun x => ?_
  rw [tile_eval, f.eval_app]
  have e : SC.Sh.val (a ≫ δ 1) = fun _ => (0 : Fin 2) := by
    funext i; rw [SC.Sh.val_comp, show SC.Sh.val a i = 0 by omega]; rfl
  change F (clock (SC.Sh.val (a ≫ δ 1)) x, X.eval s (simplexMap id x)) = _
  rw [e, clock_zero, simplexMap_id,h]
  rfl

lemma tile_one (f : X ⟶ Y) (h : ∀ x, F (1,x) = f.map x)
    (s : X.K _⦋n⦌) (a : ⦋n⦌ ⟶ ⦋0⦌) :
    p.tile s (a ≫ δ 0) (𝟙 _) = f.app.app _ s := by
  refine by_eval fun x => ?_
  rw [tile_eval, f.eval_app]
  have e : SC.Sh.val (a ≫ δ 0) = fun _ => (1 : Fin 2) := by
    funext i; rw [SC.Sh.val_comp, show SC.Sh.val a i = 0 by omega]; rfl
  change F (clock (SC.Sh.val (a ≫ δ 0)) x, X.eval s (simplexMap id x)) = _
  rw [e, clock_one, simplexMap_id,h]
  rfl

/-- Prism operator. -/
def op (A : Type) [AddCommGroup A] (i : ℤ) : (Y.cochain A).E i →+ (X.cochain A).E (i-1) where
  toFun c := SS.ofEval fun n h s =>
    SC.sh (Nat.add_comm 1 n) fun a b => SS.eval (n+1) (by omega) c (p.tile s a b)
  map_zero' := by
    refine SS.eval_ext fun n h s => ?_
    simp only [SS.eval_ofEval, map_zero, Pi.zero_apply]
    exact SC.sh_zero _
  map_add' _ _ := by
    refine SS.eval_ext fun n h s => ?_
    simp only [SS.eval_ofEval, map_add, Pi.add_apply]
    exact SC.sh_add' _ _ _

lemma eval_op (c : (Y.cochain A).E i) (s : X.K _⦋n⦌) (h : (n : ℤ) = i-1) :
    SS.eval n h (p.op A i c) s =
      SC.sh (Nat.add_comm 1 n) fun a b => SS.eval (n+1) (by omega) c (p.tile s a b) :=
  congrFun (SS.eval_ofEval _ h) _

section
variable (f g : X ⟶ Y) (h₀ : ∀ x, F (0,x) = f.map x) (h₁ : ∀ x, F (1,x) = g.map x)

omit p in
private lemma prism_id (q : SC.Sh.Form (n+1) 1 (n+1) A) :
    SC.sh (Nat.add_comm 1 (n+1)) (fun a b => altSum fun k => q (δ k ≫ a) (δ k ≫ b)) =
      (q (SC.collapse _ ≫ δ 0) (𝟙 _) - q (SC.collapse _ ≫ δ 1) (𝟙 _)) -
        altSum (fun k => SC.sh (Nat.add_comm 1 n) (fun a b => q a (b ≫ δ k))) := by
  simp only [altSum, ← Cx.sign_natCast]
  rw [SC.sh_boundary (a := 0) (by omega) q, SC.sh_zero_left,
    SC.sh_sum _ _ (fun k a b => Cx.sign k.val • q a (b ≫ δ k)), Fin.sum_univ_two]
  simp [SC.sh_zsmul, sub_eq_add_neg]

include h₀ h₁

lemma op_d (h : i+1=j) (c : (Y.cochain A).E i) :
    p.op A j ((Y.cochain A).d h c) =
    (X.cochain A).reindex (by omega) ((pull A g).f i c - (pull A f).f i c) -
    (X.cochain A).d (by omega) (p.op A i c) := by
  refine SS.eval_ext fun n hn s => ?_
  simp only [map_sub, Pi.sub_apply, SS.eval_reindex, pull, SS.eval_pull, eval_op, SS.eval_d,
    tile_face]
  cases n with
  | succ n =>
    rw [prism_id (fun a b => SS.eval (n+1) (by omega) c (p.tile s a b)),
        SS.eval_d]
    simp only [tile_zero _ _ h₀, tile_one _ _ h₁, eval_op, tile_of_face]
  | zero =>
    have e : p.op A i c = 0 := SS.eval_ext fun _ h' => by omega
    rw [e, map_zero, map_zero, Pi.zero_apply, sub_zero, SC.sh_zero_right, altSum_succ, altSum_succ]
    have t (k : Fin 2) : p.tile s (δ k ≫ 𝟙 _) (δ k ≫ SC.collapse _) =
        p.tile s (𝟙 _ ≫ δ k) (𝟙 _) := by
      rw [Category.comp_id, Category.id_comp,
          show δ k ≫ SC.collapse _ = 𝟙 _ from Subsingleton.elim ..]
    rw [t, t, tile_one _ _ h₁, Fin.succ_zero_eq_one, tile_zero _ _ h₀, altSum_nil, sub_zero]

def homotopy (A : Type) [AddCommGroup A] : Cx.Homotopy (pull A g) (pull A f) :=
  ⟨p.op A, p.op_d f g h₀ h₁⟩

lemma pull_H (A : Type) [AddCommGroup A] (i) :
    (pull A f).H i = (pull A g).H i :=
  ((p.homotopy f g h₀ h₁ A).H_eq i).symm

end

lemma op_natural {G : C(unitInterval × X', Y')} (p' : X'.Prism Y' G)
    (u : X ⟶ X') (v : Y ⟶ Y') (h : ∀ t x, v.map (F (t,x)) = G (t,u.map x))
    (c : (Y'.cochain A).E i) :
    p.op A i ((pull A v).f _ c) = (pull A u).f _ (p'.op A i c) := by
  refine SS.eval_ext fun n hn s => ?_
  simp only [pull, eval_op, SS.eval_pull]
  refine congrArg (SC.sh _) (funext fun a => funext fun b => congrArg (SS.eval _ _ c) ?_)
  refine by_eval fun x => ?_
  rw [v.eval_app, ContinuousMap.comp_apply, tile_eval, tile_eval, h, u.eval_app]
  rfl

lemma op_post (u : A →+ B) (c : (Y.cochain A).E i) :
    p.op B i ((SS.post _ u).f i c) = (SS.post _ u).f _ (p.op A i c) := by
  refine SS.eval_ext fun n hn s => ?_
  simp only [eval_op, SS.eval_post, SC.map_sh]

end Test.Prism

section

variable {X Y X' Y' : Type}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
  {f g : C(X,Y)} {f' g' : C(X',Y')}

abbrev Test.allMap (f : C(X,Y)) : Test.all X ⟶ Test.all Y :=
  Test.singular.map (TopCat.ofHom f)

lemma Test.prism_all (F : C(unitInterval × X,Y)) :
    (Test.all X).Prism (Test.all Y) F :=
  fun _ _ _ _ => Test.ok_all _

/-- Prism. `sd + ds = pull g - pull f`. -/
def prism (A : Type) [AddCommGroup A] (F : f.Homotopy g) :
    Cx.Homotopy (pull A g) (pull A f) :=
  (Test.prism_all F.toContinuousMap).homotopy (Test.allMap f) (Test.allMap g)
    F.map_zero_left F.map_one_left A

lemma prism_natural (F : f.Homotopy g) (F' : f'.Homotopy g')
    (u : C(X,X')) (v : C(Y,Y')) (h : ∀ t x, v (F (t,x)) = F' (t,u x))
    (c : (cochain A Y').E i) :
    (prism A F).s i ((pull A v).f _ c) = (pull A u).f _ ((prism A F').s i c) :=
  (Test.prism_all F.toContinuousMap).op_natural (Test.prism_all F'.toContinuousMap)
    (Test.allMap u) (Test.allMap v) h c

lemma prism_post (F : f.Homotopy g) (u : A →+ B) (c : (cochain A Y).E i) :
    (prism B F).s i ((post _ u).f _ c) = (post _ u).f _ ((prism A F).s i c) :=
  (Test.prism_all F.toContinuousMap).op_post u c

lemma eval_prism (F : f.Homotopy g) (c : (cochain A Y).E i)
    (s : C(simplex n,X)) (h : (n:ℤ) = i-1) :
    eval n h ((prism A F).s i c) s =
      SC.sh (Nat.add_comm 1 n) fun a b =>
        eval (n+1) (by omega) c (F.toContinuousMap.comp
          ((clock a).prodMk (s.comp (simplexMap b)))) := by
  let p := Test.prism_all F.toContinuousMap
  refine (p.eval_op c s h).trans (congrArg (SC.sh _) (funext fun a => funext fun b => ?_))
  exact congrArg (eval (n+1) _ c) (ContinuousMap.ext (p.tile_eval s a b))

lemma pull_H_homotopic (h : f.Homotopic g) (A : Type) [AddCommGroup A] (i : ℤ) :
    (pull A f).H i = (pull A g).H i :=
  ((prism A h.some).H_eq i).symm

lemma pull_H_comp_left {r : C(Y,X)}
    (h : (r.comp f).Homotopic (.id X)) (a : cohom A X i) :
    (pull A f).H i ((pull A r).H i a) = a := by
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← pull_comp,
    pull_H_homotopic h, pull_id, Cx.Hom.id_H]; rfl

lemma pull_qiso_homotopy (r : C(Y,X)) (h₁ : (r.comp f).Homotopic (.id X))
    (h₂ : (f.comp r).Homotopic (.id Y)) :
    (pull A f).Qiso :=
  fun i => ⟨Function.LeftInverse.injective (g := (pull A r).H i) (pull_H_comp_left h₂),
    fun a => ⟨_, pull_H_comp_left h₁ a⟩⟩

end

end OAI.NumberTheory.Transcendence.Betti
