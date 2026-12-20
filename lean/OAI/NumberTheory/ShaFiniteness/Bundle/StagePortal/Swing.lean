module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Twist
public import OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal.Basic

/-! Compatibility with motion. -/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness.StagePortal
open Stage Stage.Obj

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage} {P : StagePortal s C D}
variable {X Y Z : ObFam C} {x y z : D.Obj}
variable (l : P.Link X x) (m : P.Link Y y) (n : P.Link Z z)

def trivialSwing (P : StagePortal s C D)
    (w : I → ℝ) (hw : ∀ i, 0 < w i) (u : ℝ) (hu : 0 < u) :
    P.Swing (fun i => (C i).trivialMotion (w i) (hw i)) (D.trivialMotion u hu) where
  mapSemi l m _ f hf := (l.map m fun i => ⟨f i, hf i⟩).toAdd
  semi l m _ f hf := (l.map m fun i => ⟨f i, hf i⟩).isHom
  mapSemi_zero _ _ _ := rfl
  mapSemi_comp l m n _ _ f hf g hg :=
    congrArg Hom.toAdd (l.map_comp m n (fun i => ⟨g i, hg i⟩) (fun i => ⟨f i, hf i⟩))

theorem trivialSwing_mapSemi (w hw u hu t f hf) :
    (P.trivialSwing w hw u hu).mapSemi l m t f hf =
      (l.map m (fun i => ⟨f i, hf i⟩)).toAdd := rfl

namespace Swing

variable {M : ∀ i, (C i).Motion} {N : D.Motion} (W : P.Swing M N)
variable (l : P.Link X x) (m : P.Link Y y) (n : P.Link Z z)

theorem mapSemi_congr {t t' f f' hf hf'} (ht : t = t') (h : ∀ i, f i = f' i) :
    W.mapSemi l m t f hf = W.mapSemi l m t' f' hf' := by
  cases ht; cases funext h; rfl

theorem mapSemi_pre (t : ℝ) (f : X.Arrow Y) (g : ∀ i, Y i → Z i)
    (hg : ∀ i, (M i).Semi t _ _ (g i)) :
    W.mapSemi l n t (fun i a => g i (f i a))
      (fun i => without_expected_type (hg i).pre (f i).isHom) =
    (W.mapSemi m n t g hg).comp (l.map m f).toAdd := by
  rw [← W.mapSemi_zero, ← W.mapSemi_comp]
  exact W.mapSemi_congr _ _ (zero_add _).symm fun _ => rfl

theorem mapSemi_post (t : ℝ) (f : ∀ i, X i → Y i)
    (hf : ∀ i, (M i).Semi t _ _ (f i)) (g : Y.Arrow Z) :
    W.mapSemi l n t (fun i a => g i (f i a))
      (fun i => without_expected_type (hf i).post (g i).isHom) =
    (m.map n g).toAdd.comp (W.mapSemi l m t f hf) := by
  rw [← W.mapSemi_zero, ← W.mapSemi_comp]
  exact W.mapSemi_congr _ _ (add_zero _).symm fun _ => rfl

section

variable {t : ℝ} {z : D.Obj} (k : P.Link (fun i => (M i).twist t (X i)) z)

private def pushFn : x →+ z :=
  W.mapSemi l k t (fun _ a => a) fun i => (M i).push ..

private def pullFn : z →+ x :=
  W.mapSemi k l (-t) (fun _ a => a) fun i => (M i).pull ..

private theorem pull_push (a) : W.pullFn l k (W.pushFn l k a) = a := by
  change ((W.pullFn l k).comp (W.pushFn l k)) a = x.id.toAdd a
  congr 1
  unfold pushFn pullFn
  rw [← W.mapSemi_comp, ← l.map_id, ← W.mapSemi_zero]
  exact W.mapSemi_congr _ _ (add_neg_cancel _) fun _ => rfl

private theorem push_pull (a) : W.pushFn l k (W.pullFn l k a) = a := by
  change ((W.pushFn l k).comp (W.pullFn l k)) a = z.id.toAdd a
  congr 1
  unfold pushFn pullFn
  rw [← W.mapSemi_comp, ← k.map_id, ← W.mapSemi_zero]
  exact W.mapSemi_congr _ _ (neg_add_cancel _) fun _ => rfl

private def twistIso : N.twist t x ≅ₒ z where
  hom := ⟨W.pushFn l k, Motion.as_src.mp (W.semi ..)⟩
  bijective :=
    ⟨Function.LeftInverse.injective (W.pull_push l k),
     Function.RightInverse.surjective (W.push_pull l k)⟩

end

theorem exists_twist (t : ℝ) :
    ∃ k : P.Link (fun i => (M i).twist t (X i)) (N.twist t x),
      ∀ a, W.mapSemi l k t (fun _ a => a) (fun i => (M i).push ..) a = a := by
  have : s.Fits (fun i => (M i).twist t (X i)) :=
    l.bound.congr fun _ => Motion.vol_twist.symm
  let k := P.root this
  let e := W.twistIso l k
  refine ⟨k.relink e.symm, fun a => ?_⟩
  have h := W.mapSemi_post l k (k.relink e.symm) t
    (fun _ a => a) (fun i => (M i).push ..) (fun i => ((M i).twist t _).id)
  rw [k.map_relink] at h
  exact (DFunLike.congr_fun h a).trans (e.symm_apply_apply a)

def twist (t : ℝ) : P.Link (fun i => (M i).twist t (X i)) (N.twist t x) :=
  (W.exists_twist l t).choose

theorem mapSemi_twist (t : ℝ) (a) :
    W.mapSemi l (W.twist l t) t (fun _ a => a) (fun i => (M i).push ..) a = a :=
  (W.exists_twist l t).choose_spec _

theorem mapSemi_as_src (t f hf) :
    W.mapSemi l m t f hf =
      ((W.twist l t).map m (fun i => ⟨f i, Motion.as_src.mp (hf i)⟩)).toAdd := by
  ext a
  have h := DFunLike.congr_fun (W.mapSemi_post l (W.twist l t) m t
    (fun _ a => a) (fun i => (M i).push ..)
    (fun i => ⟨f i, Motion.as_src.mp (hf i)⟩)) a
  rw [AddMonoidHom.comp_apply, mapSemi_twist] at h
  exact h

theorem twist_map (t : ℝ) (f : X.Arrow Y) :
    (W.twist l t).map (W.twist m t) (fun i => (M i).twistMap t (f i)) =
      N.twistMap t (l.map m f) := by
  ext a
  have h := DFunLike.congr_fun (W.mapSemi_pre l m (W.twist m t) t f
    (fun _ a => a) (fun i => (M i).push ..)) a
  rw [AddMonoidHom.comp_apply, mapSemi_twist, mapSemi_as_src] at h
  exact h

theorem twist_cut (t : ℝ) (U : X.Cuts) :
    (W.twist l t).cut (fun i => (M i).twistCut t (U i)) =
      N.twistCut t (l.cut U) := by
  have h : s.Fits (fun i => (U i).sub) :=
    (l.reads_len U).bound.congr fun i => (U i).vol_sub.symm
  have := (W.twist (P.root h) t).cut_range (W.twist l t)
    (fun i => (M i).twistMap t (U i).incl)
  rw [twist_map, Motion.range_twistMap, ← Link.cut_range] at this
  simpa only [Motion.range_twistMap, Cut.range_incl] using this

theorem image (t f hf) (U : X.Cuts) (V : Y.Cuts)
    (h : ∀ i a, a ∈ V i ↔ ∃ b ∈ U i, f i b = a) (a) :
    a ∈ m.cut V ↔ ∃ b ∈ l.cut U, W.mapSemi l m t f hf b = a := by
  rw [mapSemi_as_src]
  let g : ∀ i, (M i).twist t (X i) ⟶ₒ Y i :=
    fun i => ⟨f i, Motion.as_src.mp (hf i)⟩
  have hv : V = fun i => (g i).map ((M i).twistCut t (U i)) :=
    funext fun i => Cut.ext (h i)
  rw [hv, (W.twist l t).cut_map, twist_cut]
  rfl

theorem sends (t f hf) (U : X.Cuts) (V : Y.Cuts)
    (h : ∀ i a, a ∈ U i → f i a ∈ V i) {a} (ha : a ∈ l.cut U) :
    W.mapSemi l m t f hf a ∈ m.cut V := by
  rw [mapSemi_as_src]
  let g : ∀ i, (M i).twist t (X i) ⟶ₒ Y i :=
    fun i => ⟨f i, Motion.as_src.mp (hf i)⟩
  have he : N.twistCut t (l.cut U) ≤
      ((W.twist l t).map m g).comap (m.cut V) := by
    rw [← twist_cut, ← Link.cut_comap]
    exact Link.cut_mono _ (fun i => h i)
  exact he ha

theorem mapSemi_congr' [D.Strict] {t t' f f' hf hf'} (ht : t = t')
    (h : ∀ᶠ i in s.filter, f i = f' i) :
    W.mapSemi l m t f hf = W.mapSemi l m t' f' hf' := by
  subst t'
  rw [mapSemi_as_src, mapSemi_as_src]
  apply congrArg
  apply Link.map_congr'
  exact h.mono fun _ e => Hom.ext fun a => congrFun e a

end Swing
end OAI.NumberTheory.ShaFiniteness.StagePortal
