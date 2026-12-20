module

public import OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal.Basic

/-! Binary product links. -/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness.StagePortal.Link
open Stage Stage.Obj

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage} {P : StagePortal s C D}
variable {X Y Z : ObFam C} {x y z : D.Obj}
variable (l : P.Link X x) (m : P.Link Y y) (n : P.Link Z z)

theorem map_from_relink (e : x ≅ₒ z) (f : X.Arrow Y) :
    ((l.relink e).map m f).comp e.hom = l.map m f := by
  rw [← l.map_relink e, ← map_comp]
  rfl

theorem map_from_relink_apply (e : x ≅ₒ z) (f : X.Arrow Y) (a) :
    (l.relink e).map m f (e a) = l.map m f a :=
  DFunLike.congr_fun (l.map_from_relink m e f) a

theorem exists_prod :
    ∃ k : P.Link (fun i => X i ×ₒ Y i) (x ×ₒ y),
      k.map l (fun i => (X i).fst (Y i)) = x.fst y ∧
      k.map m (fun i => (X i).snd (Y i)) = x.snd y := by
  have hb : s.Fits (fun i => X i ×ₒ Y i) :=
    (l.bound.add m.bound).congr fun i => (vol_prod (X i) (Y i)).symm
  obtain ⟨z, ⟨n⟩⟩ := P.has hb
  let a := n.map l (fun i => (X i).fst (Y i))
  let b := n.map m (fun i => (X i).snd (Y i))
  have hi : Function.Injective (a.prod b) := by
    rw [← Hom.ker_eq_bot, show (a.prod b).ker = a.ker ⊓ b.ker from
      Cut.ext fun _ => Prod.ext_iff]
    unfold a b
    rw [← cut_ker, ← cut_ker, ← cut_inf, ← n.cut_bot]
    exact congrArg _ (funext fun _ => Cut.ext fun _ => by
      rw [Cut.mem_bot, Prod.ext_iff]; rfl)
  have hj : Function.Surjective (a.prod b) := by
    rintro ⟨u,v⟩
    refine ⟨l.map n (fun i => (X i).inl (Y i)) u +
      m.map n (fun i => (X i).inr (Y i)) v, Prod.ext ?_ ?_⟩
    · change a _ = u
      unfold a
      rw [_root_.map_add, ← map_comp_apply, ← map_comp_apply]
      change l.map l (fun i => (X i).id) u + m.map l (fun _ => 0) v = u
      simp
    · change b _ = v
      unfold b
      rw [_root_.map_add, ← map_comp_apply, ← map_comp_apply]
      change l.map m (fun _ => 0) u + m.map m (fun i => (Y i).id) v = v
      simp
  let e : z ≅ₒ (x ×ₒ y) := ⟨a.prod b, hi, hj⟩
  refine ⟨n.relink e, ?_, ?_⟩
  all_goals
    ext uv
    obtain ⟨w,rfl⟩ := e.surjective uv
    rw [map_from_relink_apply]
    rfl

def prod : P.Link (fun i => X i ×ₒ Y i) (x ×ₒ y) :=
  (l.exists_prod m).choose

@[simp] theorem map_fst : (l.prod m).map l (fun i => (X i).fst (Y i)) = x.fst y :=
  (l.exists_prod m).choose_spec.1

@[simp] theorem map_snd : (l.prod m).map m (fun i => (X i).snd (Y i)) = x.snd y :=
  (l.exists_prod m).choose_spec.2

theorem map_prod (f : X.Arrow Y) (g : X.Arrow Z) :
    l.map (m.prod n) (fun i => (f i).prod (g i)) = (l.map m f).prod (l.map n g) := by
  ext a
  refine Prod.ext ?_ ?_
  · change y.fst z _ = _
    rw [← m.map_fst n, ← map_comp_apply]; rfl
  · change y.snd z _ = _
    rw [← m.map_snd n, ← map_comp_apply]; rfl

@[simp] theorem map_inl : l.map (l.prod m) (fun i => (X i).inl (Y i)) = x.inl y := by
  unfold inl
  rw [map_prod, map_id, map_zero]

@[simp] theorem map_inr : m.map (l.prod m) (fun i => (X i).inr (Y i)) = x.inr y := by
  unfold inr
  rw [map_prod, map_zero, map_id]

theorem map_prodMap {W : ObFam C} {w : D.Obj} (k : P.Link W w)
    (f : X.Arrow Z) (g : Y.Arrow W) :
    (l.prod m).map (n.prod k) (fun i => (f i).prodMap (g i)) =
      (l.map n f).prodMap (m.map k g) := by
  unfold Hom.prodMap
  rw [map_prod, (l.prod m).map_comp l, (l.prod m).map_comp m, map_fst, map_snd]

theorem cut_prod (U : X.Cuts) (V : Y.Cuts) :
    (l.prod m).cut (fun i => (U i).prod (V i)) = (l.cut U).prod (m.cut V) := by
  unfold Cut.prod
  rw [cut_inf, (l.prod m).cut_comap l, (l.prod m).cut_comap m, map_fst, map_snd]

private theorem graph_range {C : Stage} {x y : C.Obj} (f : x ⟶ₒ y) :
    f.graph = (x.id.prod f).range := by
  ext ⟨a,b⟩
  rw [Hom.mem_range]
  change f a = b ↔ ∃ c, (c, f c) = (a,b)
  simp

theorem cut_graph (f : X.Arrow Y) :
    (l.prod m).cut (fun i => (f i).graph) = (l.map m f).graph := by
  simp_rw [graph_range]
  rw [l.cut_range, map_prod, map_id]

end OAI.NumberTheory.ShaFiniteness.StagePortal.Link
