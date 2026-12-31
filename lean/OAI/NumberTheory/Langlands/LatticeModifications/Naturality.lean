module

public import OAI.NumberTheory.Langlands.LatticeModifications.MatricesFrob
public import OAI.NumberTheory.Langlands.LatticeModifications.Rotation
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkCH.Action

/-! # Rotation naturality -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG AG.Space

universe u
variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {σ : Equiv.Perm E}
variable {u v w : List (Step n E)} {T U : Space k}
namespace marked
open chain

@[reassoc]
lemma rot_left :
    rotate p k σ u v ≫ forget .. ≫ left .. =
    forget .. ≫ right .. ≫ F p k 1 σ v :=
  Space.hom_ext fun _ x => rotate_left x

@[reassoc]
lemma rot_right :
    rotate p k σ u v ≫ forget .. ≫ right .. =
    forget .. ≫ left .. :=
  Space.hom_ext fun _ x => rotate_right x

end marked

variable [Finite E] [BM (Space k)] [Biv (Space k)] [Good (pt k)]
    [MarkActionLaws p k n E]
variable {W : Type u} [AddCommGroup W] [Module ℂ W]
    (ρ : J p k n σ →* Module.End ℂ W)

namespace MarkCH
open marked
open chain
variable [ProperCancel (Space k)]

set_option backward.isDefEq.respectTransparency.types false in
lemma act_right [Good T] (α : Corr p k u v)
    (ht : BProper T.toPt) (f : T ⟶ marked p k σ (u++w))
    {a : T ⟶ chain p k u} {b : U ⟶ pair p k u v} {s : U ⟶ T}
    (t : IsPullback b s (pair.fst ..) a)
    (e : f ≫ forget .. ≫ left .. = a) (x : CH T) (m : W) :
    ∃ g : U ⟶ marked p k σ (v++w),
      g ≫ forget .. ≫ left .. = b ≫ pair.snd .. ∧
      g ≫ forget .. ≫ right .. = s ≫ f ≫ forget .. ≫ right .. ∧
      act ρ (Corr.right w α) (of ρ ht f x m) = of ρ
        (proper_toPt ((MarkActionLaws.proper ..).base t) ht) g (α.act t x) m := by
  rw [act_run, run, Corr.right, Coin.track_route_act _ _ _ (MarkActionLaws.proper ..)
    _ _ _ _ t ((Category.assoc ..).trans e)]
  refine ⟨_, ?_, ?_, rfl⟩ <;>
    simp only [Category.assoc, next_forget_assoc, reassoc_of% pb.lift_fst, Corr.outRight,
      pair.lift_snd_assoc, append_left, append_right, reassoc_of% pb.lift_snd]

set_option backward.isDefEq.respectTransparency.types false in
lemma act_left [Good T] (α : Corr p k u v)
    (ht : BProper T.toPt) (f : T ⟶ marked p k σ (w++u))
    {a : T ⟶ chain p k u} {b : U ⟶ pair p k u v} {s : U ⟶ T}
    (t : IsPullback b s (pair.fst ..) a)
    (e : f ≫ forget .. ≫ right .. = a) (x : CH T) (m : W) :
    ∃ g : U ⟶ marked p k σ (w++v),
      g ≫ forget .. ≫ right .. = b ≫ pair.snd .. ∧
      g ≫ forget .. ≫ left .. = s ≫ f ≫ forget .. ≫ left .. ∧
      act ρ (Corr.left w α) (of ρ ht f x m) = of ρ
        (proper_toPt ((MarkActionLaws.proper ..).base t) ht) g (α.act t x) m := by
  rw [act_run, run, Corr.left, Coin.track_route_act _ _ _ (MarkActionLaws.proper ..)
    _ _ _ _ t ((Category.assoc ..).trans e)]
  refine ⟨_, ?_, ?_, rfl⟩ <;>
    simp only [Category.assoc, next_forget_assoc, reassoc_of% pb.lift_fst, Corr.outLeft,
      pair.lift_snd_assoc, append_right, append_left, reassoc_of% pb.lift_snd]

lemma rotate_right (α : Corr p k u v) (w : List (Step n E)) :
    rotate ρ v w ∘ₗ act ρ (Corr.right w α) =
    act ρ (Corr.left (w.map (Step.map σ)) α) ∘ₗ rotate ρ u w := by
  refine ext ρ fun T h f x m => ?_
  have := good_pt h
  have t := pb.isPullback (pair.fst p k u v) (f ≫ forget .. ≫ left ..)
  obtain ⟨g,gl,gr,eq⟩ := act_right ρ α h f t rfl x m
  obtain ⟨z,zr,zl,eq'⟩ := act_left ρ α h (f ≫ marked.rotate ..) t
    (by rw [Category.assoc, rot_right]) x m
  have e : g ≫ marked.rotate .. = z := by
    refine marked.ext (append_ext ?_ ?_) <;>
      simp only [Category.assoc, rot_left, rot_right, gl, zr, zl,
        reassoc_of% gr]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, eq, rotate_of, rotate_of, eq', e]

lemma rotate_left (w : List (Step n E))
    (α : Corr p k (u.map (Step.map σ)) (v.map (Step.map σ))) :
    rotate ρ w v ∘ₗ act ρ (Corr.left w (Corr.baseF 1 σ α)) =
    act ρ (Corr.right w α) ∘ₗ rotate ρ w u := by
  refine ext ρ fun T h f x m => ?_
  have := good_pt h
  have t := pb.isPullback (pair.fst p k u v) (f ≫ forget .. ≫ right ..)
  obtain ⟨g,gr,gl,eq⟩ := act_left ρ (Corr.baseF 1 σ α) h f t rfl x m
  have t' := t.paste_horiz (pair.isPullback_F p k 1 σ u v)
  obtain ⟨z,zl,zr,eq'⟩ := act_right ρ α h (f ≫ marked.rotate ..) t'
    (by rw [Category.assoc, rot_left]; rfl) x m
  have e : g ≫ marked.rotate .. = z := by
    refine marked.ext (append_ext ?_ ?_) <;>
      simp only [Category.assoc, rot_left, rot_right, gl, zl, zr,
        reassoc_of% gr, pair.F_snd]
  have ea : (Corr.baseF 1 σ α).act t x = α.act t' x :=
    LinearMap.congr_fun (α.base_act (pair.isPullback_F ..) t) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, eq, rotate_of, rotate_of, eq', e, ea]

end MarkCH
end OAI.NumberTheory.Langlands.LatticeModifications
