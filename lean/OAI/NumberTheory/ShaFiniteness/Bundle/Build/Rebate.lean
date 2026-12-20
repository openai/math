module
public import OAI.NumberTheory.ShaFiniteness.Bundle.Build.Fee
public import OAI.NumberTheory.ShaFiniteness.Bundle.Build.Sync

/-!
# General rebate on an arrow with pole bound
-/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj Tower
namespace WC

variable {V : Type} {wt : V → ℝ}
namespace Anchor
variable {W : WC wt} (R : Anchor W) [R.Law] {A B C D E : W.Bundle}

variable {f : A.obj ⟶ₒ B.obj} {g : ∀ v, A.loc v ⟶ₜ B.loc v}
include R


/-- Local defect is at most that for projecting the restricted graph. -/
theorem defect_le_snd {v g} (q : A.Spec B f v g) (X Y d) :
    q.defect X Y d ≤ (A.prod B).defect B.face (A.obj.snd B.obj)
      ((R.snd A B).sends v) (f.graphOn X) Y d := by
  rw [Bundle.Spec.defect, Contour.defect, f.snd_map_graphOn]
  apply sub_le_sub_left
  apply len_mono
  apply sup_le_sup_right
  apply Obj.Hom.map_le.mpr
  intro t ht
  obtain ⟨x,hx,rfl⟩ := Tower.Sub.mem_cut.mp ht
  obtain ⟨hx,e⟩ := (R.red_graphOn q.sync X x.val.1 x.val.2).mp hx
  exact Obj.Hom.mem_map.mpr
    ⟨(A.base v).cls _ ⟨x.val.1,x.property.1⟩,Tower.Sub.mem_cut.mpr ⟨_,hx,rfl⟩, by
      rw [Bundle.Spec.bar, Contour.barMap, Tower.Hom.win_cls, Tower.Hom.win_cls]
      apply congrArg
      exact Subtype.ext e⟩

theorem rebate {k} (h : A.Fee B f k) (X Y) (s : Finset V) (z : V → ℝ)
    (hz : ∀ v ∈ s, ∃ g d, ∃ q : A.Spec B f v g, z v ≤ q.defect X Y d) :
    A.deg X + B.deg Y + ↑(∑ v ∈ s, wt v * z v) ≤
      A.deg (X ⊓ f.comap Y) + B.deg (f.map X ⊔ Y) + ↑k := by
  have hd v (hv : v ∈ s) : ∃ d, z v ≤ (A.prod B).defect B.face (A.obj.snd B.obj)
      ((R.snd A B).sends v) (f.graphOn X) Y d := by
    obtain ⟨g,d,q,hq⟩ := hz v hv
    exact ⟨d,hq.trans (R.defect_le_snd q X Y d)⟩
  choose! d hd using hd
  have e : f.graphOn X ⊓ (A.obj.snd B.obj).comap Y =
      f.graphOn (X ⊓ f.comap Y) := by
    ext ⟨x,y⟩
    change (x ∈ X ∧ f x = y) ∧ y ∈ Y ↔ (x ∈ X ∧ f x ∈ Y) ∧ f x = y
    constructor
    · rintro ⟨⟨hx,rfl⟩,hy⟩; exact ⟨⟨hx,hy⟩,rfl⟩
    · rintro ⟨⟨hx,hy⟩,rfl⟩; exact ⟨⟨hx,rfl⟩,hy⟩
  have hr := (R.snd A B).rebate (f.graphOn X) Y s d
  rw [e, f.snd_map_graphOn] at hr
  refine le_trans ?_ (add_le_add (hr.trans (add_le_add (R.graphOn_le _) le_rfl)) le_rfl)
  rw [add_right_comm _ _ (↑k : WithBot ℝ), add_right_comm _ _ (↑k : WithBot ℝ)]
  exact add_le_add (add_le_add (attach h (R.id A) X) le_rfl)
    (WithBot.coe_le_coe.mpr (Finset.sum_le_sum fun v hv =>
      mul_le_mul_of_nonneg_left (hd v hv) (W.pos v).le))

end Anchor
end WC

end OAI.NumberTheory.ShaFiniteness
