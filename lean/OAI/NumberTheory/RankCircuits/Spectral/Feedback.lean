/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Spectral.Entry

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag

open NSA Growth
set_option synthInstance.maxSize 4096
variable {G g : Scale} {κ : HX.Sig G} {C : HX G κ} {V W : C.Obj}
  (X : V.Flag) (f : V ⟶ₕ W) (Y : W.Flag)

/-- Trim X to send it inside Y. -/
def feedback :=
  X.zip Y (fun a b => a ⊓ f.preimage b)
    ⟨fun l r => inf_le_inf l (f.preimage_mono r), by simp, by simp⟩

theorem Fits.feedback (h : X.Fits g) (k : Y.Fits g) :
    (X.feedback f Y).Fits g :=
  let ⟨_,_,m,x,y⟩ := h.both k; ⟨_,m,x.zip y⟩

theorem feedback_le : X.feedback f Y ≤ X := fun _ => inf_le_left

theorem feedback_via : (X.feedback f Y).Via f Y :=
  via_iff.mpr fun _ => inf_le_right

theorem cut_feedback (t) : (X.feedback f Y).cut t = X.cut t ⊓ f.preimage (Y.cut t) := rfl

theorem tr_feedback :
    X.tr - (X.feedback f Y).tr = X.leak f Y := by
  layer t
  rw [cut_feedback, Hom.leak_image]; unfold Sub.leak
  ring

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag

namespace OAI.NumberTheory.RankCircuits.Arena.Pt

open NSA Growth HX
set_option synthInstance.maxSize 4096
variable {G g : Scale} {κ : HX.Sig G} {C : HX G κ}
variable {V W : (C.views g).Obj}
variable {P : V.Pt} {Q : W.Pt}
  {f : V.carrier ⟶ₕ W.carrier}

theorem feedback (P : V.Pt) (f : V.carrier ⟶ₕ W.carrier) (Q : W.Pt)
    (e : V.unit = W.unit) :
    ∃ A ≤ P, A.Entry f Q ∧ P.tr - A.tr = P.leak f Q := by
  obtain ⟨X,x⟩ := P.lift_raw
  obtain ⟨Y,y⟩ := Q.lift_raw
  have z := V.projects_project (X.feedback f Y) (x.fits.feedback X f Y y.fits)
  exact ⟨_, z.le x (X.feedback_le f Y),
    (z.leak f y).eq (Obj.reads_zero _) (X.feedback_via f Y).leak,
    (x.tr.sub z.tr).eq (x.leak_left f y e) (X.tr_feedback f Y)⟩

/-- Routing from all means routing from their join. -/
theorem Entry.of_isLUB (e : V.unit = W.unit)
    {s : Set V.Pt} (k : IsLUB s P)
    (h : ∀ A ∈ s, A.Entry f Q) : P.Entry f Q := by
  obtain ⟨D,l,r,t⟩ := P.feedback f Q e
  apply r.left (k.2 ?_)
  intro A d
  have i := leak_left_le (f := f) (Q := Q) (sup_le (k.1 d) l)
  rw [← t, ((h A d).sup_left r).leak, add_zero, sub_le_sub_iff_left] at i
  exact sup_eq_right.mp (eq_of_le_of_tr_ge le_sup_right i).symm

end OAI.NumberTheory.RankCircuits.Arena.Pt
