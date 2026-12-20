/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.WC.DegreePi

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj
open scoped HX.Sizes

set_option synthInstance.maxSize 4096

namespace Curve.Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
  {X Y Z R : C.Obj} {X' Y' Z' R' : HPrime → H.Obj} {p : HPrime}
  {a : W.Bundle X X'} {b : W.Bundle Y Y'} {c : W.Bundle Z Z'} {e : W.Bundle R R'}

variable {I : NSA.Obj.{0}} [G.Small I]
  {A B : I → C.Obj} {A' B' : I → HPrime → H.Obj}
  {α : ∀ i, W.Bundle (A i) (A' i)} {β : ∀ i, W.Bundle (B i) (B' i)}

open IPred

open Classical in
private theorem sum_plus (f : I → (X ⟶ₕ Y)) {s : IPred I} {i : I} (hi : i ∉ s)
    (hf : Legal f := by legal) :
    (∑ₕ j, if j ∈ plus i s then f j else 0) =
      (∑ₕ j, if j ∈ s then f j else 0) + f i := by
  have h := Hom.sum_add
    (f:=fun j => if j ∈ s then f j else 0)
    (g:=fun j => if j = i then f j else 0)
  rw [Hom.sum_ite_eq] at h
  rw [← h]
  refine Hom.sum_congr (fun j => ?_)
  by_cases e : j = i <;> simp [e,hi]

variable [C.Compact] [W.Graded] (a b)

/-- Sum bound with costs through any coarser scale. -/
theorem pole_sum_le {g : Scale} [g.Small I] (hg : g ≤ t.h)
    (f : I → (X ⟶ₕ Y)) (cost : I → G.R) {k : t.Speed}
    (h : ∀ i, a.pole b (f i) k ≤ₐ[g.v] cost i)
    (hf : Legal f := by legal) (hc : Legal cost := by legal) :
    a.pole b (∑ₕ i, f i) k ≤ₐ[g.v] Scale.sum cost := by
  classical
  have : Legal X' := a.legal_hot
  have : Legal Y' := b.legal_hot
  let F (s : IPred I) := ∑ₕ i, if i ∈ s then f i else 0
  have step (s) (i) (hi : i ∉ s) :
      a.pole b (F (plus i s)) k ≤ₐ[g.v] a.pole b (F s) k + cost i := by
    rw [show F (plus i s) = F s + f i from sum_plus f hi]
    rtrop -triggers only [h i, hg, a.pole_add b (F s) (f i) k]
  have t₁ := ipred_le_sum_thru (hg.trans t.gaps.2.2.le)
    (fun s => a.pole b (F s) k) cost step
  simp [F] at t₁
  rtrop -triggers only [t₁, a.pole_zero b k, hg]

theorem pole_sum [t.h.Small I] (f : I → (X ⟶ₕ Y)) (k : t.Speed := t.fast)
    (hf : Legal f := by legal) :
    a.pole b (∑ₕ i, f i) k ≤ₐ[t.h.v] Scale.sum (fun i => a.pole b (f i) k) := by
  have : Legal X' := a.legal_hot
  have : Legal Y' := b.legal_hot
  exact a.pole_sum_le b le_rfl f _ (fun _ => by rtrop -triggers only)

variable [W.HasPi] [t.r.Small I] (α)

theorem pole_coords (f : X ⟶ₕ Πₕ i, A i) (k : t.Speed := t.fast)
    (hA : Legal A := by legal) (hA' : Legal A' := by legal)
    (hα : Legal α := by legal) :
    a.pole (pi α hA hA' hα) f k ≤ₐ[t.h.v]
      Scale.sum (fun i => a.pole (α i) ((Hom.eval A i).comp f) k) := by
  have : t.h.Small I := Scale.Small.mono (inferInstance : t.r.Small I) t.gaps.2.1.le
  have : Legal X' := a.legal_hot
  have h := a.pole_sum_le (pi α) le_rfl
    (fun i => ((Hom.single A i).comp (Hom.eval A i)).comp f)
    (fun i => a.pole (α i) ((Hom.eval A i).comp f) k) (k:=k)
    (fun i => by rw [Hom.comp_assoc]; exact a.pole_before_arrow (arrow_single α i) _ k)
  rw [← Hom.sum_comp f, Hom.sum_single_eval A, Hom.id_comp] at h
  exact h

theorem pole_cocoords (f : (Πₕ i, A i) ⟶ₕ X) (k : t.Speed := t.fast)
    (hA : Legal A := by legal) (hA' : Legal A' := by legal)
    (hα : Legal α := by legal) :
    (pi α hA hA' hα).pole a f k ≤ₐ[t.h.v]
      Scale.sum (fun i => (α i).pole a (f.comp (Hom.single A i)) k) := by
  have : t.h.Small I := Scale.Small.mono (inferInstance : t.r.Small I) t.gaps.2.1.le
  have : Legal X' := a.legal_hot
  have h := (pi α).pole_sum_le a le_rfl
    (fun i => f.comp ((Hom.single A i).comp (Hom.eval A i)))
    (fun i => (α i).pole a (f.comp (Hom.single A i)) k) (k:=k)
    (fun i => by rw [← Hom.comp_assoc]; exact a.pole_after_arrow (arrow_eval α i) _ k)
  rw [← Hom.comp_sum f, Hom.sum_single_eval A, Hom.comp_id] at h
  exact h

theorem pole_pi (f : ∀ i, X ⟶ₕ A i) (k : t.Speed := t.fast)
    (hA : Legal A := by legal) (hA' : Legal A' := by legal)
    (hα : Legal α := by legal) (hf : Legal f := by legal) :
    a.pole (pi α hA hA' hα) (Hom.pi f) k ≤ₐ[t.h.v]
      Scale.sum (fun i => a.pole (α i) (f i) k) := by
  simpa (disch := licit) using a.pole_coords α (Hom.pi f) k

theorem pole_copi (f : ∀ i, A i ⟶ₕ X) (k : t.Speed := t.fast)
    (hA : Legal A := by legal) (hA' : Legal A' := by legal)
    (hα : Legal α := by legal) (hf : Legal f := by legal) :
    (pi α hA hA' hα).pole a (Hom.copi f) k ≤ₐ[t.h.v]
      Scale.sum (fun i => (α i).pole a (f i) k) := by
  simpa (disch := licit) using a.pole_cocoords α (Hom.copi f) k

variable (I)

theorem pole_diag (k : t.Speed := t.fast) :
    a.pole (a.copow I) (Hom.diag I X) k =ₐ[t.h.v] 0 := by
  have : Legal X' := a.legal_hot
  have : t.h.Small I := Scale.Small.mono (inferInstance : t.r.Small I) t.gaps.2.1.le
  have hd : Hom.diag I X = Hom.pi (fun _ : I => Hom.id X) := by ext; simp (disch := licit)
  rw [hd]
  unfold copow
  have h := a.pole_pi (fun _ : I => a) (fun _ => Hom.id X) k
  rw [Scale.sum_const (I:=I) (a.pole a (Hom.id X) k)] at h
  rtrop only [h, a.pole_id k, t.h.small_mod I]

theorem pole_codiag (k : t.Speed := t.fast) :
    (a.copow I).pole a (Hom.codiag I X) k =ₐ[t.h.v] 0 := by
  have : Legal X' := a.legal_hot
  have : t.h.Small I := Scale.Small.mono (inferInstance : t.r.Small I) t.gaps.2.1.le
  have hd : Hom.codiag I X = Hom.copi (fun _ : I => Hom.id X) := by
    refine Hom.pi_left_ext (fun _ => ?_)
    ext; simp (disch := licit)
  rw [hd]
  unfold copow
  have h := a.pole_copi (fun _ : I => a) (fun _ => Hom.id X) k
  rw [Scale.sum_const (I:=I) (a.pole a (Hom.id X) k)] at h
  rtrop only [h, a.pole_id k, t.h.small_mod I]

end Curve.Bundle
end OAI.NumberTheory.RankCircuits.Square
