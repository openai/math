/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.WC.Pole
public import OAI.NumberTheory.RankCircuits.Square.WC.Pi
public import OAI.NumberTheory.RankCircuits.NSA.IPredSum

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
private theorem join_plus (V : I → X.Sub) (s : IPred I) (i : I)
    (hV : Legal V := by legal) :
    (⋁ₕ j, if j ∈ plus i s then V j else ⊥) =
      V i ⊔ (⋁ₕ j, if j ∈ s then V j else ⊥) := by
  apply eq_of_forall_ge_iff
  intro T
  simp (disch := licit) [Sub.join_le_iff, apply_ite (· ≤ T), or_imp, forall_and]

variable [C.Compact] [W.Graded]
variable (a α)

theorem d_direct [t.h.Small I] (f : ∀ i, A i ⟶ₕ X)
    (hf : ∀ i, ∃ f' g g', (α i).Arrow a (f i) f' ∧ a.Arrow (α i) g g' ∧
      g.comp (f i) = Hom.id _ ∧ ∀ j, j ≠ i → g.comp (f j) = 0)
    (U : ∀ i, (A i).Sub) (k : t.Speed := t.fast)
    (hA : Legal A := by legal) (hA' : Legal A' := by legal)
    (hα : Legal α := by legal)
    (lf : Legal f := by legal) (hU : Legal U := by legal) :
    a.d (⋁ₕ i, (f i).image (U i)) k =ₐ[t.h.v] Scale.sum (fun i => (α i).d (U i) k) := by
  classical
  have : Legal X' := a.legal_hot
  let P (s : IPred I) := ⋁ₕ i, if i ∈ s then (f i).image (U i) else ⊥
  have step (s) (i) (hi : i ∉ s) :
      a.d (P (plus i s)) k =ₐ[t.h.v] a.d (P s) k + (α i).d (U i) k := by
    obtain ⟨f',g,g',hf,hg,h₁,h₂⟩ := hf i
    unfold P
    rw [join_plus _ s i, add_comm]
    refine hf.d_split hg h₁ _ _ (Sub.join_le (fun j => ?_)) k
    split
    · rw [Hom.image_le_iff]
      intro x _
      rw [Hom.mem_ker, ← Hom.comp_apply, h₂ j (by rintro rfl; contradiction)]
      simp
    · exact bot_le
  simpa [P] using ipred_eq_sum_thru t.gaps.2.2.le (fun s => a.d (P s) k) _ step

variable [W.HasPi] [t.r.Small I]

theorem d_pi (U : ∀ i, (A i).Sub) (k : t.Speed := t.fast)
    (hA : Legal A := by legal) (hA' : Legal A' := by legal)
    (hα : Legal α := by legal) (hU : Legal U := by legal) :
    (pi α hA hA' hα).d (Sub.pi U) k =ₐ[t.h.v] Scale.sum (fun i => (α i).d (U i) k) := by
  have : t.h.Small I := Scale.Small.mono (inferInstance : t.r.Small I) t.gaps.2.1.le
  rw [Sub.pi_eq_join]
  refine (pi α).d_direct α (Hom.single A) (fun i => ⟨_,_,_,
    arrow_single α i, arrow_eval α i, ?_,?_⟩) U k
  · ext; simp (disch := licit)
  · intro j hj
    ext; simp (disch := first | exact Ne.symm hj | licit)

theorem vol_pi (k : t.Speed := t.fast)
    (hA : Legal A := by legal) (hA' : Legal A' := by legal)
    (hα : Legal α := by legal) :
    (pi α hA hA' hα).vol k =ₐ[t.h.v] Scale.sum (fun i => (α i).vol k) := by
  simpa (disch := licit) using d_pi α (fun _ => ⊤) k

omit [C.Compact] in
private theorem graph_block_join (f : ∀ i, A i ⟶ₕ B i)
    (hA : Legal A) (hB : Legal B) (hf : Legal f) :
    (Hom.block f).graph =
      ⋁ₕ i, ((Hom.single A i).prod (Hom.single B i)).image (f i).graph := by
  rw [← Hom.graphOver_top, ← Sub.pi_top (A:=A), Sub.pi_eq_join,
    Hom.graphOver_eq_image, Hom.image_join _]
  congr 1
  funext i
  rw [← Hom.graphOver_top, Hom.graphOver_eq_image,
    ← Hom.image_comp, ← Hom.image_comp]
  congr 1
  ext; simp (disch := licit)

variable (β)

theorem pole_block (f : ∀ i, A i ⟶ₕ B i) (k : t.Speed := t.fast)
    (hA : Legal A := by legal) (hA' : Legal A' := by legal)
    (hα : Legal α := by legal)
    (hB : Legal B := by legal) (hB' : Legal B' := by legal)
    (hβ : Legal β := by legal)
    (hf : Legal f := by legal) :
    (pi α hA hA' hα).pole (pi β hB hB' hβ) (Hom.block f) k
      =ₐ[t.h.v] Scale.sum (fun i => (α i).pole (β i) (f i) k) := by
  have : t.h.Small I := Scale.Small.mono (inferInstance : t.r.Small I) t.gaps.2.1.le
  unfold pole
  rw [graph_block_join f hA hB hf,
    Scale.sum_sub (f:=fun i => (α i).vol k) (by legal) (by legal)]
  have h := (pi α ×ᵥ pi β).d_direct (fun i => α i ×ᵥ β i)
    (fun i => (Hom.single A i).prod (Hom.single B i))
    (fun i => ⟨_,_,_,(arrow_single α i).prod (arrow_single β i),
      (arrow_eval α i).prod (arrow_eval β i),
      by ext <;> simp (disch := licit), fun j hj => by
        ext <;> simp (disch := first | exact Ne.symm hj | licit)⟩)
    (fun i => (f i).graph) k
  rtrop -triggers only [h, vol_pi α k]

end Curve.Bundle
end OAI.NumberTheory.RankCircuits.Square
