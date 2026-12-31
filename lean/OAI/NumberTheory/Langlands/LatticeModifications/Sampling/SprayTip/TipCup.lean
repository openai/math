module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Atrium
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.LiveTour
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Nudged.NudgeTrace
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.TipBadge

/-! # The gust gives a marked tip on a compact piece -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {s : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {P : Y.Spar}
    {d : ℕ} {H : Hasse s d} {B : Set (Face H)} {N : Cone d}
    {ct : Y.Activation r C}
    {X : Type} {W : World C σ X}
    {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}
    [NeZero O.level] {U : UFrame ℕ} {T : TwoStage F U}
    {i : Fin d} {p : Face H} {y : ℕ → Rider W ct ℓ p}

open scoped Ultra Pallet
attribute [local instance] perfAO

namespace SprayTip

variable [ChartDimAPI R.k] (v : Atrium H)
    (hu : U.f ≤ Filter.atTop)
include v hu

lemma tracing {a : Pulse H i.isLt.le} {x : Rider W ct ℓ a.toFace}
    {y : ℕ → Rider W ct ℓ a.toFace} (h : Nudged (i := i) a x y)
    (t : SprayTip T (p := a.toFace) (fun n => (y n).lift))
    (z : RootPt Y.special T.AO) (pt : z.pt = t.z)
    (raw : z.badge.data = foam T (fun n => (y n).frame)) :
    Tracing z where
  curve := by rw [pt]; exact h.dim t v.toFirm hu
  pad := by
    change ∃ pad : S.atlas O.level ⟶ S.atlas ⊤, pad.app ((S.forget le_top).app z.badge.data) = _
    rw [raw]
    exact knit_pad T h.knits
  thin V f c hd _ st := by
    have e : point (z.badge.low O.level) ⊥ =
        ptMap (dataMap Y) (ptMap Y.spIncl (point t.z ⊥)) := by
      rw [ptMap_point,ptMap_point,← t.foam_raw,←raw]; rfl

    rw [e]
    intro m
    refine h.thin t _ st m ?_
    rintro _ ⟨x,rfl⟩
    refine (c.dimCl_map_le v.atlas _ _).trans ?_
    rw [S.overhead_eq] at hd
    exact WithBot.coe_le_coe.mp ((dimCl_le_dim x).trans hd)

lemma cup [AccessAPI R]
    (t : SprayTip T (p := p) (fun n => (y n).lift))
    (g : GustCase i y) (e : t.Edge i) :
    ∃ c ≤ H.step i, CompactSupport c ∧
      ∃ z : RootPt Y.special T.AO, z.pt = t.z ∧ z.badge.data = foam T (fun n => (y n).frame) ∧
        point z.pt ⊥ ∈ c.set ∧ ((Spacious c z ∧ Burns (H.step (i.val+1)) z) ∨ Tracing z) := by
  cases g with
  | last hi lt =>
    have cp : CompactSupport (H.step i) := Hasse.compact_penult v.layer v.sp v.cuts hi
    obtain ⟨z,pt,r⟩ := t.badge cp (all_by_tip (H.step i).closed e.1)
    refine ⟨_,le_rfl,cp,z,pt,r,by rw [pt]; exact e.1,Or.inl ⟨.inl
      ⟨Hasse.dim_penult v.cuts hi,v.pure_end i hi⟩,?_⟩⟩
    unfold Burns
    rw [pt]
    exact ⟨e.2,_,t.burn v.cuts e (.of_forall lt)⟩
  | @nudge a x _ h =>
    obtain ⟨c,s,cp,u⟩ := v.access i.val i.isLt.le x.root h.mark h.off
    have m := u _ e.1 (h.specializes t)
    obtain ⟨z,pt,r⟩ := t.badge cp (all_by_tip c.closed m)
    exact ⟨c,s,cp,z,pt,r,pt ▸ m,Or.inr (tracing v hu h t z pt r)⟩

end SprayTip
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
