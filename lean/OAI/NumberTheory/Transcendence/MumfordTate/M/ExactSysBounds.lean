module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactSysFacts
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactBoundSpec
import OAI.NumberTheory.Transcendence.Geo.Betti.Units

/-! # Presentations by smooth affine or smooth projective cohomology -/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Measurement

open AlgebraicGeometry Cell Deep Groups Filter

local notation "s" => algebraMap ℚ ℂ

variable [RealizationKit] {pp : PP}
  {n : Type} [DecidableEq n] [Fintype n] {X : Sys ⊥ n}

private lemma nonneg_source {A : SchFT ℚ} {i t : ℤ}
    (h : (sysRule pp ⊥).From tateSys (single A) i t X) :
    ∃ i : ℤ, 0 ≤ i ∧ (sysRule pp ⊥).From tateSys (single A) i t X := by
  rcases le_or_gt 0 i with hi|hi
  · exact ⟨_,hi,h⟩
  obtain ⟨m,r,hs⟩ := h
  have : Subsingleton (Betti.cohom ℚ (A.pt (Sp.pt s)) i) :=
    Betti.cohom_subsingleton_neg hi
  have : Subsingleton ((single A).HB (Sp.pt s) ℚ i) :=
    (singleB (Sp.pt s) ℚ i A).injective.subsingleton
  have : IsEmpty m := ⟨fun x => r.b.ne_zero x (Subsingleton.elim ..)⟩
  obtain ⟨k,⟨q⟩⟩ := (single A).exists_frames s 0
  exact ⟨0,le_rfl,FI.of (Fin k),q,hs.trans (.of_isEmpty ..)⟩

variable [SysFacts pp] [FrameRule.Reduction]

lemma mixed_bound (hx : GeometricAt pp ⊥ X) : ∃ N, Bound pp false X N := by
  have hs := hx.affine_source bot_le
  rw [RSys.base_refl] at hs
  obtain ⟨A,_,t,sm,af,h⟩ := hs
  obtain ⟨i,hi,m,r,hsub⟩ := nonneg_source h
  let Y : Unit → Sys ⊥ m := fun _ => (r.sys pp ⊥).tateTwist tateSys t
  exact ⟨i+21-t,FI.of Unit,fun _ => m,Y,
    fun _ => ⟨A,i,t,r,hi,by omega,sm,af,rfl⟩,
    hsub.trans (RSys.subquotient_iSum Y ())⟩

variable [Geo.Mixed] [HodgePolar]

private lemma pure_piece {w : ℤ} (hx : GeometricAt pp ⊥ X) (hw : X.PureWeight RI.hod w) :
    ∃ (m : FI) (Y : Sys ⊥ m), SplitsOff X Y ∧ ∀ᶠ N in atTop, SourcePiece pp true N Y := by
  have hs := hx.pure_source bot_le hw
  rw [RSys.base_refl] at hs
  obtain ⟨A,_,t,sm,pj,-,h⟩ := hs
  obtain ⟨i,hi,m,r,hsub⟩ := nonneg_source h
  refine ⟨m,_,split (geo_twist (geo_frame pp r) t) (smooth_proj_twist pp r t) hsub,
    eventually_atTop.mpr ⟨i+21-t,fun N hN => ?_⟩⟩
  exact ⟨A,i,t,r,hi,by omega,sm,pj,rfl⟩

lemma pure_bound (hx : PurePart pp X) : ∃ N, Bound pp true X N := by
  obtain ⟨hx,l,b,V,hiso,hpw⟩ := hx
  have piece (i) : ∃ (m : FI) (Y : Sys ⊥ m),
      SplitsOff (V i) Y ∧ ∀ᶠ N in atTop, SourcePiece pp true N Y := by
    obtain ⟨_,hw⟩ := hpw i
    exact pure_piece ((closed pp).subquotient hx
      ((RSys.subquotient_iSum V i).trans hiso.symm.subquotient)) hw
  choose m Y hs he using piece
  obtain ⟨N,hN⟩ := (eventually_all.mpr he).exists
  exact ⟨N,l,m,Y,hN,
    splitsOff_iff.mp ((SplitsOff.of_isomorphic hiso).trans (.iSum hs))⟩

omit [FrameRule.Reduction] [HodgePolar] in
lemma result_of_bounded (b : BoundedResult pp) : Result pp where
  mixed X hx := by
    obtain ⟨N,h⟩ := b.mixed_bound X hx
    exact eventually_atTop.mpr ⟨N,fun _ => b.mixed_goal X h⟩
  pure_clause X hx := by
    obtain ⟨N,h⟩ := b.pure_bound X hx
    exact eventually_atTop.mpr ⟨N,fun _ => b.pure_goal X h⟩
  tensor_closed := pure_closed pp
  smooth_projective r _ _ := pure_smooth_projective pp r
  tate := pure_tate pp

end OAI.NumberTheory.Transcendence.MumfordTate.M.Measurement
