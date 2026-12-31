module

public import OAI.NumberTheory.Langlands.Hyper.Res.Ore
import OAI.NumberTheory.Langlands.Hyper.Grade.Projection

/-!
# The roof criterion for vanishing

Prove: a single roof is zero iff after refinement it becomes nullhomotopic.
Main step: each finite linear combination of defining relations passes the following
test. Fix m; for some sufficiently fine cut-off resolution, if we evaluate the m-piece
on a resolution mapping to all resolutions coarser than the cut-off (with arbitrary
maps to the rest), we get a map which becomes nullhomotopic after further refinement.
Use the refinement calculus of `Res.Ore`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C} {L : Sys k C}
  {V : Coeff k C}

namespace H

variable (m : ℤ)

private def eval (S : Res J L) (p : ∀ R : Res J L, Cycle S.toCoeff R.toCoeff 0) :
    Formal J L V →ₗ[k] Cycle S.toCoeff V m :=
  fold fun R n =>
    if e : n = m then by subst n; exact Cycle.preLinear (p R) else 0

private lemma eval_basi (S) (p) (R : Res J L) (f : Cycle R.toCoeff V m) :
    eval m S p (basi R f) = f.pre (p R) := by rw [eval, fold_basi, dite_eq_left rfl]; rfl

private lemma eval_ne (S) (p) (R : Res J L) {n : ℤ} (h : n ≠ m)
    (f : Cycle R.toCoeff V n) :
    eval m S p (basi R f) = 0 := by rw [eval, fold_basi, dite_eq_right h]; rfl


private lemma eval_pre (S T) (p) (a : Res.Map T S) (v : Formal J L V) :
    eval m T (fun R => (p R).pre a.hom) v = (eval m S p v).pre a.hom := by
  classical
  induction v using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]; rfl
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]; rfl
  | of i f =>
    obtain ⟨R,n⟩ := i
    change eval _ _ _ (basi R f) = (eval _ _ _ (basi R f)).pre _
    by_cases e : n = m
    · subst n; rw [eval_basi, eval_basi]; rfl
    · rw [eval_ne _ _ _ _ e, eval_ne _ _ _ _ e]; rfl

variable [CharZero k]

private lemma valid (v : Formal J L V) (h : v ∈ rels J L V) :
    ∃ D : Res J L, ∀ (S : Res J L) p,
      (∀ (R : Res J L), D.Map R →
        ∀ X x, R.ε.app X ((p R).app X x) = S.ε.app X x) →
      ∃ T : Res J L, ∃ a : T.Map S, ((eval m S p v).pre a.hom).Null := by
  induction h using Submodule.span_induction with
  | zero =>
    exact ⟨.trivial J L, fun S _ _ => ⟨S, .id S, by rw [map_zero]; exact Cycle.Null.zero⟩⟩
  | smul r _ _ ih =>
    obtain ⟨D,hD⟩ := ih
    refine ⟨D, fun S p hp => ?_⟩
    obtain ⟨T,a,ha⟩ := hD S p hp
    exact ⟨T,a,by rw [map_smul]; exact ha.smul r⟩
  | add _ _ _ _ ih jh =>
    obtain ⟨D₁,h₁⟩ := ih
    obtain ⟨D₂,h₂⟩ := jh
    obtain ⟨D,⟨b₁⟩,⟨b₂⟩⟩ := D₁.common D₂
    refine ⟨D, fun S p hp => ?_⟩
    obtain ⟨T,a,ha⟩ := h₁ S p (fun R r => hp R (r.comp b₁))
    obtain ⟨U,c,hc⟩ := h₂ T (fun R => (p R).pre a.hom) (fun R r X x =>
      (hp R (r.comp b₂) X _).trans (a.over X x))
    rw [eval_pre] at hc
    exact ⟨U,a.comp c,by rw [map_add]; exact (ha.pre c.hom).add hc⟩
  | mem _ hr =>
    change Rel _ at hr
    cases hr with
    | @refine R T n b f =>
      refine ⟨T, fun S p hp => ?_⟩
      rw [map_sub]
      by_cases e : n = m
      · subst n
        rw [eval_basi, eval_basi]
        exact S.refine_parallel_post R (b.hom.pre (p T)) (p R)
          (fun X x => (b.over X _).trans
            ((hp T (.id _) X x).trans (hp R b X x).symm)) f
      · rw [eval_ne _ _ _ _ e, eval_ne _ _ _ _ e, sub_self]
        exact ⟨S, .id _, Cycle.Null.zero⟩

variable {m}

/-- The criterion for vanishing. -/
theorem roof_eq_zero (R : Res J L) (f : Cycle R.toCoeff V m) :
    roof R f = 0 ↔ ∃ S : Res J L, ∃ a : S.Map R, (f.pre a.hom).Null := by
  classical
  constructor
  · intro h
    obtain ⟨D,hD⟩ := valid m (basi R f) (by rw [← ker_q]; exact h)
    obtain ⟨S,⟨b⟩,hR⟩ := D.common R
    let p (T : Res J L) := if e : Nonempty (S.Map T) then e.some.hom else 0
    obtain ⟨U,a,ha⟩ := hD S p (by
      intro T t
      have e : Nonempty (S.Map T) := ⟨t.comp b⟩
      rw [show p T = e.some.hom from dite_eq_left e]
      exact e.some.over)
    rw [eval_basi, show p R = hR.some.hom from dite_eq_left hR] at ha
    exact ⟨U, hR.some.comp a, ha⟩
  · rintro ⟨_,a,h⟩
    rw [← roof_refine a f]
    exact h.roof_zero

/-- Every homogeneous class is given by one roof. -/
theorem exists_roof {x} (hx : (gr J L V).Homog m x) :
    ∃ (R : Res J L) (f : Cycle R.toCoeff V m), roof R f = x := by
  rw [← hx.proj_self]
  clear hx
  induction x using H.induction with
  | roof R n f =>
    rw [(homog_roof R f).proj_eq]
    split
    · subst n; exact ⟨_,_,rfl⟩
    · exact ⟨R,0,map_zero _⟩
  | add _ _ hx hy =>
    obtain ⟨R,f,hf⟩ := hx
    obtain ⟨S,g,hg⟩ := hy
    obtain ⟨T,⟨a⟩,⟨b⟩⟩ := R.common S
    refine ⟨T, f.pre a.hom + g.pre b.hom, ?_⟩
    rw [map_add, map_add, roof_refine, roof_refine, hf, hg]

end H

end OAI.NumberTheory.Langlands.Hyper
