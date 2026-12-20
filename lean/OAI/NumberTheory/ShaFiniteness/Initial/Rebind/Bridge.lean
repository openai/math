module
public import OAI.NumberTheory.ShaFiniteness.Initial.Rebind.Start
public import OAI.NumberTheory.ShaFiniteness.Initial.Rebind.General
public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Pi

/-!
# Rebinding through branch columns of a restriction
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits Stage Stage.Obj Tower WC WC.Bundle Filter OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096

open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} {W : WC D.wt} [W.Sound] {s t : Stamp}

theorem WC.Bundle.Sync.recoat {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
    {A B : W.Bundle} {a : W.Coat A.face} {b : W.Coat B.face} {f v g}
    (s : A.Sync B f v g)
    (i : a.bundle.Sync A A.obj.id v (A.loc v).id)
    (j : B.Sync b.bundle B.obj.id v (B.loc v).id) :
    a.bundle.Sync b.bundle f v g := by
  have e := j.comp (s.comp i)
  exact e

namespace Plate
variable (P : Plate D W s) (Q : Plate D W t)

/-- Sufficient conditions to recoat Q, generating it from P. -/
structure Cloth (f : P.obj ⟶ₒ Q.obj) : Prop where
  src : P.Olden
  tgt : Q.Olden
  surj : Function.Surjective f
  act {T : D.Bop} : T.Rat → f.comp (P.act T) = (Q.act T).comp f
  spec (w : ℝ) (u) : ∃ g, (P.sep w).Spec (Q.sep w) f u g ∧
    g.Sends (P.base u) (Q.base u) ∧
    ∀ y ∈ Q.base u, ∃ x ∈ P.base u, g x = y

def branches : W.C.pi (fun _ : D.Br => P.obj) ⟶ₒ P.obj :=
  ∑ σ : D.Br, (P.pr {σ}).comp (Obj.eval _ σ)

theorem branches_apply (x) : P.branches x = ∑ σ : D.Br, P.pr {σ} (x σ) := by
  simp [branches]

theorem branches_single [DecidableEq D.Br] (σ) :
    P.branches.comp (Obj.single _ σ) = P.pr {σ} := by
  ext x
  rw [Obj.Hom.comp_apply, branches_apply, Finset.sum_eq_single σ]
  · rw [Obj.single_apply_same]
  · intros; rw [Obj.single_apply_of_ne (by assumption),map_zero]
  · simp

theorem branches_diag (x) : P.branches (fun _ => x) = x := by
  rw [branches_apply,← Obj.Hom.sum_apply,P.sum_pr,Obj.Hom.one_apply]

abbrev copies (w) := Bundle.pi fun _ : D.Br => P.sep w

theorem branches_spec (h : P.Olden) (w u) :
    ∃ g, (P.copies w).Spec (P.sep w) P.branches u g ∧ ∀ x, g (fun _ => x) = x := by
  refine ⟨_, Spec.sum (fun σ _ =>
    (h.sep_spec (D.good_proj {σ}) w w u).comp (spec_eval _ σ u)), ?_⟩
  intro x
  rw [Tower.Hom.sum_apply]
  change (∑ σ, P.hot u (D.proj {σ}) x) = x
  rw [← Tower.Hom.sum_apply, ← P.hot_sum u _ (fun _ _ => D.rat_proj _), D.sum_proj, P.hot_one]
  rfl

/-- Recoating of Q through P. -/
structure Dress (f : P.obj ⟶ₒ Q.obj) where
  cloth : P.Cloth Q f
  coat (w : ℝ) : W.Coat Q.toFace
  bind (w) : (P.copies w).Rebind (Q.sep w) (f.comp P.branches)
    (((coat w).bundle).modify Q.enf Q.enf_fin).coat

variable {P Q} {f : P.obj ⟶ₒ Q.obj}

theorem Cloth.dress (h : P.Cloth Q f)
    (hr : ∀ w, (P.copies w).Rational (Q.sep w) (f.comp P.branches)) :
    Nonempty (P.Dress Q f) := by
  have ex (w) : ∃ c, (P.copies w).Rebind (Q.sep w) (f.comp P.branches) c := by
    refine rebind (h.surj.comp (fun _ => ⟨_,P.branches_diag _⟩))
      Q.base (Q.enf_fin.mono fun _ => Eq.symm) (fun u => ?_) (hr w)
    obtain ⟨g,hg,-,ho⟩ := h.spec w u
    obtain ⟨b,hb,hd⟩ := P.branches_spec h.src w u
    refine ⟨_, hg.comp hb, ?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := ho y hy
    exact ⟨fun _ => x, Lat.mem_pi.mpr (fun _ => P.le_enf u hx),
      by rw [Tower.Hom.comp_apply, hd]⟩
  choose c hc using ex
  exact ⟨⟨h, fun w => ((c w).bundle.modify Q.base
    (Q.enf_fin.mono fun _ => Eq.symm)).coat, hc⟩⟩

namespace Dress
variable (d : P.Dress Q f)

@[implicit_reducible] def board : Board D W t where
  __ := Q.toBoard
  coat := d.coat
  sync hT w w' u :=
    (Q.sync hT w w' u).recoat (A := Q.can w) (B := Q.can w') (a := d.coat w) (b := d.coat w')
      ((d.bind w).sync u) ((d.bind w').inv u).sync

theorem spec (w u) : (d.board.can w).Spec (Q.can w) Q.obj.id u (Q.loc u).id :=
  ⟨(d.bind w).sync u, fun _ hx => hx⟩

theorem inv (w u) : (Q.can w).Spec (d.board.can w) Q.obj.id u (Q.loc u).id :=
  ⟨((d.bind w).inv u).sync, fun _ hx => hx⟩

theorem fee {w k} (h : (P.copies w).Fee (Q.sep w) (f.comp P.branches) k) :
    (d.board.can w).Fee (Q.can w) Q.obj.id k :=
  (fee_modify_iff (A := d.board.can w) (B := Q.can w) Q.enf Q.enf Q.enf_fin Q.enf_fin
    (fun u => .inr ⟨_, d.spec w u, fun _ hx => hx⟩)).mp ((d.bind w).fee h)

theorem mass {w k} (h : (P.copies w).Fee (Q.sep w) (f.comp P.branches) k) :
    (d.board.can w).mass ≤ (Q.can w).mass + k := by
  have := ((d.fee h).inverse (g := Q.obj.id) (fun _ => rfl) (fun _ => rfl)).nonneg
  linarith

theorem column (w σ) :
    (P.sep w).Integral (d.board.sep w) (f.comp (P.pr {σ})) := by
  classical
  rw [← P.branches_single]
  exact (d.bind w).integral.comp (integral_single (fun _ => P.sep w) σ)

theorem integral (w) :
    (P.can w).Integral (d.board.can w) f := by
  have step : (P.sep w).Integral (d.board.sep w) f := by
    have eq : (∑ σ, f.comp (P.pr {σ})) = f := by
      ext x
      rw [Obj.Hom.sum_apply]
      simp only [Obj.Hom.comp_apply, ← map_sum, ← Obj.Hom.sum_apply, P.sum_pr, Obj.Hom.one_apply]
    refine Eq.mp (congrArg ((P.sep w).Integral (d.board.sep w)) eq) ?_
    exact Integral.sum (fun _ _ => d.column _ _)
  apply (fee_modify_iff P.enf Q.enf P.enf_fin d.board.enf_fin ?_).mp
  · exact step
  intro u
  obtain ⟨g,hg,hb,-⟩ := d.cloth.spec w u
  exact .inr ⟨g, (d.inv w u).comp ⟨hg.sync,hb⟩, hg.sends⟩

/-- Test integrality column by column. -/
theorem test {X : W.Bundle} {g : Q.obj ⟶ₒ X.obj} {w}
    (hs : ∀ u, ∃ l, (d.board.sep w).Spec X g u l)
    (h : ∀ σ, (P.sep w).Integral X (g.comp (f.comp (P.pr {σ})))) :
    (d.board.sep w).Integral X g := by
  classical
  apply (d.bind w).test (g := g) hs
  apply Integral.of_single (D := fun _ => P.sep w)
  intro σ
  rw [Obj.Hom.assoc,Obj.Hom.assoc]
  have i : P.branches.comp (Obj.single (fun _ => (P.sep w).obj) σ) = P.pr {σ} :=
    P.branches_single σ
  rw [i]
  exact h σ

end OAI.NumberTheory.ShaFiniteness.Plate.Dress
