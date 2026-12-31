module

public import OAI.NumberTheory.Langlands.LatticeModifications.Finery
public import OAI.NumberTheory.Langlands.LatticeModifications.Rotary.Scaffold.Fork

/-! Increasing clutch precision. -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rotary
open AG Space uBranch
open scoped Stroke

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type}

variable {σ : E ≃ E} {w : List (Step n E)} {X : Space k}
variable [Finite E] {t l m u : ℕ} {f : X ⟶ marked p k σ w}
    (S : Scaffold t l f u) (T : Scaffold t m f u)
    (h : (m : ℕ∞) ≤ l)
open Scaffold

omit [Finite E] in
lemma lower_key : lowerOver f (le_refl (t : ℕ∞)) h ≫ tagKey .. = tagKey .. := by
  change tagKey .. ≫ isoJet.lower _ = _
  rw [isoJet.lower_refl,Category.comp_id]

omit [Finite E] in
lemma lower_clasp :
    lowerOver f (le_refl (t : ℕ∞)) h ≫ clasp .. =
      clasp .. ≫ isoJet.lower h := by
  unfold clasp
  rw [← Category.assoc,lowerOver_project,Category.assoc,returnLeg.lower_clutch,Category.assoc]
  rfl

lemma across_lower :
    S.across T _ (lower_key h) ≫ T.front = S.front ≫ isoBundle.lower _ _ h := by
  refine isoBundle.hom_ext ?_ ?_
  · change _ = (S.front ≫ _) ≫ _
    rw [Category.assoc,Category.assoc,isoBundle.lower_base]
    unfold Scaffold.front
    rw [pane_base,pane_base]
    change pb.snd .. ≫ lowerOver _ _ h ≫ portal .. = _
    rw [lowerOver_portal]
  · rw [Category.assoc,Category.assoc,isoBundle.lower_jet]
    refine Space.hom_ext fun _ x => ?_
    exact (balance_lower h le_rfl (S.steady x)
      (T.steady ((S.across T _ (lower_key h)).app x))
      (congrArg (fun z => z.app x.val.2) (lower_clasp h).symm)
      (by rw [isoJet.lower_refl]; rfl)).symm

variable [ChowBM k] [Biv (Space k)] [JetOrientation p k n E] [JetOrientationLaws p k n E]
    [JetAcyclic p k n E] [JetHomotopy p k n E] [MarkerAPI p k n E]
    [MarkerOrientation p k n E] [MarkerOrientationLaws p k n E] [LoftLaw p k n E]

include S in
lemma rise :
    (orient t m f).thenAs
      ((returnLeg.orientLower ..).base (MarkerAPI.atlas_cart T.bound T.r h))
      (lowerOver_portal ..) = orient t l f := by
  let b := unwind p k n E h
  let i := lowerOver f (le_refl (t : ℕ∞)) h
  let s := MarkerAPI.atlas_cart T.bound T.r h
  let δ := (b.base (returnLeg.isPullback_lower ..)).base s
  suffices T.D ⨟ δ = S.D by
    rw [Stroke.concat _ _ (lowerOver_portal ..)] at this
    exact Stroke.mk_inj this
  have d : b.Copy (clasp ..) (clasp ..) δ :=
    (b.copy _).trans (Stroke.copy ..)
  let q := isoBundle.isPullback_lower prod.snd (prod.fst ≫ finish f) h
  let γ := b.base q
  have w : T.W ⨟ γ = S.W := by
    have z := T.copy_W.comp (b.copy q)
    change ((spin ..) ⨟ unwind ..).Copy .. at z
    rw [spin_unwind] at z
    exact z.unique S.copy_W (isoBundle.lower_base ..)

  let j := S.across T i (lower_key h)
  have c : T.R.Copy γ.f j S.R := S.copied_R T _ _ _ (across_lower ..)
  have d' : T.J.Copy δ.f j S.J := S.copied_J ..

  let kappa := γ.base c.pb.flip
  have z : b.Copy T.shaft S.shaft kappa :=
    (b.copy _).trans (γ.copy c.pb.flip)

  have z' : b.Copy (T.J.f ≫ clasp ..) (S.J.f ≫ clasp ..) kappa := by
    have ac : BAcyclic (isoJet.gd p k n E l).src := (JetAcyclic.acyclic (Nat.cast_pos.mp (S.r.pos.trans_le S.r.le))).src
    refine z.triangle (isoJet.lowerMap h) ac rfl (S.crossFork T) ?_ ?_
    · intro A x
      change GD.Triangle (isoJet.gd ..) _ ((S.crossFork T ≫ isoJet.lower h).app x) _
      rw [S.crossFork_lower]
      exact T.triangle x
    · intro A y
      change GD.Triangle (isoJet.gd ..) _ ((S.across T _ (lower_key h) ≫ S.crossFork T).app y) _
      rw [across_crossFork _ _ _ (lowerOver_snd ..)]
      exact S.triangle y
  have r : δ.Copy T.J.f S.J.f kappa := d.factor z' d'.pb.w.symm rfl rfl
  apply S.J_univ.cancel (lowerOver_portal ..)
  rw [Stroke.assoc, d'.swap r, ← Stroke.assoc,T.stable, Stroke.assoc,
      ← c.swap (γ.copy c.pb.flip), ← Stroke.assoc,w,S.stable]

variable (p k n E)
theorem riseLaw : RiseLaw p k n E where
  orient r hf h :=
    rise ⟨_,r.increase h,hf,le_rfl⟩
      ⟨_,r,hf,Nat.add_le_add (Nat.cast_le.mp h) (Nat.cast_le.mp h)⟩ h

end OAI.NumberTheory.Langlands.LatticeModifications.Rotary
