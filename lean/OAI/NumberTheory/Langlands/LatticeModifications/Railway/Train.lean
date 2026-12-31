module

public import OAI.NumberTheory.Langlands.LatticeModifications.MatricesGear
public import OAI.NumberTheory.Langlands.LatticeModifications.Railway.Rail

/-! Acting on a gear. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Railway
open AG Space uBranch

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {σ : E ≃ E}
  {a t l : ℕ} {w u v : List (Step n E)}

section
variable {X Y Z : Space k} {G : GD X} {f : Y ⟶ X} (P : G.Action f)
    (i : Z ⟶ Y) [Mono i]

omit [Mono i] in
private def throw : pb G.src (i ≫ f) ⟶ Y :=
  pb.lift (pb.fst ..) (pb.snd .. ≫ i) (pb.condition ..) ≫ P.action

private lemma restrict (j : pb G.src (i ≫ f) ⟶ Z) (e : j ≫ i = throw P i) :
    ∃ Q : G.Action (i ≫ f), Q.Equivariant P (GD.refl _) i := by
  have h {A} (a : G.arr A) (x : Z A) (h : G.src.app a = (i ≫ f).app x) :
      i.app (j.app ⟨(a,x),h⟩) = P.act a (i.app x) h :=
    congrArg (fun k => k.app ⟨(a,x),h⟩) e
  refine ⟨{
    act := fun a x b => j.app ⟨(a,x),b⟩
    act_map := fun φ a x b => (j.naturality φ ⟨(a,x),b⟩)
    app_act := fun a x b => by rw [Space.comp_app,h,P.app_act]
    act_id := ?_
    act_comp := ?_ }, fun _ => rfl, h⟩
  · intro A _ x _
    apply (Space.mono_iff_injective i).mp ‹_› A
    rw [h,P.act_id]
  · intro A _ _ x _ _
    apply (Space.mono_iff_injective i).mp ‹_› A
    simp only [h]
    exact P.act_comp ..

end

variable (p k) {A B : List (Step n E)} {m : ℕ∞}

open isoJet

set_option backward.isDefEq.respectTransparency.types false in
lemma gear_action (r : JetReaches m (A ++ (u ++ B))) (s : JetReaches m (A ++ (v ++ B))) :
    ∃ Q : (gd p k n E m).Action (gear.fst p k A u v B ≫ chain.src ..),
      Q.Equivariant (chain.jetAction p k r) (GD.refl _) (gear.fst ..) ∧
      Q.Equivariant (chain.jetAction p k s) (GD.refl _) (gear.snd ..) := by
  let i := gear.full p k A u v B
  have : Mono i := ⟨fun _ _ h => gear.ext (h =≫ pair.fst ..) (h =≫ pair.snd ..)⟩
  let P := pair.jetAction p k r s
  let f := throw P i ≫ pair.fst ..
  let g := throw P i ≫ pair.snd ..
  have left : f ≫ chain.left .. = g ≫ chain.left .. := by
    refine Space.hom_ext fun _ x => ?_
    change (transport x.val.1 ((gear.fst ..).app x.val.2) _).left =
      (transport x.val.1 ((gear.snd ..).app x.val.2) _).left
    have h := congrArg (fun k => k.app x.val.2) gear.snd_left.symm
    apply Path.ext
    intro j
    rw [Path.left_v,Path.left_v,transport_v,transport_v]
    exact carry_congr rfl (congrArg (·.v j) h) _ _
  have right : f ≫ chain.right .. ≫ chain.right .. = g ≫ chain.right .. ≫ chain.right .. := by
    refine Space.hom_ext fun _ x => ?_
    change (transport x.val.1 ((gear.fst ..).app x.val.2) _).right.right =
      (transport x.val.1 ((gear.snd ..).app x.val.2) _).right.right
    have h := congrArg (fun k => k.app x.val.2) gear.snd_right.symm
    apply Path.ext
    intro j
    simp only [Path.right_v,transport_v]
    exact carry_congr rfl (congrArg (·.v j) h) _ _
  obtain ⟨Q,h⟩ := restrict P i (gear.lift left right)
    (pair.hom_ext rfl (gear.lift_snd ..))
  exact ⟨Q,h.trans (pair.equivariant_fst ..),h.trans (pair.equivariant_snd ..)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Railway
