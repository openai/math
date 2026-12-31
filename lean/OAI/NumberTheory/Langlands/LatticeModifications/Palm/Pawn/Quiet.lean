module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn.Fits.West
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneTender

/-!
# Square commutation when staggering a shadow
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn

open _root_.CategoryTheory DG Lab Keel PIT

-- Speeds up defeq of projected categories.
set_option backward.isDefEq.lazyProjDelta false

private lemma quiet_iso {G H : Graph} {C : Type} [Category.{0} C]
    {x y : (G.box H).Rep C} (e : x ≅ y) (h : x.Quiet) : y.Quiet := by
  intro i j z w a b
  rw [← cancel_epi (e.hom.app (i,z)), ← e.hom.naturality_assoc, ← e.hom.naturality_assoc,
    ← e.hom.naturality, ← e.hom.naturality, ← Category.assoc, h a b, Category.assoc]

variable [CastLaw] [CanvasLaw]

private lemma on_shadow {I D ι : Type} [AddCommGroup D] {M : Machine I}
    {B : Playbill M D ι} {L : Lab ι} {n} (p : B.Production L n)
    {ε : ℚ} (h : 0 ≤ ε) (v : ℚ →+ D) (a : ∀ y, 0 ≤ y → B.edict.head.eff (v y)) :
    ((B.studio.shadow B.reader.heart.mint).pre (march _ _ h v a)).Quiet := by
  obtain ⟨i⟩ := (p.valid.look .finite B.reader.heart.master.toGood).gen
  refine quiet_iso (Graph.Rep.isoPre i _) ?_
  refine Graph.Rep.Quiet.post (march_quiet _ (p.quiet .finite) ?_ h v a) (B.studio.look ..).h
  intro _ _ _ _ _ _ _ _ _
  apply p.map_square
  rfl

open Supply Emission XP

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
  {b : x.Buttons} {n : ℕ → ℕ} {P : Pawn x U F m p}

theorem Fits.quiet [Serre.Available.{0}] [Teller.DepositLaw]
    (h : P.Fits b n) (φ : P.Feasible) (j) : (h.fan φ j).Quiet :=
  on_shadow (h.fits j).served.polished.toProduction (h.nonneg j) (P.ρ j)
    (fun _ => (h.aim j).eff)

end OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn
