module

public import OAI.NumberTheory.Langlands.LatticeModifications.AuthPositive.Passive
import OAI.NumberTheory.Langlands.LatticeModifications.AuthPositive.LiftSplit
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Applause
import OAI.NumberTheory.Langlands.LatticeModifications.Ops
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Recognize

/-!
# Comparing passive cells to active lifts
-/

public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.AuthPositive

open Pair
open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {x : Hall S} {y : Hall S} {M : Type} [GeneralizedBooleanAlgebra M]
  {d : Deal x y M} {bank : Bank S}

private theorem natural {i i'} (m : Move x i i') {a T} (f : Mor (x.w a) T) :
    (x.atom i).output f ≫ₐ m.changeView.app _ =
    x.real.map (m.wire ▷ₐ a) ≫ₐ (x.atom i').output f := by
  unfold Atom.output
  rw [Mor.seq_assoc, m.changeView.natural, ← Mor.seq_assoc, m.onW, Mor.seq_assoc]

variable (hd : d.Good bank)
include hd

theorem pencil : Pencil d where
  preserves {i i'} j Ω m := by
    obtain ⟨u,h⟩ := hd.lifts j Ω
    have := hd.left_complete
    have ker (k) :=
      (h.assembly k).ker_eq ⟨by simp [hd.bot], fun _ _ => by
        rw [hd.sup, hd.left.scale.exact.sub_inf]⟩ le_rfl
    rw [Mor.push_le_iff, ← hd.left.scale.faithful_one.sub_le_sub,
      hd.left.scale.exact.sub_pull, ← ker, ← ker,
      ← Mor.ker_seq, ← natural]
    exact Mor.ker_le_seq ..

variable {r : Atlas d}

/-- The offers identify with passive contact arrows on every measurement;
no need to change offers. -/
@[expose] def Offered (u : Lifts r) : Prop :=
  ∀ j Ω, d.Offered Ω (u.offer j Ω)

omit hd in
private theorem compare {C : Ac} [Abel C] [Measured C] [LengthComplete C] {Ω : M}
    {V X Y : C} {K : M → Sb V} {μ : M → ℝ}
    {b : M → Mor V X} {g : M → Mor V Y}
    (h : Assembly Ω K μ b) (h' : Assembly Ω K μ g) :
    ∃ e : IsoA X Y, ∀ a, b a ≫ₐ e.hom = g a := by
  have p := h.extend h'.toContrib
  have q := h'.extend h.toContrib
  refine ⟨⟨Mor.extendFamily b g, Mor.extendFamily g b, ?_, ?_⟩,p⟩
  · exact h.ext fun _ => by rw [← Mor.seq_assoc, p, q, Mor.seq_aid]
  · exact h'.ext fun _ => by rw [← Mor.seq_assoc, q, p, Mor.seq_aid]

variable {u : Lifts r} (h : Offered u)

include h

omit hd in
private theorem gen (j Ω i) : Generates
    (fun a => (x.view i).map ((u.offer j Ω).arrow a)) :=
  Generates.of_pre (f := ((x.atom i).run (y.wire j)).hom)
    ((h j Ω).assembly i).generates

private theorem splitting [LiftAPI] (g : Booth x) (good : g.Good)
    (dc : g.price.DirectComplete) (j) :
    Splits (fun Ω => (u.offer j Ω).arrow) := by
  have := hd.left_complete
  have := good.projects.ok.finite
  exact liftSplit good.projects.good (LiftAPI.oneGrid dc good.projects)
    (fun i => (hd.left.atom _).pos _) (fun Ω i => (h j Ω).pos _)
    (fun Ω i => gen h j Ω _) fun i =>
      Splits.of_pre (splits (fun Ω => (h j Ω).assembly _))
        ((x.atom _).run (y.wire j)).hom_epic

private theorem descend [LiftAPI] (g : Booth x) (good : g.Good)
    (dc : g.price.DirectComplete)
    (j Ω T) (pos : ∀ i, (x.atom i).Pos T)
    (b : M → Mor (x.w (y.wire j)) T)
    (onView : ∀ i, ∃ t, ∀ a,
      (x.atom i).output ((u.offer j Ω).arrow a) ≫ₐ t = (x.atom i).output (b a)) :
    ∃! v, ∀ a, (u.offer j Ω).arrow a ≫ₐ v = b a := by
  have := hd.left_complete
  have := good.projects.ok.finite
  refine lift good.projects.good (LiftAPI.oneGrid dc good.projects)
    _ _ (fun i => (hd.left.atom _).pos _) (fun i => (h j Ω).pos _) (fun i => pos _)
    (fun i => gen h j Ω _) (fun k => ?_)
  obtain ⟨t,e⟩ := onView (g.idx k)
  exact ⟨t,fun a => ((x.atom (g.idx k)).run _).hom_epic.cancel.mp
    ((Mor.seq_assoc ..).symm.trans (e a))⟩

omit h

/-- In fact, **any** offered lifts display this passive atlas. -/
theorem active_any [LengthComplete S] (ok : Assembles r)
    (offer : ∀ j (_ : M), d.OfferAt j)
    (ho : ∀ j Ω, d.Offered Ω (offer j Ω)) :
    ∃ u : Lifts r, u.offer = offer ∧ Shows u := by
  have := hd.left_complete
  have cp i j Ω := carry_assembly (ok i j Ω) hd.left.scale
  choose disp hs using fun i j Ω => compare (cp i j Ω) ((ho j Ω).assembly i)
  let u : Lifts r := ⟨offer,disp⟩
  have h : Offered u := ho
  refine ⟨u,rfl,fun i => (hd.left.atom i).pos,
    fun i j Ω => (ho j Ω).pos i, hs,
    fun i j Ω => ((ho j Ω).assembly i).generates,
    ?_, splitting hd h, descend hd h⟩
  intro i i' j Ω m t e
  change x.real.map t ≫ₐ (disp _ _ _).hom = (disp _ _ _).hom ≫ₐ _
  exact (cp i j Ω).ext fun a => by
    rw [← Mor.seq_assoc, ← AF.map_seq, e, AF.map_seq, Mor.seq_assoc, hs,
      ← Mor.seq_assoc _ (disp _ _ _).hom, hs, natural]

theorem active [LengthComplete S] (ok : Assembles r) :
    ∃ u : Lifts r, Offered u ∧ Shows u := by
  choose offer ho using hd.lifts
  obtain ⟨u,e,h⟩ := active_any hd ok offer ho
  exact ⟨u, fun j Ω => e ▸ ho j Ω, h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.AuthPositive
