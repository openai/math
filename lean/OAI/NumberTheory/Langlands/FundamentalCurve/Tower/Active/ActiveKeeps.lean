module

import OAI.NumberTheory.Langlands.SatArrow
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.PairCut
public import OAI.NumberTheory.Langlands.KeepsOpt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.KeepsInterval
import OAI.NumberTheory.Langlands.WireSys.AttainedSub
import OAI.NumberTheory.Langlands.WireSys.Sub.ApproxLeft

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active
open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    {J : Type} [Finite J] {y : J} [ActiveAPI] (e : T.Active y) [e.Valid]

theorem keeps_cut (X : B.R.N) :
    (e.F.bundle X).KeepsOpt (Set.range (e.cut (X := X))) :=
  e.regular.keepsOpt X

theorem keeps_cut₂ (X Y : B.R.N) :
    ((e.F.bundle X).tensor (e.F.bundle Y)).KeepsOpt (Set.range (e.cut₂ (X := X) (Y := Y))) := by
  let A := (e.F.bundle X).tensor (e.F.bundle Y)
  let D := e.F.bundle (X ⊗ₒ Y)
  have he : Set.range (e.cut₂ (X := X) (Y := Y)) =
      (e.mul X Y).hom.push ⁻¹' Set.range e.cut := by
    ext z
    constructor
    · rintro ⟨p, rfl⟩; exact ⟨p, (e.mul_push_cut₂ p).symm⟩
    · rintro ⟨p, hp⟩
      exact ⟨p, (e.mul X Y).hom_monic.push_injective ((e.mul_push_cut₂ p).trans hp)⟩
  rw [he, e.mul_hom]
  have : e.base.R.Coherent := e.regular.coherent
  exact (e.keeps_cut _).push (A := A) (B := D)
    (e.R.obj.map_isIso (e.F.mul X Y).hom_isIso).satMono
    (by rw [← e.mul_hom, (e.mul X Y).hom_epic.range]; exact (e.keeps_cut _).top)

omit [e.Valid] in
theorem closed_cut {Y : B.R.N} (x : (e.F.bundle Y).Cut)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (X : B.R.N) (p : (T.prod J).pred (X ⊗ₒ Y)),
      0 < (e.F.bundle X).rank ∧
      dist ((tLeft (e.F.bundle X).gen).sub x) (e.cut₂ p) < ε * (e.F.bundle X).rank) :
    x ∈ Set.range e.cut := by
  apply e.emb.attainClosed_range (X := Y) (x := x)
  apply WireSys.Sub.approx_of_left
  intro ε hε
  obtain ⟨X,p,hx,hd⟩ := h ε hε
  have hm : (e.R.wireOver e.F).mass X = (e.F.bundle X).rank := Sb.rk_top _
  have hl : (e.R.wireOver e.F).ten.lcyl X x =
      (e.mul X Y).hom.push ((tLeft (e.F.bundle X).gen).sub x) := by
    rw [← TensorPP.ofCategory_lcyl]
    exact e.R.wireSys.pull_lcyl ..
  refine ⟨X, e.cut p, by rwa [hm], ⟨p,rfl⟩, ?_⟩
  rw [hm, hl, ← e.mul_push_cut₂]
  exact lt_of_le_of_lt (Mor.dist_push_le ..) hd

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active
