module

public import OAI.NumberTheory.Langlands.GM.RootDescent
public import OAI.NumberTheory.Langlands.GM.Rational
import OAI.NumberTheory.Langlands.GM.RootInstall
import OAI.NumberTheory.Langlands.GM.WordCoeff
import OAI.NumberTheory.Langlands.GM.RationalPoints
import OAI.NumberTheory.Langlands.GM.Class
import OAI.NumberTheory.Langlands.GM.Transverse
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Proof of RationalAPI over ℂ
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM

open LAG

variable [CompactAPI] {n : Type} [Fintype n] [DecidableEq n]
  {G : Subgroup (Gl n ℂ)}

private theorem splits (api : RootDescent) {B : Subfield ℂ}
    (p : Placed G) (r : Royal G) (b : NF B) (s : Stable B G) :
    ∃ E, NF E ∧ Splits E G := by
  obtain ⟨E,h,le,m,f⟩ := api p r b s
  exact ⟨E,h,s.mono le,m _,fun le x gen ss char => by
    obtain ⟨y,hy,he⟩ := f _ le x gen char
    exact p.conj_over ss gen hy he⟩

private theorem good_position (api : RootDescent)
    (p : Placed G) (r : Royal G) (c : AlgebraicCut G) :
    ∃ B, NF B ∧ Rational B G := by
  obtain ⟨B,b,s⟩ := c.stable
  obtain ⟨D,d,le,h⟩ := s.representatives b p.closed
  refine exists_rational (fun J hj hi => ?_) (transverse p c (fun _ t => t.component.uexp_mem))
  exact splits api (p.mono hj hi) (r.mono hj hi) d ((s.mono le).between h hj hi)

theorem rational_complex (api : RootDescent) : RationalAPI ℂ := by
  intro m _ _ G hc hs
  obtain ⟨x,p⟩ := exists_placed hc hs
  obtain ⟨y,uy,ry⟩ := p.install
  have py := p.changeGrp uy
  obtain ⟨_,_,_,s,cut⟩ := py.hasCut
  obtain ⟨z,pz,rz,c⟩ := align_royal py ry s.regular_act cut
  obtain ⟨B,b,h⟩ := good_position api pz rz c
  rw [changeGrp_changeGrp,changeGrp_changeGrp] at h
  exact ⟨_,B,b,h⟩

end OAI.NumberTheory.Langlands.GM
