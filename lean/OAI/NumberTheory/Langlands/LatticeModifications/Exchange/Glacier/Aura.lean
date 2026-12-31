module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier.Maker
public import OAI.NumberTheory.Langlands.LatticeModifications.Shiny

/-!
# Certificates of a normal reading
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier

open Supply PIT Emission _root_.CategoryTheory DG
open scoped Ac

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  (t : XP.Narrow x) (U : UFrame I) (F : Face) (a : ℚ) (m : T.Records) (c : Seal.Mode)


open MvPolynomial Lab Euler

structure Earns (r : ℕ) (v : ℝ) (χ : (x.venue U c F m).C.Obj → ℂ)
    (s : MvPolynomial (Option F) ℂ) : Prop where
  normal : NormalSymbol none (XP.duo 0 1) r (-(v : ℂ)) s
  credit : ∃ k, BP.Credit c (XP.railPath F) (t.gadget U F a m c)
    (some (Regalia.writer s)) k χ
  wage (X) : (χ X).im = 0
  reading (X) : (Regalia.writer s ((t.venue U F a m c).P.χ X)).im = 0

variable [BookLaw]
variable {t U F a m c} {r : ℕ} {v : ℝ} {χ : (x.venue U c F m).C.Obj → ℂ}

theorem Maker.earns (h : Maker t U F a m c r v χ) (pos : r ≠ 0)
    (g : BP.Valid c (XP.railPath F) (t.gadget U F a m c))
    (ray : ∀ (X) (y : Option F → ℚ), (XP.wedge F a).cone.Pos (qr y) →
      (eval (rc (qr y)) ((t.venue U F a m c).P.χ X)).im = 0) :
    ∃ s, Earns t U F a m c r v χ s := by
  obtain ⟨ι,p,u,k,ψ,hp,cash,rfl⟩ := h
  refine ⟨p.entry u v,?_⟩

  have read (X) : (Regalia.writer (p.entry u v) ((t.venue U F a m c).P.χ X)).im = 0 := by
    rw [Regalia.writer_apply,p.eval_entry,Complex.real_smul,Complex.mul_im,
      p.correction_real_pos _ _ _ (ray X)]
    simp
  have pay : BP.Credit c (XP.railPath F) (t.gadget U F a m c)
      (some (Regalia.writer (p.entry u v))) (‖(v : ℂ)‖ * k) (v • ψ) := by
    rw [show Regalia.writer (p.entry u v) = (v : ℂ) •
        p.correction (fun i => XP.duo (u i) 0) (XP.duo 0 (-1)) from
      LinearMap.ext fun X => by rw [Regalia.writer_apply,p.eval_entry]; rfl]
    exact cash.smul g (v : ℂ)
  exact ⟨p.normal_entry u hp pos v, ⟨_, pay⟩, pay.real g read, read⟩

theorem Maker.credited (h : Maker t U F a m c r v χ)
    (g : BP.Valid c (XP.railPath F) (t.gadget U F a m c)) :
    ∃ w k, BP.Credit c (XP.railPath F) (t.gadget U F a m c) (some w) k χ := by
  obtain ⟨_,_,_,_,_,_,cash,rfl⟩ := h
  exact ⟨_,_,cash.smul g (v : ℂ)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier
