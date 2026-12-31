module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Landing
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Separate

/-!
Crossing one edge in the graded mixed lattice. `D` here will arise
by grading the sum of G,H before passing to grades. It need not be
the sum of the grades.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
open Entangle
open scoped Matrix.Norms.Elementwise
variable {L : Type} [CompleteLattice L] [Ranked L]
variable {c : Chart L (Fin 2)} {U : Test₂}

private lemma sandwich {T G D W N M : L}
    (gt : G ≤ D) (tt : T ≤ D)
    (gw : G ≤ W) (meet : T ⊓ W = N)
    (dim : rk D = rk T + rk G - rk N)
    (size : rk M = rk T + rk W - rk N)
    (tm : T ≤ M) (wm : W ≤ M)
    (rg : c.reg G) (rt : c.reg T) (rw : c.reg W)
    (eqn : ∀ U ∈ tests (Fin 2), c.d U M = c.d U T + c.d U W - c.d U N) :
    D ≤ M ∧ ∀ U ∈ tests (Fin 2), c.d U D = c.d U T + c.d U G - c.d U N := by
  have mn : T ⊓ G ≤ N := meet ▸ inf_le_inf_left _ gw
  have td : T ⊔ G = D := eq_of_le_of_rk_ge (sup_le tt gt) (by
    linarith [rk_mono mn,rk_sup_add_rk_inf T G])
  have tn : T ⊓ G = N := eq_of_le_of_rk_ge mn (by
    rw [← td] at dim
    linarith [rk_sup_add_rk_inf T G])
  have rd : c.reg D := td ▸ c.reg_sup rt rg
  have dm : D ≤ M := td ▸ sup_le tm (gw.trans wm)
  refine ⟨dm, fun U hu => ?_⟩
  have dw : D ⊓ W = G := by
    rw [← td,sup_comm T,sup_inf_assoc_of_le _ gw,meet,← tn,sup_eq_left.mpr inf_le_right]
  have dm' : D ⊔ W = M := by
    have d := rk_sup_add_rk_inf D W
    rw [dw] at d
    exact eq_of_le_of_rk_ge (sup_le dm wm) (by linarith)
  have d := bill hu rd rw
  rw [dw,dm',eqn _ hu] at d
  have e := bill hu rt rg
  rw [tn,td] at e
  linarith

open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {h : Ω → Pay}
variable [CutOK L] {X Z R P J T Y G H D : L}

lemma Landing.junction (l : Landing μ h c R P J T Y)
    (sep : Separate c X Z) (rank : rk X = μ.real Set.univ)
    (p : P ≤ Z) (r : R ≤ Z) (pr : Disjoint P R) (rp : c.reg P)
    (g : G ≤ X ⊔ P) (k : H ≤ X ⊔ R)
    (rg : c.reg G) (rh : c.reg H)
    (wg : rk G = rk P) (wh : rk H = rk X + rk J)
    (gd : G ≤ D) (hd : H ≤ D) (td : T ≤ D) (wd : rk D = rk P + rk X + rk J) :
    H ≤ X ⊔ Y ∧ ∀ U ∈ tests (Fin 2),
      c.d U H - c.d U J = c.d U G - c.d U P + ∫ ω, h ω U ∂μ := by
  have y := l.leR.trans r
  have py := sup_le p y
  have t := l.leT.trans py
  let M := X ⊔ (P ⊔ Y)
  have a := sep.shrink p rp
  have b := sep.shrink y l.regY
  have m := sep.shrink py (c.reg_sup rp l.regY)
  have size : rk M = rk X + rk P + rk Y := by
    rw [rank_sep m.disjoint,rank_sep (pr.mono_right l.leR),add_assoc]
  have tm : T ≤ M := l.leT.trans le_sup_right
  obtain ⟨dm,e⟩ := sandwich gd td g (collapse sep.disjoint p t)
    (by rw [wd,l.rkT,wg,l.ker,rank]; ring)
    (by rw [size,l.rkT,rank_sep a.disjoint,l.ker,l.rkY]; ring)
    tm (sup_le_sup_left le_sup_left X) rg l.regT (c.reg_sup sep.left rp) (by
      intro U hu
      rw [m.deg hu,a.deg hu,l.strict,l.sup_deg]
      ring)
  have k' : H ≤ X ⊔ Y := (le_inf (hd.trans dm) k).trans (by
    change (X ⊔ _) ⊓ _ ≤ _
    rw [sup_inf_assoc_of_le _ le_sup_left, collapse sep.disjoint r py, sup_cap pr l.leR])
  have meet : T ⊓ (X ⊔ Y) = J := by
    rw [collapse sep.disjoint y t, ← inf_eq_right.mpr l.leR,
      ← inf_assoc, l.right, inf_eq_left.mpr l.le]
  obtain ⟨-,f⟩ := sandwich hd td k' meet
    (by rw [wd,l.rkT,wh]; ring)
    (by rw [size,l.rkT,rank_sep b.disjoint]; ring)
    tm (sup_le_sup_left le_sup_right X) rh l.regT (c.reg_sup sep.left l.regY) (by
      intro U hu
      rw [m.deg hu,b.deg hu,l.crossing,l.sup_deg]
      ring)
  exact ⟨k',fun U hu => by linarith [e U hu,f U hu,l.strict U,l.crossing U,l.total U]⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
