module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Compact
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Encore

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

/-!
# Continuous weights

Testing calibrated prices in an asymptotic regime, with the rate
caps. Extension of the measurement.
-/

namespace Wall.WT
open Ordnance Ordnance.ChartBook AG Space Lab _root_.Filter

variable {R : Roster} {S : Shape R} {A : Ordnance S} {σ : Type} [Finite σ]
  [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  [ReelBase R] [ReelLegend R] [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
  {d : Dial S σ} {i : R.I} {j : ℕ} {e : (S.profile i).Aux → ℕ}
  {a : ℕ} {x : Input S i a}

variable {u : Ultrafilter (A.alcove d).Spot}

namespace Compact
variable (c : Compact A d i j e) (l : Closing j u) (C : Canvas A.D)

/-- An ultralimit price test on measurements. -/
def Watches (_c : Compact A d i j e) (u : Ultrafilter (A.alcove d).Spot) (C : Canvas A.D) (x : Input S i a) (f : C.space → ℂ) :=
  ∀ z, Now u (measure A d i j e (MarkCH.inject A.D.stepRep x z)) (f (C.embark z))



include c l

private theorem extends_at (p : Plan A d i j e x) {t r K}
    (jt : t.j = j) (hr : 0 < r) (rate : p.offer.Rate (A.alcove d) t r K) :
    ∃ f : C.space →L[ℂ] ℂ, c.Watches u C x f ∧ FitsEnd (C:=C) u f t r K := by
  obtain ⟨_,bound⟩ := l.bounded t jt r hr
  apply finale l.high bound C ((measure A d i j e).comp (MarkCH.inject _ x))
  intro z f hf
  obtain ⟨P,w,rfl,m⟩ := c.menus p z
  have high := ChartBook.high (b:=A.alcove d)
  filter_upwards [high.eventually (rate m), high.eventually (c.cooks p m),
    high.eventually (c.reads p m w hf)] with s b a h
  obtain ⟨Z,active,y⟩ := s
  obtain ⟨a⟩ := a active
  intro B cap
  rw [h a y]
  exact b a y B cap w

private theorem lifts (x : Input S i a) : ∃ f : C.space →L[ℂ] ℂ, c.Watches u C x f := by
  obtain ⟨p⟩ := c.plans x
  obtain ⟨_,_,_,jt,r,_,rate⟩ := c.rate p
  exact (extends_at c l C p jt r rate).imp fun _ => And.left

private theorem coherent [ChowPointAPI R.k] [ProperCancel (Space R.k)] :
    ∃ f : MarkCH C.rep (S.profile i).word →ₗ[ℂ] ℂ,
      ∀ {a : ℕ} (x : Input S i a), c.Watches u C x (fun v => f (MarkCH.inject C.rep x v)) ∧
        Continuous (fun v => f (MarkCH.inject C.rep x v)) := by
  choose g watches using (fun (a : ℕ) (x : Input S i a) => c.lifts l C x)
  have add a x y : g a (x+y) = g a x + g a y :=
    DFunLike.coe_injective (C.embark_dense.equalizer (g _ _).continuous
      ((g a x) + (g a y)).continuous (funext fun z => (watches _ _ z).unique (by
        rw [map_add, LinearMap.add_apply, map_add]
        exact (watches _ _ z).add l.high (watches _ _ z))))
  have zero a : g a 0 = 0 := by simpa using (add a 0 0).symm
  let G : MarkCH.Family C.rep (S.profile i).word ℂ := {
    app a := {
      toFun := fun x => (g a x).toLinearMap
      map_zero' := by rw [zero]; rfl
      map_add' := by intros; rw [add]; rfl }
    expand h x := by
      apply LinearMap.ext
      intro v
      refine C.embark_dense.induction_on v ?_ ?_
      · apply isClosed_eq (g _ _).continuous (g _ _).continuous
      intro z
      exact (watches _ _ z).unique (by rw [MarkCH.inject_expand]; exact watches _ x z)
    translate {_ _ k} h x v := by
      refine C.embark_dense.induction_on v ?_ ?_
      · exact isClosed_eq ((g _ _).continuous.comp (C.use k).continuous) (g _ _).continuous
      intro z
      exact (watches _ _ (A.D.stepRep k z)).unique (by
        rw [MarkCH.inject_translate]; exact watches _ x z) }
  exact ⟨G.lift, fun x => by simp only [G.lift_inject]; exact ⟨watches _ x,(g _ x).continuous⟩⟩

/-- Continuous-weight measurement on all order-j bounded price tests.
This gives the finite-family completion interpretation (all prices here,
as in estimates, are on sufficiently refined rigs). The rate test itself
can refer to the tag particular to the ingredient. -/
theorem completion [ChowPointAPI R.k] [ProperCancel (Space R.k)] :
    ∃ f : MarkCH C.rep (S.profile i).word →ₗ[ℂ] ℂ,
      ∀ {a : ℕ} (x : Input S i a),
        let g := fun v => f (MarkCH.inject C.rep x v)
        c.Watches u C x g ∧ Continuous g ∧
        ∀ (p : Plan A d i j e x) {t : RateTag} {r K}, t.j = j → 0 < r →
          p.offer.Rate (A.alcove d) t r K → FitsEnd (C:=C) u g t r K := by
  obtain ⟨f,h⟩ := c.coherent l C
  refine ⟨f,fun x => ⟨(h x).1,(h x).2,?_⟩⟩
  intro p _ _ _ t r rate
  obtain ⟨g,k,b⟩ := extends_at c l C p t r rate
  rwa [C.embark_dense.equalizer (h x).2 g.continuous (funext fun z => ((h x).1 z).unique (k z))]

end Compact
end Wall.WT
end OAI.NumberTheory.Langlands.LatticeModifications
