module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Freight
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Compact

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.WT

open AG Space Lab _root_.CategoryTheory Filter
open Ordnance

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
  {σ τ : Type} [Finite σ] [Finite τ]
  {d : Dial S σ} {b : B.ChartBook τ} {f : Chord A σ B τ}
  [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  [ReelBase R] [ReelLegend R]
  {i : R.I} {j : ℕ} {e : (S.profile i).Aux → ℕ}
  [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]

lemma Compact.stable_inject (h : Compact A d i j e)
    {a} (x : Input S i a) (w) :
    measure A d i j e (MarkCH.inject A.D.stepRep x w) ∈ (A.alcove d).stable := by
  obtain ⟨p⟩ := h.plans x
  obtain ⟨P,c,rfl,v⟩ := h.menus p w
  obtain ⟨s,es⟩ : ∃ s : (A.alcove d).Spot → ℂ,
      measure A d i j e (MarkCH.inject A.D.stepRep x (P.step c)) = s :=
    ⟨_,(Quotient.out_eq _).symm⟩
  rw [es]
  change (Freight.localRoute (A.alcove d)).Carries s s
  apply Freight.Settles.carries
  have g := h.reads p v c es
  filter_upwards [g,h.cooks p v] with X hX kX
  filter_upwards [g] with X' hX' y y' i hi m
  obtain ⟨k⟩ := kX y
  erw [hX k,hX' (fun t => (k t).lift i hi)]
  unfold Offer.plate
  refine Finset.sum_congr rfl fun t _ => ?_
  dsimp only
  erw [Dock.load_lift]
  rfl

section
variable [ChowPointAPI R.k] [ProperCancel (Space R.k)]

lemma Compact.stable (h : Compact A d i j e) (z) :
    measure A d i j e z ∈ (A.alcove d).stable := by
  have g : (A.alcove d).stable.mkQ ∘ₗ measure A d i j e = 0 :=
    MarkCH.inject_ext _ fun _ x w => (Submodule.Quotient.mk_eq_zero _).mpr
      (h.stable_inject x w)
  exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun g z)

end

def shipped (p : Freight (A.alcove d) b f) (i : R.I) (j : ℕ) (e : (S.profile i).Aux → ℕ) :
    MarkCH A.D.stepRep (S.profile i).word →ₗ[ℂ] b.Prices :=
  Classical.epsilon (fun F => ∀ z, p.Carries (measure A d i j e z) (F z))

variable [ChowPointAPI R.k] [ProperCancel (Space R.k)]

theorem Compact.shipped (h : Compact A d i j e)
    (sa : (A.alcove d).Scaffold)
    {p : Freight (A.alcove d) b f} (pg : p.Good) (z) :
    p.Carries (measure A d i j e z) (WT.shipped p i j e z) := by
  unfold WT.shipped
  refine Classical.epsilon_spec (p := fun F : _ →ₗ[ℂ] _ => ∀ t, p.Carries (measure A d i j e t) (F t)) ?_ z
  obtain ⟨F,g⟩ := pg.linear sa
  exact ⟨F.comp ((measure ..).codRestrict _ h.stable), fun z => g ⟨_,h.stable z⟩⟩


variable (h : Compact A d i j e)
    (sa : (A.alcove d).Scaffold)
    {p : Freight (A.alcove d) b f} (pg : p.Good)
    {a : ℕ} {x : Input S i a} (u : Plan A d i j e x)
    {P K v} (m : u.offer.Menu P K v)
include h sa pg m

theorem Compact.ship (c) {r : b.Spot → ℂ}
    (hr : WT.shipped p i j e (MarkCH.inject A.D.stepRep x (P.step c)) = r) :
    ∀ᶠ X : A.Rig in atTop, ∀ᶠ Y : B.Rig in atTop,
    ∀ {k : (A.alcove d).shelf.Active X} {l : b.shelf.Active Y}
      (a : u.offer.House P K v (A.alcove d) k)
      (n : Freighter f k l) (_ : p.ships n) (M : Meter (b.q Y)),
      r ⟨Y,l,M⟩ = Offer.plate a c (M.eval ∘ n.hom.script) := by
  obtain ⟨s,t,g,es,et⟩ := h.shipped sa pg (MarkCH.inject A.D.stepRep x (P.step c))
  filter_upwards [g,h.reads u m c es] with X g read
  filter_upwards [g,(ChartBook.in_season _).mp (Germ.coe_eq.mp (hr.symm.trans et))]
    with Y g eq k l a n hn M
  exact (eq l M).trans ((g n hn M).trans (read a _))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT
