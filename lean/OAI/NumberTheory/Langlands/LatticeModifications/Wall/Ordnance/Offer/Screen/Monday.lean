module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dinner
public import OAI.NumberTheory.Langlands.LatticeModifications.ScaleScreen

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.Filter _root_.Topology Lab Euler
open scoped CoeffNorm
open Film Wall Wall.Ordnance

variable {R : Roster} {S : Wall.Shape R} {A : Ordnance S}
    {σ : Type} [Finite σ] {b : A.ChartBook σ}
open Plaques

variable {F : Matinee b} {w : A.Offer σ}

namespace Wall.Ordnance.Offer

lemma Screen.estimate (p : w.Screen F) (C : Canvas A.D)
    (e : AfterFine A.D w.CanTest) (g : b.Scaffold)
    {t r K} (rate : w.Rate b t r K)
    {z x l m a} (box : Box (orthant σ) 1 r z x l m a)
    (y) :
    ‖runeAt x l (p.image C y)‖ ≤ K * (rateCap t l.length F.dim r m a * F.mass z) * ‖y‖ := by
  refine C.by_menu e _ (isClosed_le (p.continuous_rune ..).norm
    (continuous_const.mul continuous_norm)) ?_ y
  intro P k c
  have := g.ample
  obtain ⟨X,h,s,r⟩ := (g.active.and ((k.serves p.valid g).and (rate k))).exists
  obtain ⟨s⟩ := s h
  have v := r s (p.ok.meter h x l) _ (p.ok.cap h box t) c
  change ‖runeAt x l (p.image C (C.inc (A.D.plaques.launch (P.step c))))‖ ≤
    _ * ‖P.step c‖
  erw [p.shows C k s c,plate,map_sum]
  simp_rw [map_smul]
  exact v

end Wall.Ordnance.Offer
end OAI.NumberTheory.Langlands.LatticeModifications
