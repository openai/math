module

public import OAI.NumberTheory.Langlands.Law.Comparison
public import OAI.NumberTheory.Langlands.Law.Main
public import OAI.NumberTheory.Langlands.Transverse.Balance
import OAI.NumberTheory.Langlands.Law.Tableau.TableauLimit
import OAI.NumberTheory.Langlands.Mixing
import OAI.NumberTheory.Langlands.UFrame.BatteryStep
import OAI.NumberTheory.Langlands.UFrame.BatteryLift
import OAI.NumberTheory.Langlands.AF.Refit

/-! # Attainment via mixing, comparison, and stable completion -/

namespace OAI.NumberTheory.Langlands.Law

open scoped Ac
open Filter

section
variable [Serre.Available.{0}] {I : Type} {U : UFrame I}
  {C A : Ac.{0}} [Countable C]
  [Abel A] [Measured A] [Tensor A] [TensorMeasured A] [AllLengths A]

local notation "B" => Step U A

/-- Descended strict representatives with vertex masses independent
of coordinate, possibly at the expense of amplification. -/
theorem Descends.tableau [Countable (Panel.Arr C)]
    (ha : BatteryRich A) (hb : BatteryRich B)
    {L : TLaw C A} {F : AF C B} (h : Descends L F) :
    ∃ p : Tableau U C A, Descends L p.top ∧
      ∀ X i j, len A ((p.top X).rep i) = len A ((p.top X).rep j) := by
  -- Match each vertex with an old object.
  choose x hx using fun X => AllLengths.exists_len (C := A) _ ((len B).nonneg (F X))
  let y X := U.rankedDiag A (x X)
  have ey X : len B (F X) = len B (y X) :=
    ((U.rankedDiag_scales A).len_eq (x X) |>.trans (hx X)).symm
  have := hb.sequences.countable
  let request W := ∀ X, Nonempty (IsoA (F X ⊗ₒ W) (y X ⊗ₒ W))
  have hr : ∀ᶠ W in batteryFilter (len B), request W :=
    eventually_countable_forall.mpr fun X => hb.eventually_iso (ey X)
  obtain ⟨V,v,r⟩ := (batteryFilter.mem_iff (len_tUnit B) len_tObj).mp hr
  obtain ⟨W,w,t⟩ := UFrame.exists_cell_battery v
  let z X := y X ⊗ₒ W
  let G := (Law.amp F W).refit z (fun X => (r W t w.mass X).some)
  have d : Descends L G := Descends.iso (h.amp w.mass) ((Law.amp F W).refitIso _ _)
  -- Lift the arrows.
  obtain ⟨M,m,k⟩ := UFrame.battery_map (fun _ => ha)
    (fun f : Panel.Arr C => G.map f.2.2)
  choose g hg using k
  refine ⟨⟨Law.amp G M, fun f => g ⟨_,_,f⟩,fun f => hg ⟨_,_,f⟩⟩,
    d.amp m.mass, fun X i j => ?_⟩
  change len A ((x X ⊗ₒ W.rep i) ⊗ₒ M.rep i) = len A ((x X ⊗ₒ W.rep j) ⊗ₒ M.rep j)
  rw [len_tObj,len_tObj,len_tObj,len_tObj,w i,w j,m i,m j]


variable [QLinear A] [ComparisonAPI]

theorem near_of_own_eq {F G : AF C A} (hs : HasSeed A) (ha : BatteryRich A)
    (h : own F = own G) (s) {ε : ℝ} (hp : 0 < ε) :
    (Panel.of F).Near (Panel.of G) s ε := by
  obtain ⟨I,U,k⟩ := ComparisonAPI.compare hs h
  have m X : len A (F X) = len A (G X) := by rw [← own_mass,← own_mass,h]
  obtain ⟨_,n⟩ := ((Tableau.diag U F).near (Tableau.diag U G)
    ha (fun X _ => m X) k s hp).exists
  exact n


variable [LengthComplete A] [LadderAPI] [Transverse.ApproxAPI]

theorem attain [Countable (Panel.Arr C)]
    (hs : HasSeed A) (ha : BatteryRich A) {L : TLaw C A}
    (h : Realizable L) :
    ∃ F : AF C A, own F = L := by
  obtain ⟨I,U,F,ci,g⟩ := h.descends hs
  obtain ⟨p,d,m⟩ := g.tableau ha (U.ranked_batteryRich _)
  obtain ⟨J,V,r,k⟩ := Descends.compare hs
    (d.reindex (U.prodFst U)) (d.reindex (U.prodSnd U))
  rw [← d.observe]
  exact p.realize_of_pair ha m r k

end

public theorem proveAttain [Serre.Available.{0}] [ComparisonAPI] [LadderAPI] [Transverse.ApproxAPI] :
    AttainAPI where
  attains hs ha := {
    realize := attain hs ha
    approx_iso h s _ hp := by
      obtain ⟨D,d,e,v⟩ := (near_of_own_eq hs ha h s hp).exists_battery
      exact ⟨D,e,d,v⟩
  }

end OAI.NumberTheory.Langlands.Law
