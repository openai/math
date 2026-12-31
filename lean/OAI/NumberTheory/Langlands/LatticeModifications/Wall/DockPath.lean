module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MerStage
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FairScore
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Dock.DockCons

/-!
# Evaluating a path to the dock
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AlgebraicGeometry.Langlands

open _root_.OAI.NumberTheory.Langlands.Witt Filter
open scoped Witt.Bounded.SupNorm

variable {n : ℕ} {E : Type} {G : Roster} {F : FieldOver G.toGround}
  {D : CFF.FunctionField G.k} {T U : Finset D.Places}
  {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
  (Γ : CFF.Frame F.K U A) (h : T ⊆ U)

local notation "L" => Laurent G.p (D.reg T)
local notation "K" => Laurent G.p D.Generic
local notation "O" => WittVector G.p D.Generic
local notation "B" => Witt.Bounded G.p (Osc.B (F.perf A))
local notation "M" => Osc.MF (F.perf A)
local notation "P" => Osc.WB (F.perf A)
local notation "gen" => Gauge.map (Laurent.map (AlgHom.toRingHom (Subalgebra.val (D.reg T))))


namespace Staging

open Dock Weather

variable (F)

def Supplies (X : Coset n E O K) (N : ℕ) (T : Finset D.Places) (c : ℝ) : Prop :=
  ∀ {U} (h : T ⊆ U)
    {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
    (Γ : CFF.Frame F.K U A) {r}, 0 ≤ r → LegsBound Γ T r →
    ∀ {x y}, At Γ h x y → Coset.mk O (Gauge.map (Laurent.map (D.reg T).val.toRingHom) x) = X →
      Ready (Coset.mk (F.perf A).WB y) (c*r) N

lemma supplies_hop [Fintype E] {X : Coset n E O K} {N}
    (hh : Coset.Hop (Laurent.pu G.p D.Generic) (Coset.mk O 1) X N) (w : D.Places) :
    ∀ᶠ T : Finset D.Places in boundaries w, ∀ᶠ c in atTop, Supplies F X N T c := by
  induction hh with
  | refl =>
    refine .of_forall fun T => ?_
    filter_upwards [eventually_ge_atTop 0] with c hc
    intro _ h A _ _ _ _ _ _ Γ _ hr _ _ _ hx he
    rw [hx.lat (one Γ h) (by rw [he,map_one])]
    exact ready_one _ (mul_nonneg hc hr)
  | @tail X Y m _ s edge ih =>
    set t := s.rev
    filter_upwards [ih,eventually_edge edge.rev w] with T ih hx
    obtain ⟨x,hx,hY,hX⟩ := hx
    filter_upwards [eventually_ge_atTop 0,ih,Gauge.eventually_charge hx.1.fair_temper]
      with c hc ih hp

    intro _ h A _ _ _ _ _ _ Γ r hr hb x' y' ha he
    obtain ⟨a,ea,pa⟩ := hp.eval hc Γ h hr hb
    let y := Gauge.map MF.ofBounded a
    have hy : At Γ h x y := ⟨a,ea,rfl⟩
    rw [ha.lat hy (he.trans hY.symm)]
    refine Ready.cons (ih h Γ hr hb (hy.mul (diag t)) ?_) (hy.balanced hx.2) ?_
    · rw [map_mul, t.map_diag]
      convert hX using 4
      apply Units.ext
      exact map_natCast (Laurent.map (p := G.p) (D.reg T).val.toRingHom) _
    · rw [mul_comm]
      exact pa.map _ (fun _ => (MF.norm_ofBounded _).le)

end Staging
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
