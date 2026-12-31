module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal.Passage
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal.Shadow
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Freight
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallPlateau
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.RigLeg
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.StraightSquare
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal.Certify

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.Opal

open _root_.CategoryTheory AG Space Ordnance

variable {R : Roster} {S : Shape R} {A B : Ordnance S}
    {σ τ : Type} [Finite σ] [Finite τ] {d : Dial S σ} {w : Dial S τ}
    {f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)}
    {e : ℕ+} {X : (A.usingLabels B.D).Rig} {Y : B.Rig}

namespace Passage

open Lab

variable (p : Passage e X Y) (a : (A.usingLabels B.D).Body)
    (b : B.Body) (inc : d.Includes w f)

lemma run [PlateauAPI R] {c : B.Call}
    (h : (earlier A e c).Available) (k : c.Available) (z) :
    c.run Y (p.fee z) = (earlier A e c).run X z := by
  obtain ⟨y,hy⟩ := (Y.nice.toValid.arrives Y.r k.scale c.p c.d).exists
  have hx := hy.mono p.m p.reads
  rw [p.ram] at hx
  rw [Call.run,Call.run,Model.measure_spec k.scale (Y.nice.toValid.arrives _ k.scale _ _) hy,
    Model.measure_spec h.scale
      (X.nice.toValid.arrives _ h.scale (earlier A e c).p (earlier A e c).d) hx,LinearMap.smul_apply]
  refine Eq.trans (congrArg ((-Real.log ‖c.t‖) • ·)
    (p.eval (c.F.valEnv k.scale) y (hy.touch k.scale).hx (hx.touch h.scale).hx z)) ?_
  exact LinearMap.congr_fun (invariant c.F k.scale h.scale _ (hx.touch h.scale).hx) z

omit [Finite τ] in
include a inc in
lemma width (z) :
    ((B.alcove w).q Y).L (rx f z) = EPicR.pull p.transplant.map
      ((((A.usingLabels B.D).alcove d).q X).L z) := by
  change Y.farm.hrz (w.width (rx f z)) = _
  rw [inc.equals]
  exact (p.m.special.pull_hrz (a.pos X.cell) _).symm

variable [PlateauAPI R] (x : ((A.usingLabels B.D).alcove d).shelf.Active X)
    (y : (B.alcove w).shelf.Active Y)

def leg : Freighter (chord A B e f) x y where
  map := ⟨f,p.fee⟩
  base := rfl
  good := Counter.Map.good_transplant (b.day Y.cell).sees (fun _ => inc.nonneg)
    p.ok rfl (p.width a inc)
  lit _ := inc.lit
  run := by
    rintro c k h j (rfl : c = _)
    exact p.run h j

lemma leg_fee : (p.leg a b inc x y).map.fee = p.fee := rfl

lemma tunnel : (p.leg a b inc x y).map.Tunnel p.transplant.map.roof :=
  Lamp.straight_tunnel
    (P := ((A.usingLabels B.D).alcove d).q X) (Q := (B.alcove w).q Y)
    (t := p.transplant) inc.nonneg p.ok (p.width a inc)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal.Passage
