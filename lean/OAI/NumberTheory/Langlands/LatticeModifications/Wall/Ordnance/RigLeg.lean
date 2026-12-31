module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Sends
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Quote
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallPlateau

/-!
# Straight refinements of prices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Lab

namespace Ordnance
variable {R : Roster} {S : Shape R} {A : Ordnance S} {σ τ : Type}

/-- Positive logarithmic scale of an available call. -/
lemma Call.Available.scale {c : A.Call} (h : c.Available) :
    0 < -Real.log ‖c.t‖ :=
  neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr h.1) h.2)

lemma Rig.Arrow.run_fee [PlateauAPI R] {X Y : A.Rig} (a : X.Arrow Y)
    {c : A.Call} (h : c.Available) (d) :
    c.run Y (a.transplant.fee d) = c.run X d := by
  obtain ⟨y,hy⟩ := (Y.nice.toValid.arrives Y.r h.scale c.p c.d).exists
  have hx := hy.mono a.map a.reads
  rw [a.unit] at hx
  simp only [PNat.one_coe,pow_one] at hx
  rw [Call.run,Call.run,Model.measure_spec h.scale (Y.nice.toValid.arrives _ h.scale _ _) hy,
    Model.measure_spec h.scale (X.nice.toValid.arrives _ h.scale _ _) hx,
    LinearMap.smul_apply,LinearMap.smul_apply]
  apply congrArg
  exact VDivR.eval_pull _ (hy.touch h.scale).hx a.farmMap.gdMap a.farmMap.away d

namespace Edition
variable {E : A.Edition σ} {F : A.Edition τ} [Finite σ]

def Into.leg [Finite τ] [PlateauAPI R] (b : A.Body) (v : E.Valid)
    {g} (i : E.Into F g) {U V : A.Rig}
    (x : E.chart.shelf.Active U) (y : F.chart.shelf.Active V) (a : U.Arrow V) :
    (E.chart.quote U x).Leg (F.chart.quote V y) Eq g where
  map := E.token F g a.cell
  base := rfl
  good := i.token_good b v x.ok y.ok a.cell
  lit := i.token_lit a.cell
  run := by rintro c _ h _ rfl d; exact a.run_fee h d

end Edition

variable [Finite σ] {d : Dial S σ}

def chamberLeg [PlateauAPI R] (b : A.Body) (h : d.Valid) {X Y : A.Rig} (a : X.Arrow Y) :
    ((A.alcove d).quote X (chamber_active b h X)).Leg
      ((A.alcove d).quote Y (chamber_active b h Y)) Eq LinearMap.id :=
  (Edition.Into.refl _).leg b (chamber_valid b h)
    (chamber_active b h X) (chamber_active b h Y) a
end Ordnance
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
