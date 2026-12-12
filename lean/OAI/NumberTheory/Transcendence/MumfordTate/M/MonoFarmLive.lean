module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoFarmReady
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoTamePL
public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamBig
import OAI.NumberTheory.Transcendence.Groups.RSys.Subquotient

/-!
# Final reductions for premeasurement

Both branches use `FarmEngine`. Only the extra pure-clause branch of
thm:M needs both parities and thus uses `FarmLive` to apply the engine.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

/-- Measure given the PL liveness hypothesis. -/
def FarmEngine : Prop :=
  ∀ (F : Farm) (G : TameFamily F), G.HasCurvesBig → F.Vanish →
    G.sharpPencil.Live → F.Measured

/-- Liveness in both parities. -/
def FarmLive : Prop :=
  ∀ (F : Farm) (G : TameFamily F), G.HasCurvesBig → F.Vanish →
    G.sharpPencil.Live

theorem FarmMeasurement.assemblyStep [TameGeometryBig]
    (h : FarmEngine) (live : FarmLive) : FarmMeasurement := by
  intro F van
  obtain ⟨G,g⟩ := TameGeometryBig.exists_family F
  exact h F G g van (live F G g van)

open Filter

theorem PreExistence.assemblyStep [TameGeometryBig]
    (h : FarmEngine) (aff : TopAffine) : PreExistence := by
  intro _ p n _ _ Y hy
  have t : Tendsto (fun d : ℕ => (d : ℤ)) atTop atTop :=
    tendsto_atTop.2 fun i => (eventually_ge_atTop i.toNat).mono fun d hd => by omega
  filter_upwards [t.eventually (aff Y hy)] with d Hd
  obtain ⟨F,m,b,o,v,sub⟩ := Hd
  obtain ⟨G,g⟩ := TameGeometryBig.exists_family F
  obtain ⟨S,f,a,-⟩ := h F G g v (.inl o) p b
  exact ⟨S,f,sub.trans a⟩

end OAI.NumberTheory.Transcendence.MumfordTate.M
