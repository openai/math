module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.UltralimitEmbeddings
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.Stability

/-!
# PreservesInterpolation transfer to arbitrary ultralimits

Adapts OAI.NumberTheory.Transcendence.Schanuel.CAT.UL.W and Can.Tangent.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT OAI.NumberTheory.Transcendence.Schanuel.CAT.UL

namespace SurfaceEnergy.Agrees
universe u v

variable {ι : Type u} {U : Ultrafilter ι} [SweepEstimates.{u,v}]
variable {X Y Z : ι → Type v}
  [∀ i, MetricSpace (X i)] [∀ i, WSpace (X i)]
  [∀ i, MetricSpace (Y i)] [∀ i, WSpace (Y i)]
  [∀ i, MetricSpace (Z i)] [∀ i, WSpace (Z i)]
  {o : ∀ i, X i} {p : ∀ i, Y i} {q : ∀ i, Z i}
  [WSpace (UL U o)] [WSpace (UL U p)] [WSpace (UL U q)]
variable [∀ i, Space (X i)] [∀ i, CompleteSpace (X i)] [∀ i, DiskSpace (X i)]

theorem wMap (hx : Agrees U o) (hy : Agrees U p)
    {f : ∀ i, X i → Y i} {g : UL U o → UL U p}
    (hf : ∀ i, WMap (f i)) (hc : Continuous g)
    (h : ∀ ⦃x a⦄, Lim x a → Lim (fun i => f i (x i)) (g a)) : WMap g := by
  refine ⟨hc, fun a b hab => ?_⟩
  obtain ⟨u, hu⟩ := (SweepEstimates.up _ _).lift a
  let v (i) : C(Circle, Y i) := ⟨_, (hf i).continuous.comp (u i).continuous⟩
  have hv : LimC (fun i => v i) b := by
    intro s t ht
    rw [← hab]
    exact h (hu ht)
  exact ((h (hx hu)).congr
    (.of_forall fun i => (hf i).map (u i) (v i) (fun _ => rfl))).unique (hy hv)

variable [∀ i, Space (Y i)] [∀ i, CompleteSpace (Y i)] [∀ i, DiskSpace (Y i)]

theorem wMap₂ (hx : Agrees U o) (hy : Agrees U p) (hz : Agrees U q)
    {f : ∀ i, X i → Y i → Z i} {g : UL U o → UL U p → UL U q}
    (hf : ∀ i, WMap₂ (f i)) (hc : Continuous (Function.uncurry g))
    (h : ∀ ⦃x y a b⦄, Lim x a → Lim y b →
      Lim (fun i => f i (x i) (y i)) (g a b)) : WMap₂ g := by
  refine ⟨hc, fun a b c hab => ?_⟩
  obtain ⟨u, hu⟩ := (SweepEstimates.up _ _).lift a
  obtain ⟨v, hv⟩ := (SweepEstimates.up _ _).lift b
  let w (i) : C(Circle, Z i) :=
    ⟨_, (hf i).continuous.comp ((u i).continuous.prodMk (v i).continuous)⟩
  have hw : LimC (fun i => w i) c := by
    intro s t ht
    rw [← hab]
    exact h (hu ht) (hv ht)
  exact ((h (hx hu) (hy hv)).congr
    (.of_forall fun i => (hf i).map (u i) (v i) (w i) (fun _ => rfl))).unique (hz hw)

end SurfaceEnergy.Agrees

open SurfaceEnergy

variable {ι : Type} {R : Type 1} [GateSystem R] [SweepEstimates.{0,1}]
variable {X : ι → R → Type 1} [∀ i, Wires (X i)] [∀ i A, MetricSpace (X i A)]
variable [∀ i, IsometricGates (X i)] [∀ i A, Space (X i A)] [∀ i A, WSpace (X i A)]
variable [∀ i A, CompleteSpace (X i A)] [∀ i A, DiskSpace (X i A)]
variable {U : Ultrafilter ι} {o : ∀ A i, X i A} [Pointed U X o]
variable [∀ A, WSpace (Tangent U X o A)]

lemma wet_tangent [∀ i, PreservesInterpolation (X i)] (h : ∀ A, Agrees U (o A)) : PreservesInterpolation (Tangent U X o) where
  wMap_run g := Agrees.wMap (h _) (h _) (fun _ => PreservesInterpolation.wMap_run g)
    (continuous_run g) fun _ _ t => t.run g
  wMap_pack := Agrees.wMap₂ (h _) (h _) (h _) (fun _ => PreservesInterpolation.wMap_pack)
    (continuous_pack (X := Tangent U X o)) fun _ _ _ _ => Lim.pack

variable {Y : ι → R → Type 1} [∀ i, Wires (Y i)] [∀ i A, MetricSpace (Y i A)]
variable [∀ i, IsometricGates (Y i)] [∀ i A, WSpace (Y i A)]

namespace WireEmbedding

lemma drip_tangent (f : ∀ i, WireEmbedding (X i) (Y i))
    [∀ A, WSpace (Tangent U Y (far o f) A)]
    (h : ∀ A, Agrees U (o A)) (k : ∀ A, Agrees U (far o f A))
    (hf : ∀ i, (f i).PreservesMeans) : (tangent U o f).PreservesMeans :=
  fun {_} => Agrees.wMap (h _) (k _) (fun i => hf i)
    (tangent U o f).continuous_send fun _ _ => lim_dive f

end WireEmbedding

end OAI.NumberTheory.Transcendence.PeriodBounds
