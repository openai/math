module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.TariffProof.Face
public import OAI.NumberTheory.Langlands.Probe.Lucent
import OAI.NumberTheory.Langlands.Price.Comparison
import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Tester face readings, dyadic probe

A pencil on dyadic widths, sending each line to a rank-one packet at
the prescribed stencil label, gives fare recovery at the probe price.
In the interior it displays the tester price. Same as `Staged` results,
with the dyadic `Preview` in place of the rational probe prices.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Test
open DG Lab Probe Probe.Dyadic _root_.CategoryTheory _root_.Filter Topology

variable {ι σ : Type} {S : Test ι}
  [Fintype σ] {g : σ → ℕ} {C : DGCat.{0}} [Stable C]

variable (S) in
@[expose] public def StagedD (α : Diag (shape 𝔻 g) S.T) (s : Stencil σ ι) : Prop :=
  ∀ x : σ → 𝔻, ∃ a : S.Packet, S.rank a = 1 ∧ S.label a = s.label ((Dyadic.inc σ).level x) ∧
    Nonempty (α.ob (corner g x) ≅ S.gen.obj a)

/-- Conclusions for a staged dyadic pencil on a rich tester. -/
public structure DyadicReading (α : Diag (shape 𝔻 g) S.T) (s : Stencil σ ι)
    (P : Price C.triCat) (h : S.Feasible C) : Prop where
  exists_preview : ∃ V, Preview (.id (Probe.cat 𝔻 g C)) P V
  fare {V w} (v : Preview (.id (Probe.cat 𝔻 g C)) P V) (hw : w ∈ upper)
    (hs : ∀ᶠ u in 𝓝 w, s.route u ∈ S.cone.ctube) (X) :
    (V w).fare ((α.pre C).obj X) = (S.venue P h).P.fare (s.route w) X
  display {V w} (v : Preview (.id (Probe.cat 𝔻 g C)) P V) (hw : w ∈ upper)
    (hs : s.route w ∈ S.cone.tube) :
    ((S.venue P h).P.price (s.route w)).Display (V w) (α.pre C).h

namespace TariffProof

private theorem display_of_fare {C D : TriCat.{0}} {P : Price C} {Q : Price D}
    {F : C ⥤ D} (h : ∀ X, Q.fare (F.obj X) = P.fare X)
    (p : P.Regular) (e : TriCat.Exact F) : P.Display Q F := by
  have g : P.Sends Q F 0 := by
    have eq (X) (q) : Q.r q (F.obj X) = P.r q X :=
      congrArg (fun a => Fare.r a q) (h X)
    constructor
    · intro t X u
      rw [sub_zero]
      exact Q.ge_iff_r.mpr fun q l => by rw [eq, P.ge_iff_r.mp u q l]
    · intro t X u
      rw [add_zero]
      exact Q.low_iff_r.mpr fun q l => by rw [eq, P.low_iff_r.mp u q l]
  refine (g.strict_of_regular (K := 1) e p ?_).display e (fun X => congrArg Fare.Z (h X))
  intro X
  rw [one_mul]
  exact le_of_eq (congrArg Fare.m (h X))

omit [Fintype σ] in
private theorem dense : DenseRange (real ∘ (Dyadic.inc σ).level) := by
  apply DenseRange.comp (f := (Dyadic.inc σ).level) dense_qr _ continuous_real
  have h : Dense (widths : Set ℚ) := widths.dense_of_not_isolated_zero (by
    intro x hx
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/x) one_lt_two
    refine ⟨1/2^n, mem_widths.mpr ⟨n,1,by simp⟩, by positivity, ?_⟩
    exact (div_lt_iff₀' (by positivity)).mpr ((div_lt_iff₀ hx).mp hn))
  rw [show (Dyadic.inc σ).level = fun x i => (x i).val from funext fun x => funext (inc_apply x)]
  exact DenseRange.piMap fun i => h.denseRange_val

variable {P : Price C.triCat}

private theorem trace [Price.RelationAPI] [Price.Brody] [ForecastAPI]
    (p : P.Complete) {V} (v : Preview (.id (Probe.cat 𝔻 g C)) P V) :
    Trace.Reading (Dyadic.inc σ).level g (line (.id (Probe.cat 𝔻 g C))) P V where
  continuous := continuous_real.comp (by
    rw [show (Dyadic.inc σ).level = fun x i => (x i).val from funext fun x => funext (inc_apply x)]
    exact continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))
  dense := dense
  complete _ := v.complete _
  continuousOn := v.continuousOn
  charge X := by
    obtain ⟨q,d,e,z⟩ := v.charge X
    refine ⟨q,d,fun x => ?_,z⟩
    specialize e x
    rw [emb_level] at e
    exact e
  recover_ge := v.recover_ge p
  recover_low := v.recover_low p
  recover_mass := v.recover_mass p

variable [Supply] [RoofLaw] [PricingAPI] [RFAPI] [TariffLaw] [PianoLaw]
    [Price.InitialAPI] [Price.RelationAPI] [TiltLaw] [Price.Brody] [ForecastAPI]

public theorem dyadic {d} (r : S.Rich d) {α : Diag (shape 𝔻 g) S.T} {s}
    (a : S.StagedD α s) (p : P.Complete) (h : S.Feasible C)
    (rad : Radiance g) : DyadicReading α s P h := by
  have read {V w} (v : Preview (.id (Probe.cat 𝔻 g C)) P V) (hw : w ∈ upper)
      (hs : ∀ᶠ u in 𝓝 w, s.route u ∈ S.cone.ctube) (X) :
      (V w).fare ((α.pre C).obj X) = (S.venue P h).P.fare (s.route w) X := by
    refine fare r ⟨P,p⟩ (trace p v) (fun x => ?_) hw hs X
    obtain ⟨u,m,e,⟨i⟩⟩ := a x
    exact ⟨u,m,e,fun Y => ⟨Y.h.mapIso i⟩⟩
  refine ⟨rad.preview p, read, ?_⟩
  intro V w v hw hs
  have bench : (S.venue P h).P.Bench d := (r.priced p).bench
  refine display_of_fare (fun X => ?_) (bench.regular hs) (α.pre C).exact
  rw [← bench.fare_eq hs]
  exact read v hw (((s.route.continuous.tendsto w).eventually
    (S.cone.open_tube.mem_nhds hs)).mono fun _ h => S.cone.tube_subset_ctube h) X

end TariffProof
end OAI.NumberTheory.Langlands.LatticeModifications.Test
