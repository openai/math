module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gauge.Rolling
public import OAI.NumberTheory.Langlands.LatticeModifications.Coset.LatMatch

/-!
# Paths are continuous
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Path

open AlgebraicGeometry.Langlands

open Filter Topology
open scoped Berk

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}
  {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]

open Coset

private lemma lat_cont {n : ℕ} {E : Type} [Finite E] (z : A →ₐ[F.K] F.K) (d : ℝ)
    {X : (A →ₐ[F.K] F.K) → Coset n E F.W F.Frame} (x : Gauge n E (F.perf A).MF)
    (hx : ∀ w, Coset.toMer (X w) = Coset.mk F.osc.WB (Gauge.map (merEval R.p w) x)) :
    ∀ᶠ w in 𝓝 z, Close (F.depth d) (X z) (X w) := by
  obtain ⟨b,hb⟩ := (Gauge.map (merEval R.p z) x).exists_pole
  filter_upwards [x.rolling (Tag.residual R.p F.K) (max d 0 + b) z] with w hw
  obtain ⟨g,-,hw⟩ := hw
  obtain ⟨Y,hY,h⟩ := near_match (le_max_right d 0) (hx z) hb hw
  have e : Y = X w := toMer_injective (hY.trans ((mk_mul_map ..).trans (hx w).symm))
  rw [← e]
  exact h.mono (F.depth_anti (le_max_left ..))

lemma tube_cont (x : C.Path A) (d : S.Depths) (z : A →ₐ[F.K] F.K) :
    ∀ᶠ w in 𝓝 z, C.Near d (x.strings z) (x.strings w) := by
  apply eventually_all.mpr
  intro i

  have hlat (j) : ∀ᶠ w in 𝓝 z, Close (F.depth (d i (.inl j)))
      ((x.strings z i).lat j) ((x.strings w i).lat j) := by
    refine lat_cont (X := fun w => (x.strings w i).lat j) z _ ((x.tune i).latFrame j) (fun w => ?_)
    have h := congrArg (fun a => a.lat j) (x.match_strings w i)
    unfold MerTune.map at h
    rwa [Tags.Framed.string_lat,Tags.Framed.map_latFrame] at h
  have haux (j) : ∀ᶠ w in 𝓝 z, Close (F.depth (d i (.inr j)))
      ((x.strings z i).aux j) ((x.strings w i).aux j) := by
    refine lat_cont (X := fun w => (x.strings w i).aux j) z _ ((x.tune i).auxFrame j) (fun w => ?_)
    have h := congrArg (fun a => a.aux j) (x.match_strings w i)
    unfold MerTune.map at h
    rwa [Tags.Framed.string_aux,Tags.Framed.map_auxFrame] at h
  filter_upwards [eventually_all.mpr hlat, eventually_all.mpr haux] with _ h k
  exact ⟨h,k⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Path
