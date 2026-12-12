module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkReader
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkSpark
public import OAI.NumberTheory.Transcendence.MumfordTate.M.Disk

/-!
# Marked class in de Rham cohomology, Archimedean comparison

For a beam, the series of the marking gives the coordinates of the
marked class in a relative de Rham frame.
-/

public section
noncomputable section

open AlgebraicGeometry TopologicalSpace

namespace OAI.NumberTheory.Transcendence.MumfordTate.M
open LogFam Betti

attribute [local irreducible] DR DMap.hcell

open PowerSeries

private lemma coeff_jet {U : Opens ℂ} (hU : 0 ∈ U)
    (f : HolFunc U) (p : Polynomial ℚ)
    {n : ℕ} (h : HolFunc.X U ^ (n+1) ∣ f - HolFunc.poly U (algebraMap ℚ ℂ) p) :
    coeff n (taylorSeries 0 f.fn) = (p.coeff n : ℂ) := by
  have := map_dvd (HolFunc.taylor ⟨0,hU⟩) h
  simp [HolFunc.taylor_poly] at this
  have e := X_pow_dvd_iff.mp this n (Nat.lt_succ_self _)
  simpa [HolFunc.taylor_apply, sub_eq_zero] using e

namespace Stage

variable [NcfFacts] [AnRegular] {S : Stage} {I : Type} [Fintype I]
  {U : Opens ℂ}
  {x : (S.atChart S.C.aff).probeB (qProbe U) ℂ S.r}
  {f : I → HolFunc U} {e : S.C.AffBasis S.r I}
  {hU : 0 ∈ U}

lemma coeff_taylor_series (k : S.DiskSolution U e x f)
    (hx : S.beacon.Shines hU x)
    (i : I) (n : ℕ) :
    coeff n (taylorSeries 0 (f i).fn) = ((coeff n (S.series e i) : ℚ) : ℂ) := by
  have u : S.C.UniformChart S.C.aff S.markCell := S.freeBC _
  have ht := u.jet_series S.beacon e (n+1)
  rw [u.coeff_series e ht i (Nat.lt_succ_self n)]
  exact coeff_jet hU _ _ (k.tied (z := ⟨0,hU⟩) rfl rfl
    (fromAn S.C.affine) (fun _ => TopSite.geom_ext (fun _ => rfl))
    (Beacon.Spark.zig hx) ht i)

lemma cusp_series_disk (k : S.DiskSolution U e x f)
    (hx : S.beacon.Shines hU x) {r : ℝ}
    (hr : (U : Set ℂ) = Metric.ball 0 r)
    (z : U) (i : I) : HasCuspSum z (S.series e i) (f i z) := by
  have d := (f i).analyticOnNhd.differentiableOn
  rw [hr] at d
  have := hasSum_taylorSeries d (z := z) (hr ▸ z.property)
  simpa [HasCuspSum, coeff_taylor_series k hx] using this

end Stage

set_option maxHeartbeats 550000 in
theorem ArchMarker.assemblyStep [NcfFacts] [AnRegular] [DiskTheorem] :
    ArchMarker where
  cusp S _ _ e _ hv z γ h := by
    obtain ⟨y,hy,rfl⟩ := hv
    let U : Opens ℂ := ⟨Metric.ball 0 (2 * (S.a : ℝ)), Metric.isOpen_ball⟩
    have hp := mul_pos (by norm_num : (0:ℝ) < 2) S.base.pos_real
    have hU : 0 ∈ U := Metric.mem_ball_self hp
    have hz : (z:ℂ) ∈ U :=
      Metric.mem_ball.mpr (by rw [dist_zero_right]; simpa using h 1)
    have sub : (U : Set ℂ) ⊆ S.region := fun _ hw =>
      S.cusp_region (by rw [← dist_zero_right]; exact hw)
    have hx := (Beacon.Shines.post hy (Int.castRingHom ℂ)).res hU sub
    let useDisk (x) (_ : S.beacon.Shines hU x) := S.disk U ⟨_,_,hp,rfl⟩ e x
    obtain ⟨f,k⟩ := useDisk _ hx
    refine ⟨fun i => f i ⟨z,hz⟩, Stage.cusp_series_disk k hx rfl ⟨z,hz⟩, ?_⟩
    rw [S.walk_ray γ h]
    let t : U := ⟨z,hz⟩
    let X := S.atChart S.C.aff
    let a := Int.castAddHom ℂ
    let j := ContinuousMap.inclusion sub
    let s := Sp.qLine (z : ℂ)
    have e₁ := X.evB_resB ℂ S.r (qProbe U) (qProbe S.region) j (fun _ => rfl)
      t (s := s) rfl (X.postS (SFT.anProbe (qProbe S.region)) S.r a y)
    have e₂ := X.postS_evB ℤ S.r (qProbe S.region) a (j t) (s := s) rfl y
    let e := S.at_aff (z : ℂ)
    let f' := S.ptChart e
    let w := Sp.qLine_map (RingHom.id ℂ) (z : ℂ)
    have e₃ := f'.postS_pullB S.r w a (X.evB ℤ S.r (qProbe S.region) (j t) (s := s) rfl y)
    have hw := (congrArg (f'.pullB ℂ S.r w) (e₁.trans e₂.symm)).trans e₃.symm
    rw [Stage.ray_eq]
    exact hw ▸ k.period t (S.on_complex z) e

end OAI.NumberTheory.Transcendence.MumfordTate.M
