module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.Record
public import OAI.NumberTheory.Transcendence.Geo.Deligne.HodgeComparison
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.OpenStep
import OAI.NumberTheory.Transcendence.Geo.Deligne.CompareMaps

/-! # Correctness of the certificate predicate -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.IntegralSearch
open Cube
open Geo

namespace Strict

variable {K : Type} [Field K] [HodgeComparison] {X Y : Cell (SchFT K)}

open Cell

/-- Reflection of Hodge membership, using strictness (here obtained
directly from Hodge injectivity for cone cells). -/
lemma mem (s : K →+* ℂ) {i p : ℤ} (f : X ⟶ Y)
    (inj : Function.Injective (pullD i f))
    {x} (h : pullD i f x ∈ X.FD i p) :
    x ∈ Y.FD i p := by
  obtain ⟨y,hy⟩ := (mem_FD ..).mp h
  have m := coneLES_nat _ f (dRinc K p)
  have hz : coneδ (dRF K p) f rfl y = 0 := by
    apply (cone f).injective_incD s _ p
    rw [map_zero, incD_apply, ← AddMonoidHom.comp_apply, ← m.comm_δ,
      AddMonoidHom.comp_apply, hy]
    exact ((coneLES (dR K) f).right rfl _).mpr ⟨x, rfl⟩
  obtain ⟨t,rfl⟩ := ((coneLES (dRF K p) f).right rfl y).mp hz
  exact ⟨t, inj ((DFunLike.congr_fun (m.comm_g i) t).trans hy)⟩

end Strict

variable [HodgeComparison]
    [PunchIso.{0,0,0,0,0}] [BettiExcision] [Deligne.RatioBlowup]

lemma Setup.aug_inj {X : Cell (SchFT ℚ)} {i} (s : Setup X i) :
    Function.Injective (Cell.pullD i s.aug) :=
  (Cell.pullD_injective_iff (algebraMap ℚ ℂ) i s.aug).mpr <|
    (rimAug_qiso s.A s.F.U _ (fun j =>
      (s.cech.U j).isOpenCube.acyclic (Betti.mv_an _ ℚ)) i).1

theorem Accounting.assemblyStep [CoverDescent.{0}] [Geometry]
    (kit : Deep.AffineU.Theorem.{0,0}) : Accounting where
  zero X i := X.FD_eq_top i le_rfl
  model s p _ := s.fromModel p s.aug_inj
  mem X i a x r := by
    have e : X.FD i a = X.FD i a.toNat := by
      rcases le_total 0 a with ha|ha
      · rw [Int.toNat_of_nonneg ha]
      · rw [X.FD_eq_top i ha, X.FD_eq_top i (by omega)]
    rw [e]
    constructor
    · intro hx
      obtain ⟨s,large,g⟩ := Geometry.excellent X i r
      obtain ⟨d,hd,z⟩ := s.certifies_mult a.toNat kit
        (qiso_dRFunit (algebraMap ℚ ℂ) _) g x hx
      exact ⟨d,hd,s,large,z⟩
    · rintro ⟨d,hd,s,_,hs⟩
      have f := s.fromModel_mem _ (s.fromModel _ s.aug_inj hs)
      have m := Strict.mem (algebraMap ℚ ℂ) s.map
        ((Cell.pullD_injective_iff (algebraMap ℚ ℂ) i s.map).mpr s.exactTest.1.1) f
      rw [← Nat.cast_smul_eq_nsmul ℚ] at m
      exact (Submodule.smul_mem_iff _ (by positivity)).mp m

end OAI.NumberTheory.Transcendence.IntegralSearch
