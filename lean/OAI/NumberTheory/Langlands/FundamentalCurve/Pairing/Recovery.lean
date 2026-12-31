module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Gamma
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk.StableDesk

/-!
# Recovery from physical hypotheses

`Settled` is the input for downstream: any unary chart decoration marked
as specified has scalar recovery. It follows by pinching given physical
and density hypotheses on the kit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open Forms Global

variable {k : Type} [Field k]

namespace Kit

variable (K : Kit k) (d : Deco K.unaryChart)

/-- Desk of a unary decoration. -/
abbrev desk : Desk k where
  W := K.g.Wire
  pool := K.g.pool
  M := (K.ord 1).c.Pose
  model _ := K.g.model
  B := K.unaryStage
  a := 1
  G := K.G
  A := K.arena
  s := K.s
  d := d

variable [Points k]

abbrev St := K.meter.St K.g.model

abbrev stableUnary := K.meter.v K.g.model (K.eval (K.ord 1) 1)

/-- Physical hypotheses for unary recovery. -/
structure Equipped : Prop where
  prepared (d : Deco K.unaryChart) : ¬ d.unitBills → (K.desk d).Marked → (K.desk d).Equipped
  hasSt : K.meter.HasSt K.g.model
  dense : DenseRange K.stableUnary

end Kit

variable {K : Kit k} [Points k]

/-- Scalar recovery input, for use on any appropriate unary decoration. -/
def Marking.Settled (m : Marking K (K.ord 1)) : Prop :=
  ∀ (d : Deco K.unaryChart), ¬ d.unitBills → (K.desk d).Marked → m.Recovers d

namespace Metering

variable (m : Metering K)

/-- Metering identifies stable height with the harmonic space. -/
def ModelsStable (i : K.St ≃ₗᵢ[ℂ] K.H) : Prop :=
  ∀ {B : CommAlgCat.{0} k} (ρ : B →ₐ[k] K.R), K.meter.Rational ρ →
    ∀ p, i (K.meter.v K.g.model ρ p) = m.vmap ρ p

namespace Valid

open Desk.Recover
open scoped InnerProductSpace

variable {m} {i : K.St ≃ₗᵢ[ℂ] K.H} {d : Deco K.unaryChart}

theorem desk_strict (v : m.Valid) (a) : (K.desk d).strict a := v.strict (K.ord 1) 1 a

theorem desk (v : m.Valid) (mk : (K.desk d).Marked) : (K.desk d).Valid where
  play := v.play
  regular := v.regular
  carries := v.total
  rat := fun x => (v.desk_strict (d := d) x).rat
  row_ok p := by
    have h := (K.desk d).d.hom_push ((K.desk d).row p)
    rwa [mk.backward] at h

variable [Points.HeightAPI k] [HaveOmega k] [RatPSD.StepAction]

section

variable [(K.desk d).meter.HasSt (K.desk d).D] [(K.desk d).Working]
  (v : m.Valid) (hi : m.ModelsStable i)
  (h : ScalarRecovers (K.desk d).move (K.desk d).proj)

include v hi h

theorem dist_unary (p x) :
    let M := m.marking (K.ord 1)
    dist (M.put p) (M.embed x) =
      dist ((K.desk d).point p) ((K.desk d).proj.adjoint (i.symm x)) := by
  have he : (⟪(K.desk d).v p, i.symm x⟫_ℂ) = ⟪m.shadow _ 1 p, x⟫_ℂ := by
    have hv : i ((K.desk d).v p) = m.shadow _ 1 p := hi _ (K.desk d).rat p
    rw [← i.inner_map_map, hv, i.apply_symm_apply]
  dsimp only
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [v.inner_scheme, Desk.Recover.dist_sq h, he, i.symm.norm_map]
  rfl

variable (feat : (K.desk d).Features)
include feat

theorem shows_iff (x a) :
    (m.marking _).Shows x a ↔
      (K.desk d).board.whole.Represents a ((K.desk d).proj.adjoint (i.symm x)) := by
  constructor
  · rintro ⟨⟨s,hs⟩,t⟩
    exact ⟨⟨_,⟨s,rfl⟩,hs⟩, fun _ => (K.desk d).pb_point feat v.desk_strict _,
      tendsto_iff_dist_tendsto_zero.mpr
        ((tendsto_iff_dist_tendsto_zero.mp t).congr fun _ => v.dist_unary hi h ..)⟩
  · rintro ⟨⟨_,⟨s,rfl⟩,hs⟩,_,t⟩
    exact ⟨⟨s,hs⟩, tendsto_iff_dist_tendsto_zero.mpr
      ((tendsto_iff_dist_tendsto_zero.mp t).congr fun _ => (v.dist_unary hi h ..).symm)⟩

theorem recovers :
    (m.marking _).RecoversBy d ((log h).comp i.symm.toLinearEquiv.toLinearMap) where
  witness x := by
    obtain ⟨a,ha⟩ := witness h (i.symm x)
    exact ⟨a,(v.shows_iff hi h feat _ _).mpr ha⟩
  symbol ha := (K.desk d).raw.base.symbol ((v.shows_iff hi h feat _ _).mp ha)
  realize a ha := realize h _ a ((v.shows_iff hi h feat _ _).mp ha)
  row := (K.desk d).row_ok
  fixed _ p _ := fixed h _ p
  lift {y} hy := by
    obtain ⟨z,hz,_⟩ := lift h y (fun p => hy p _)
    refine ⟨i z, ?_⟩
    change log h (i.symm (i z)) = _
    rw [i.symm_apply_apply]
    exact hz
  injective _ _ e := i.symm.injective (injective h e)
  small x := by
    refine (small h (fun n => i.symm (x n))).trans ?_
    simp [tendsto_zero_iff_norm_tendsto_zero]

end

/-- Physical and stable input to scalar recovery. -/
theorem settled [Pinching k] [Recovery] (v : m.Valid) (hi : m.ModelsStable i)
    (he : K.Equipped) : (m.marking (K.ord 1)).Settled := by
  intro d hd mk
  have eqp := he.prepared _ hd mk
  have := v.desk mk
  have := eqp.working
  have : (K.desk d).meter.HasSt (K.desk d).D := he.hasSt
  have h := (K.desk d).scalar_recovers eqp v.desk_strict he.dense
  exact Marking.recovers_of _ _ ⟨_,v.recovers hi h eqp.features⟩
