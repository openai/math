module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Relay

/-!
# Relaying fog where cost scales exactly only in clear weather
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT


open Filter ENNReal
open scoped Ac Topology

structure Porous {I : Type} (U : UFrame I) (p q : I → Film) (r : ℝ) where
  year i : AF (p i).C (q i).C
  exact i : (year i).Exact
  bound : ∃ B, ∀ᶠ i in U.f, ∀ X, (q i).ν (year i X) ≤ B * (p i).ν X
  scales : ∀ᶠ i in U.f, ∀ X, (p i).Clear X →
    (q i).Clear (year i X) ∧ (q i).ν (year i X) = r * (p i).ν X
  nonneg : 0 ≤ r

namespace Porous

variable {I : Type} {U : UFrame I} {p q : I → Film} [Serre.Available.{0}]
    {r} (P : Porous U p q r)

def stage : AF (haze U p).sky (haze U q).sky :=
  AF.piMap P.year

omit [Serre.Available] in
theorem stage_exact : P.stage.Exact :=
  AF.piMap_exact P.exact

def fuse : Fuse (haze U p).C (haze U q).world :=
  ⟨P.stage.seq (haze U q).F, P.stage_exact.seq (haze U q).exact⟩

theorem kills : (haze U p).Kills P.fuse := by
  intro X h
  obtain ⟨B,b⟩ := P.bound
  rw [haze.isZero_obj] at h
  refine (haze.isZero_obj U q _).mpr ?_
  have hb := h.const_mul B
  rw [mul_zero] at hb
  exact squeeze_zero' (.of_forall fun i => (q i).nonneg _) (b.mono fun i hi => hi (X i)) hb

def af := (haze U p).descend _ P.kills

theorem ν_af (x) (hx : (haze U p).Small x) :
    (haze U q).ν (P.af x) = ENNReal.ofReal r * (haze U p).ν x := by
  obtain ⟨y,⟨e⟩⟩ := (amberPath p).exists_beam U _ hx.1 hx.2
  rw [← Fog.ν_iso _ e, ← Fog.ν_iso _ (P.af.iso e)]
  let Y := ((resin U p).repr y).1
  let X i := (p i).incl (Y i)
  have fin : (haze U p).Finite ((haze U p).F X) :=
    (amberPath p).finite_beam U y
  have h := ((haze U p).tendsto_cost_real X fin).const_mul r
  have E := (haze U q).ofReal_eq_ν (P.stage X) (h.congr' (by
    erw [haze.cost_eq,haze.cost_eq]
    exact P.scales.mono fun i hi => (hi _ (Y i).2).2.symm))
  rw [ENNReal.ofReal_mul P.nonneg, ENNReal.ofReal_toReal fin] at E
  exact E.symm

lemma small (x) (h : (haze U p).Small x) : (haze U q).Small (P.af x) := by
  obtain ⟨y,e⟩ := (amberPath p).exists_beam U _ h.1 h.2
  refine Fog.Small.iso ?_ (P.af.iso e.some)
  constructor
  · rw [Fog.Finite, P.ν_af _ ((amberPath p).small U y)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((amberPath p).finite_beam U y)
  · let X := ((resin U p).repr y).1
    let W j := P.year j ((p j).incl (X j))
    change (haze U q).depth ((haze U q).fuse.obj W) = 0
    rw [Fog.depth_obj]
    exact Fog.map_eq_zero _ (P.scales.mono fun j hj => (hj _ (X j).2).1)

def relay : Relay U p U q :=
  ⟨P.af, Fog.descend_exact _ _ _, P.small⟩

theorem law : P.relay.Scales r := ⟨P.nonneg, P.ν_af⟩

theorem map {X Y : ∀ i, (p i).C} (f : ∀ i, Mor (X i) (Y i)) :
    P.relay.af.map ((haze U p).fuse.map f) =
      (haze U q).fuse.map (fun i => (P.year i).map (f i)) :=
  Fog.descend_map _ _ P.kills f

theorem cut {X : ∀ i, (p i).C} (S : ∀ i, Sb (X i)) :
    P.relay.af.sub ((haze U p).fuse.cut S) =
      (haze U q).fuse.cut (fun i => (P.year i).sub (S i)) := by
  have e : S = (fun i => (S i).incl.range) := funext fun i => (S i).range_incl.symm
  conv_lhs => rw [e, Fuse.cut_range, P.relay.exact.sub_range, P.map]
  exact (haze U q).fuse.cut_range _ |>.symm

end Porous

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
