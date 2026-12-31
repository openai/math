module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Native
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Orb
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop.Valid
public import OAI.NumberTheory.Langlands.FundamentalCurve.FullSampleAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleHorizon

/-!
# Choose aligned horizontal offsets at a Lie stage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} {T : Tower B}

open TimeGroup Filter _root_.Topology

abbrev π (c : Backdrop T) := TimeGroup.map c.q.proj

def Aligned (o : Orb T) (c : Backdrop T) :=
  ∀ᶠ i in o.γ.filter,
    i.2.1 ∈ c.m.retained ∧ π c (o.α i) = c.m.alpha i.2.1 i.2.2

section
variable [B.Valid] [T.Valid] [SecondCountableTopology T.K] [LevelSampleAPI]

theorem aligned (c : Backdrop T) [c.Valid] : ∃ o : Orb T, Aligned o c := by
  obtain ⟨γ,_⟩ := (Tower.Level.full (T := T)).horizon.exists_return
    (Ultrafilter.of atTop) (Ultrafilter.of_le _) 1
  let m := T.motion c.q
  let n : Sample B.P T.K :=
    { h := fun p e => (c.q.proj_surjective (m.h p e)).choose
      sel := fun _ => Set.univ }
  have h (i : PIndex B.P) : π c (n.theta i) = m.sample.theta i :=
    Prod.ext rfl (c.q.proj_surjective _).choose_spec
  have hlim := γ.tendsto_theta n
  have e : π c (γ.theta n) = π c (γ.theta T.sample) := by
    have em := tendsto_nhds_unique (((π c).continuous.tendsto _).comp hlim)
      ((γ.tendsto_theta m.sample).congr fun i => (h i).symm)
    exact em.trans ((Tower.Level.lie c.q).theta γ).symm
  let a := γ.theta T.sample * (γ.theta n)⁻¹
  have ka : π c a = 1 := by
    rw [show a = _ * _ from rfl, map_mul, map_inv, e, mul_inv_cancel]
  have l : Tendsto (fun i => a * n.theta i) γ.filter (𝓝 (γ.theta T.sample)) := by
    simpa [a] using (tendsto_const_nhds (x := a)).mul hlim
  refine ⟨⟨γ,_,l⟩, ?_⟩
  have sel : γ.Selected m.sample := (Tower.Level.lie c.q).selected γ
  filter_upwards [(m.selected_sample γ).mp sel] with i hi
  refine ⟨Backdrop.Valid.retained_ext hi, ?_⟩
  change π c ((tauBack i.1)⁻¹ * (a * n.theta i)) = _
  rw [map_mul, map_mul, ka, one_mul, h, PrimeMotion.alpha, Backdrop.Valid.h_ext hi]
  refine Prod.ext ?_ ?_
  · change (Multiplicative.ofAdd (-i.1))⁻¹ * Multiplicative.ofAdd (logPrime i.2.1 - i.1) =
      Multiplicative.ofAdd _
    apply Multiplicative.toAdd.injective
    simp
  · change c.q.proj 1⁻¹ * _ = _
    rw [inv_one,map_one,one_mul]
    rfl

end

variable (c : Backdrop T)

abbrev puff (p : Profile c.sky.G) := inflate c.q p

theorem π_surjective : Function.Surjective (π c) := by
  intro v
  obtain ⟨k,h⟩ := c.q.proj_surjective v.2
  exact ⟨(v.1,k),Prod.ext rfl h⟩

variable {p f : Profile c.sky.G} {z : T.Z} {b : Bool} {d : ℝ}

theorem puff_address (u : T.Z) :
    puff c p (address b z u) = p (address b (π c z) (π c u)) := by
  change p (π c _) = _
  cases b
  · rfl
  · exact congr_arg p (map_mul (π c) u z)

theorem deep_puff (h : Deep b (puff c p) (puff c f) z d) :
    Deep b p f (π c z) d := by
  intro v
  obtain ⟨u,rfl⟩ := π_surjective c v
  specialize h u
  rw [puff_address,puff_address] at h
  exact h

theorem buried_puff (h : Buried b (puff c p) (puff c f) z d) :
    Buried b p f (π c z) d := by
  intro v
  obtain ⟨u,rfl⟩ := π_surjective c v
  specialize h u
  rw [puff_address,puff_address] at h
  exact h

open _root_.MeasureTheory

theorem gleam_puff [SecondCountableTopology T.K] (p f : Profile c.sky.G) (z : T.Z) :
    gleam b (puff c p) (puff c f) z = gleam b p f (π c z) := by
  rw [gleam_apply,gleam_apply]
  let g (v : c.sky.Z) := scale v * p (address b (π c z) v) * f (address (!b) (π c z) v)
  have h (b) : Continuous (fun v : c.sky.Z => address b (π c z) v) := by
    cases b <;> simp only [address,Bool.false_eq_true,↓reduceIte]
    · exact continuous_id
    · exact continuous_id.mul continuous_const
  have hg : Measurable g := (continuous_scale.measurable.mul
    (p.measurable.comp (h b).measurable)).mul (f.measurable.comp (h _).measurable)
  have k : MeasurePreserving (π c) (kappa T.K) (kappa c.sky.G) :=
    kappa_preserving _ c.q.proj_surjective
  have e := integral_map (μ := kappa T.K) k.measurable.aemeasurable hg.aestronglyMeasurable
  rw [k.map_eq] at e
  refine Eq.trans ?_ e.symm
  apply integral_congr_ae
  filter_upwards with u
  rw [puff_address,puff_address]
  rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
