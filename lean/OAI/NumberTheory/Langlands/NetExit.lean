module

public import OAI.NumberTheory.Langlands.NetSqueeze
public import OAI.NumberTheory.Langlands.BankAPI
import OAI.NumberTheory.Langlands.UltraFunctional
import OAI.NumberTheory.Langlands.DSeries.DSeriesBasic
import OAI.NumberTheory.Langlands.Price.Regular
import OAI.NumberTheory.Langlands.Price.Comparison
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Boundary port and log via ultralimits

This file establishes single-system properties, including the diagonal.
Tensor and projection are treated separately.

The intermediate certificate `Net.AtPort` records limit formulas for
the underlying delay and reading log.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands

open DG CategoryTheory Filter Topology Price

namespace Probe.Port

public section

variable {I : Type} {U : UFrame I}
  {A : TriCat.{0}} {P : Price A} {C : DGCat.{0}} [Stable C]
  (p : Port U P C)

variable [BUP.Law] [U.CI]

lemma has_rep (X : p.K.cat.triCat) : ∃ x, Nonempty (p.K.ob x ≅ X) :=
  p.matchesSeries.valid.exists_rep X

lemma z_lim (x : p.K.pre.Obj) :
    Tendsto (fun i => p.delay.Z (x.1 i)) U.f (𝓝 (p.price.Z (p.K.ob x))) := by
  rw [p.matchesSeries.charge]
  exact (p.matchesSeries.bulk.mp x.2).tendsto_Z

lemma r_lim (x : p.K.pre.Obj) (a) :
    Tendsto (fun i => p.delay.r a (x.1 i)) U.f (𝓝 (p.price.r a (p.K.ob x))) := by
  rw [p.matchesSeries.r]
  exact (p.matchesSeries.bulk.mp x.2).tendsto_r a

end
end Probe.Port

namespace BUP

lemma linear_limit {I : Type} (l : Filter I) [l.NeBot] :
    ∃ f : (I → ℝ) →ₗ[ℝ] ℝ, ∀ a y, Tendsto a l (𝓝 y) → f a = y := by
  let s : Submodule ℝ (I → ℝ) := {
    carrier := {a | ∃ y, Tendsto a l (𝓝 y)}
    zero_mem' := ⟨_,tendsto_const_nhds⟩
    add_mem' := fun ⟨_,ha⟩ ⟨_,hb⟩ => ⟨_,ha.add hb⟩
    smul_mem' := fun r _ ⟨_,ha⟩ => ⟨_,ha.const_smul r⟩
  }
  have t (a : s) : Tendsto a.1 l (𝓝 (limUnder l a.1)) :=
    tendsto_nhds_limUnder a.2
  let g : s →ₗ[ℝ] ℝ := {
    toFun a := limUnder l a.1
    map_add' a b := tendsto_nhds_unique (t _) ((t a).add (t b))
    map_smul' r a := tendsto_nhds_unique (t _) ((t a).const_smul r)
  }
  obtain ⟨f,h⟩ := g.exists_extend
  refine ⟨f,fun a y hy => ?_⟩
  let b : s := ⟨a,y,hy⟩
  exact (LinearMap.congr_fun h b).trans (tendsto_nhds_unique (t b) hy)

variable {I : Type} {U : UFrame I}
  {C : I → DGCat.{0}} [∀ i, Stable (C i)]
  {K : BUP U C} {s : Series U C}

lemma lift_readings [U.CI] [Law] (m : K.Matches s) :
    ∃ g : (∀ i, (C i).triCat → ℝ) →ₗ[ℝ] (K.cat.triCat → ℝ),
      ∀ W k, 0 ≤ k → (∀ i, IsCharge (W i)) →
      (∀ i x, |W i x| ≤ k * (s.d i).mass x) →
      ((K.price s m.priced).Reading (g W) k ∧
        ∀ x : K.pre.Obj, Tendsto (fun i => W i (x.1 i)) U.f (𝓝 (g W (K.ob x)))) := by
  obtain ⟨f,h⟩ := linear_limit U.f
  choose rep r using m.valid.exists_rep
  let g : (∀ i, (C i).triCat → ℝ) →ₗ[ℝ] (K.cat.triCat → ℝ) := {
    toFun W X := f (fun i => W i ((rep X).1 i))
    map_add' _ _ := funext fun _ => map_add f _ _
    map_smul' c _ := funext fun _ => map_smul f c _
  }
  refine ⟨g,fun W k k0 c b => ?_⟩
  have d := m.descends (.of_forall c) (.of_forall b)
  rw [show g W = K.functional W from funext fun X => h _ _ (d.tendsto_of_iso (r X).some)]
  exact ⟨⟨d.isCharge,k0,d.bound m (.of_forall b)⟩,d.tendsto⟩

end BUP

namespace Price

variable {A : TriCat.{0}} {P : Price A}

public lemma Passive.integer_phase (r : P.Passive) : P.IsIntegral := by
  intro k X h a l
  let t := P.cut a X
  refine t.high_iff.mpr ?_
  by_contra nz
  have g := P.turnIm_pos l ⟨t.high_B h,t.low⟩ nz
  rw [turnIm_change (k:ℝ) 0, turnIm_zero_left, r, zero_sub, mul_neg,
    Real.sin_neg, mul_comm Real.pi, Real.sin_int_mul_pi] at g
  simp at g

public lemma Reading.cast_charge {W k} (h : P.Reading W k) :
    IsCharge (fun X => (W X : ℂ)) := by
  intro _ _ _ e
  dsimp only
  rw [h.charge e, Complex.ofReal_add]

end Price

namespace Probe.Net

variable {α : Type} {L : α → Dial} {C : Finset α → DGCat.{0}}
  [∀ s, Stable (C s)] (n : Net L C) (P : Val (C ∅))
variable {I : Type} {U : UFrame I}

public section

/-- Certificate: at the specified squeezed limit, with readings. -/
structure AtPort (s) (p : Port U P.1 (C s)) : Prop where
  snug : p.delay.Snug (n.tidePrice P s)
  reading {W k} : P.1.Reading W k → p.price.Reading (p.log W) k
  limit {W k} : P.1.Reading W k → ∀ x : p.K.pre.Obj,
    Tendsto (fun i => n.lin s 0 (fun X => (W X : ℂ)) (x.1 i))
      U.f (𝓝 (p.log W (p.K.ob x) : ℂ))

end

variable [FrontAPI]

def pencil (s) : ((C ∅).triCat → ℝ) →ₗ[ℝ] ((C s).triCat → ℝ) where
  toFun W X := (n.lin s 0 (fun Y => (W Y : ℂ)) X).re
  map_add' W V := funext fun X => by
    rw [show (fun Y => ((W+V) Y : ℂ)) = (fun Y => (W Y : ℂ)) + (fun Y => (V Y : ℂ))
        from funext fun _ => Complex.ofReal_add .., map_add]
    rfl
  map_smul' r W := funext fun X => by
    rw [show (fun Y => ((r • W) Y : ℂ)) = (r : ℂ) • (fun Y => (W Y : ℂ))
        from funext fun _ => Complex.ofReal_mul .., map_smul, Pi.smul_apply, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rfl

public lemma exists_atPort (U : UFrame I) [U.CI] [LinearDisk] [BUP.Law] (s) :
    ∃ p : Port U P.1 (C s), n.AtPort P s p := by
  obtain ⟨d,h⟩ := tide_exit n P s
  obtain ⟨g,hg⟩ := BUP.lift_readings (BUP.matches_ofSeries (portSeries U d))
  let p : Port U P.1 (C s) := ⟨d, g.comp (LinearMap.pi fun _ => pencil n s)⟩
  have step {W k} (r : P.1.Reading W k) :
      p.price.Reading (p.log W) k ∧
        ∀ x : p.K.pre.Obj, Tendsto (fun i => pencil n s W (x.1 i))
          U.f (𝓝 (p.log W (p.K.ob x))) := by
    refine hg (fun _ => pencil n s W) k r.nonneg (fun _ => ?_) (fun _ X => ?_)
    · intro _ _ _ e
      exact congrArg Complex.re (n.isCharge r.cast_charge s 0 e)
    · exact (Complex.abs_re_le_norm _).trans (tide_contract h r.cast_charge r.nonneg
        (fun X => by simpa using r.bound X) X)
  refine ⟨p,h,fun r => (step r).1, fun {W _} r x => ?_⟩
  have im := n.lin_real r.cast_charge (fun _ => rfl) s (z := 0) (fun _ => rfl)
  refine ((((step r).2 x).ofReal).congr (fun i => ?_))
  exact Complex.ext rfl (im _).symm

namespace AtPort

public section

variable [U.CI] [BUP.Law] {n P} {s : Finset α} {p : Port U P.1 (C s)}

lemma valid (h : n.AtPort P s p) : p.Valid := by
  have j (r : P.1.Passive) : p.price.Passive := by
    intro X
    obtain ⟨x,⟨e⟩⟩ := p.has_rep X
    rw [← p.price.Z_iso e]
    refine tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp (p.z_lim x)) ?_
    refine tendsto_const_nhds.congr ?_
    intro i
    dsimp only [Function.comp_apply]
    rw [tide_charge h.snug]
    exact (n.lin_real P.1.isCharge r _ (z := 0) (fun _ => rfl) _).symm
  exact ⟨h.reading, j, fun r => (j r).integer_phase⟩

lemma begins {p : Port U P.1 (C ∅)} (h : n.AtPort P ∅ p) : p.Begins where
  display {F} g ex := by
    have z (X) : p.price.Z (F.obj X) = P.1.Z X := by
      rw [p.price.Z_iso (g X).some]
      refine tendsto_nhds_unique (p.z_lim (p.anchor X)) ?_
      change Tendsto (fun _ => p.delay.Z X) _ _
      rw [tide_charge h.snug, lin_empty]
      exact tendsto_const_nhds
    have r (X a) : p.price.r a (F.obj X) = P.1.r a X := by
      rw [p.price.r_iso _ (g X).some]
      have k := h.snug.test a X
      simp only [tidePrice, price_empty] at k
      rw [tendsto_nhds_unique (p.r_lim (p.anchor X) a)
        (show Tendsto (fun _ => p.delay.r a X) _ _ from tendsto_const_nhds)]
      exact tendsto_nhds_unique k tendsto_const_nhds
    refine Sends.display ⟨?_,?_⟩ ex P.2.regular z
    · intro a X
      rw [sub_zero, P.1.ge_iff_r, p.price.ge_iff_r]
      simp_rw [r]
      exact id
    · intro a X
      rw [add_zero, P.1.low_iff_r, p.price.low_iff_r]
      simp_rw [r]
      exact id
  log_eq r X := by
    have t := h.limit r (p.anchor X)
    rw [lin_empty] at t
    exact Complex.ofReal_injective (tendsto_nhds_unique t tendsto_const_nhds)

end
end AtPort
end Probe.Net
end OAI.NumberTheory.Langlands
