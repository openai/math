module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium.PodiumEcho
import OAI.NumberTheory.Langlands.FareUtil

/-! The extracted score satisfies settlement inequalities. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium

open Langlands
open Langlands.DG Lab _root_.Filter Topology

variable {V : Podium} {K : Key} {inp : ℂ → Fare} {vol η : ℝ} {s : Score}
  {I : Type} {l : Filter I} [l.NeBot] {w : I → V.C.Obj} {X : Diag seq V.C}

theorem Echoes.ok (e : Echoes l K vol w s) (read : Readout l K vol inp w X)
    (v : V.Valid K η) (o : V.Open K) (hv : 0 < vol) :
    s.OK K inp η where
  deg_Z := e.slip.degree
  deg_X := (e.panel .X).degree
  deg_Y := (e.panel .Y).degree
  balance a b ha h1 := by
    obtain ⟨_,slots⟩ := o .X
    obtain ⟨q,-,rfl,rfl,sq,-⟩ := slots a b ha
    obtain ⟨Y,_,_,rx⟩ := read q sq
    have t := (rx.due sq (z := Complex.I) (by simp)).fare_m
    have h := le_of_tendsto_of_tendsto
      (((e.panel .X).eval q.a q.b).sub ((e.panel .Y).eval q.a q.b)).norm
      (t.const_mul η) (.of_forall fun i => v.balance _ _ _ ha h1)
    rw [Price.fare_m] at h
    have k : 0 < vol * (q.a:ℝ)^K.d := by positivity
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos k] at h
    refine le_of_mul_le_mul_left ?_ k
    refine (h.trans (mul_le_mul_of_nonneg_left (rx.mass h1) v.nonneg)).trans_eq ?_
    rw [Fare.smul_m]
    ring

lemma Width.rates {a b : ℝ} {z : ℂ} {g : Fare}
    (h : Width K a z.im (vol • inp (K.source a b z)) g)
    (hv : 0 < vol) (ha : 0 < a)
    (e : g.Z = (vol * a^K.d) • ev s.Z a (b-z)) :
    s.Rates K inp a b z ((vol * a^K.d)⁻¹ • g) := by
  have k : 0 < vol * a^K.d := by positivity
  refine ⟨by rw [Fare.smul_Z,e,inv_smul_smul₀ k.ne'],?_,?_,?_,?_⟩
  · intro r hr
    refine le_of_mul_le_mul_left ?_ k
    rw [← abs_of_pos k, ← Real.norm_eq_abs, ← norm_smul]
    rw [Real.norm_eq_abs, abs_of_pos k, smul_sub, Fare.smul_Z,
      smul_inv_smul₀ k.ne', mul_comm vol, mul_smul, ← Fare.smul_Z,
      Complex.real_smul]
    refine (h.charge r hr).trans_eq ?_
    rw [Fare.smul_m]; ring
  · intro p hp
    rw [Fare.smul_ge _ _ (inv_pos.mpr k)]
    apply h.ge
    rwa [Fare.smul_ge _ _ hv]
  · intro r hr p hp
    rw [Fare.smul_low _ _ (inv_pos.mpr k)]
    apply h.low r hr
    rwa [Fare.smul_low _ _ hv]
  · intro r hr
    rw [Fare.smul_m, inv_mul_le_iff₀ k]
    refine (h.mass r hr).trans_eq ?_
    rw [Fare.smul_m]; ring

theorem Readout.settled (read : Readout l K vol inp w X)
    (v : V.Valid K η) (o : V.Open K) (hv : 0 < vol) (inter : Interpolation) :
    V.Settled K vol η X inp := by
  obtain ⟨s,e⟩ := read.echoes v o hv inter
  refine ⟨s,e.ok read v o hv,fun q sq => ?_⟩
  obtain ⟨Y,u,h,rx⟩ := read q sq
  have ha : 0 < (q.a:ℝ) := by exact_mod_cast sq.pos
  refine ⟨Y,u,h,fun z hz => (rx.width z hz).rates hv ha ?_,?_⟩
  · push_cast
    exact tendsto_nhds_unique (rx.slip sq v hz) (e.slip.eval _ _)
  · push_cast
    rw [tendsto_nhds_unique (rx.panel sq) ((e.panel q.side).eval _ _),
      inv_smul_smul₀ (by positivity)]

end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium
