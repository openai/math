module

import OAI.NumberTheory.Langlands.PlacesBasic

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.ReefDFT.ReefScale
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Global

/-!
# Rising to packets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

namespace ReefDFT

open Langlands

open Langlands.OC Filter _root_.NumberField Polynomial
open scoped Langlands.Ac

variable (s : Scale) {A t b : ℝ} {F : LField}

lemma rise_map {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) (z : R) :
    (rise s A t z).map σ = rise s A t (σ z) := by
  funext i
  rw [Mat.map_apply, rise, inject_map, map_one]
  rfl

lemma rise_paid (hA : 0 ≤ A) (ht : 0 ≤ t) (hb : 0 ≤ b)
    {z : F} (hz : ∀ v : Place F, v.abv z = 1) :
    Paid (rise s A t z) (archFee (spray A t b)) := by
  have hf (v : FinPlace F) i y x : v.toPlace.abv (rise s A t z i y x) ≤ 1 := by
    rw [rise, inject, Matrix.of_apply, one_mul, taylor_pow, taylor_X, coeff_X_add_C_pow,
      map_mul, map_pow, hz, one_pow, one_mul]
    exact v.isNonarchimedean.apply_natCast_le_one (by simp) (by simp)
  refine ⟨rfl, archFee_finite _, Place.eventually_iff_finite.mpr (.of_forall hf), ?_⟩
  rintro (v|v) r hr
  · change 0 < r at hr
    exact .of_forall fun i y x => (hf v i y x).trans (Real.one_le_exp (by positivity))
  · have e (x) : ‖v.embedding x‖ = v.toPlace.abv x := v.norm_embedding_eq x
    have ev := rise_norm s ((e z).trans (hz _)) hA ht hb r hr
    rw [← rise_map] at ev
    exact ev.mono fun i hi y x => (e _).ge.trans (hi y x)

open Langlands.ArithmeticIntersections.Toric (DyadRoot)

variable {s} [RawAPI] {B : Base} [B.Valid] (r : Realization s B)

lemma rise_range {z : DyadRoot} (hz : DyadRoot.Over z F)
    (ht : 0 ≤ t) (h : t ≤ A) :
    (r.map (bin s t) (bin s A) (rise s A t (unitAt F z))).range =
      (axes r A).pkt (.ofDyad z) t := by
  let P := gLect r F
  let u := unitAt F z
  have hu (v : Place F) : v.abv u = 1 := hz.abv_eval' v.abv
  have ok := (rise_paid s (ht.trans h) ht le_rfl hu).adm
  let f := P.mp (bin s t) (bin s A) (rise s A t u)
  have ker : f.ker = ⊥ := by
    have k := P.ker_factor (bin s t) (bin s A) (bin s t)
      (B := .id _) ok (rise_paid s ht (ht.trans h) le_rfl
        (z := -u) (fun v => by rw [AbsoluteValue.map_neg, hu])).adm
      (by
        filter_upwards [wid_le s h] with i hi
        rw [Mat.id_apply, Mat.seq_apply]
        exact (cancel u _ _ hi (one_mul _)).symm)
    rw [P.id] at k
    simpa using k
  refine P.eq_of_le (X := bin s A) ?_ ?_
  · rw [pkt_jet (P := .ofDyad z) (F := F) r (by simpa), xy_dyad, jet, max_eq_left ht, Mor.range_le_ker_iff]
    refine P.comp_zero (bin s t) (bin s A) (bin s _) ok (fair_lin _).adm ?_
    filter_upwards [wid_sub s A ht] with i hi
    exact short_zero u _ hi
  · have e := P.len_range_ker f
    rw [ker, P.bottom, add_zero] at e
    refine e.trans ?_
    change 1 * (line s t).rank = B.R.rank ((axes r A).pkt (.ofDyad z) t).obj
    rw [line_rank, one_mul, rank_pkt, min_eq_right (by gcongr)]
end ReefDFT
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
