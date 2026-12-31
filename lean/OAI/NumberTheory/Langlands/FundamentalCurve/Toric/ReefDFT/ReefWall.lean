module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.LoadOC
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.ReefDFT.ReefJet
public import OAI.NumberTheory.Langlands.NumberField.InfinitePlace.Arch
public import OAI.NumberTheory.Langlands.OC.MatBasic

/-!
# Placing rows in local windows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

namespace ReefDFT

open Langlands

open Langlands.OC Filter _root_.NumberField
open scoped Langlands.Ac

variable {s : Scale} {X Y : Space s} {F : LField} {v : InfinitePlace F}
  (hv : v.IsComplex)

def out (hv : v.IsComplex) : ℂ →+* v.Comp :=
  (v.complexCompEquiv hv).symm.toAlgEquiv.toRingHom

lemma out_eq (x : v.Comp) : out hv (v.compEmbedding x) = x := by
  rw [← v.complexCompEquiv_apply hv]
  exact (v.complexCompEquiv hv).symm_apply_apply _

lemma out_emb (x : F) : out hv (v.embedding x) = algebraMap F _ x := by
  rw [← v.compEmbedding_algebraMap, out_eq]

lemma out_norm (z : ℂ) : ‖out hv z‖ = ‖z‖ := by
  obtain ⟨x,rfl⟩ := v.surjective_compEmbedding hv z
  rw [out_eq, ← dist_zero_right, ← dist_zero_right, ← map_zero v.compEmbedding,
    v.isometry_compEmbedding.dist_eq]

lemma out_atMost {M : Mat X Y ℂ} {c} (h : M.AtMost c) :
    (M.map (out hv)).AtMost c :=
  fun r hr => (h r hr).mono fun _ g y x => (out_norm hv _).le.trans (g y x)

variable {A : ℝ} {m : ℕ}

lemma out_rise (t) (z : F) :
    (rise s A t (v.embedding z)).map (out hv) = (rise s A t z).atPlace v.toPlace := by
  rw [Mat.atPlace, rise_map, rise_map, out_emb]

variable [WinAPI] {B : Base} (r : Realization s B)

def curtain (hv : v.IsComplex) (ha : 2*(m:ℝ) ≤ A) : Wall (B.place F v.toPlace) (shelf r A) where
  Block := Fin m
  dst _ := shelf r (breadth A m)
  row q := r.win v.toPlace (-1) 1 (bin s A) (bin s (breadth A m))
    ((rwMtx s A q).map (out hv))
  back q := r.win v.toPlace (-1) 1 (bin s (breadth A m)) (bin s A)
    ((bkMtx s A q).map (out hv))
  self q := by
    have g := r.win_law v.toPlace (-1) 1
    rw [← g.seq (bin s (breadth A m)) (bin s A) (bin s (breadth A m)) rfl rfl
      (out_atMost hv (bk_norm s A _)) (out_atMost hv (rw_norm s A _)),
      ← Mat.map_seq, ← g.id]
    symm
    refine g.congr _ _ rfl ?_ ?_
    · exact Mat.atMost_ofFn _
    refine (Mat.atMost_zero _).congr ?_
    filter_upwards [bk_rw s ha q q] with i h
    rw [Pi.sub_apply, Mat.map_apply, Mat.seq_apply, h, ite_eq_left rfl, Mat.id_apply]
    simp
  other {q t} h := by
    have g := r.win_law v.toPlace (-1) 1
    rw [← g.seq (bin s (breadth A m)) (bin s A) (bin s (breadth A m)) rfl rfl
      (out_atMost hv (bk_norm s A _)) (out_atMost hv (rw_norm s A _)),
      ← Mat.map_seq]
    apply g.zero _ _ rfl
    refine (Mat.atMost_zero _).congr ?_
    filter_upwards [bk_rw s ha t q] with i hi
    rw [Mat.map_apply, Mat.seq_apply, hi, ite_eq_right (Ne.symm h)]
    simp

lemma curtain_mass [RawAPI] [B.Valid] (ha : 2*(m:ℝ) ≤ A) (hm : 0 < m) :
    (curtain r hv ha).mass = A - 2*m := by
  have hb : 0 ≤ breadth A m := div_nonneg (by linarith) (by positivity)
  unfold Wall.mass
  change (∑ _q : Fin m, (shelf r (breadth A m)).rank) = _
  simp [rank_shelf, hb]
  unfold breadth
  field_simp

lemma curtain_off (ha : 2*(m:ℝ) ≤ A)
    {t b : ℝ} (ht : 0 ≤ t) (hb : 0 ≤ b) (h : m * Real.exp (-b) ≤ 1/1000)
    (z : F) (hz : ‖v.embedding z‖ = 1) (q : Fin m)
    (hf : 1000/m < dist (v.embedding z) (phase m q)) :
    Off r (bin s t) (bin s A) v.toPlace (spray A t b)
      (rise s A t z) ((curtain r hv ha).row q) := by
  refine ⟨bin s (breadth A m), _, rfl, out_atMost hv (rw_norm s A q), ?_,
    aid _, (Mor.seq_aid _).symm⟩
  rw [← out_rise hv, ← Mat.map_seq]
  exact out_atMost hv (far s ha ht hb q hz hf h)
end ReefDFT
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
