module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Wall
public import OAI.NumberTheory.Langlands.SatMonoReduce
public import OAI.NumberTheory.Langlands.BT.Dimmer
import OAI.NumberTheory.Langlands.BTIntervalCompleteness

/-! # Dimmer of a saturated mono -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

private lemma full {S T : GradeSys} {w : PosReal} (x : S.win w) (y : T.win w)
    (h : rk x = rk y)
    (p : ∀ {a u}, Fits w a u → rk (S.layer a u x) ≤ rk (T.layer a u y))
    {a u} (fit : Fits w a u) :
    rk (S.layer a u x) = rk (T.layer a u y) := by
  have H {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ w) :
      S.cum x c - S.cum x b ≤ T.cum y c - T.cum y b := by
    rcases hbc.eq_or_lt with rfl | hbc
    · simp
    let v : PosReal := ⟨c-b,sub_pos.mpr hbc⟩
    have e : b + v = c := add_sub_cancel ..
    have k : Fits w b v := ⟨hb,e.trans_le hc⟩
    rw [← e, ← S.len_layer_eq k, ← T.len_layer_eq k]
    exact mul_le_mul_of_nonneg_left (p k) v.property.le
  have cum {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ w) : S.cum x b = T.cum y b := by
    have h₁ := H le_rfl hb hb'
    have h₂ := H hb hb' le_rfl
    rw [S.cum_zero, T.cum_zero] at h₁
    rw [S.cum_full, T.cum_full,h] at h₂
    linarith
  apply mul_left_cancel₀ u.property.ne'
  rw [S.len_layer_eq fit, T.len_layer_eq fit,
    cum fit.end_pos.le fit.end_le, cum fit.nonneg fit.start_lt.le]

namespace ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} [LMS.CompletionTheory.{0}] [R.Complete] (v : R.Place)
  {A B : Row R.B} {i : Mor A.bdl.obj B.bdl.obj} (hi : i.SatMono)
  {w : PosReal}

include hi

lemma rk_reach (x : v.Wall A w) :
    Ranked.rk (v.reach i x) = Ranked.rk x := by
  let f : BT.Frame := ⟨0,w⟩
  apply mul_left_cancel₀ f.w.property.ne'
  rw [← len_code v f, ← len_code v f, code_reach]
  let X := v.wallCode f A x
  let Y := ((v.reduce f.lo f.hi).map i).push X
  change v.len Y.obj = v.len X.obj
  rw [len, len, R.deg_iso (Y.incl_monic.iso
    (X.incl_monic.seq (hi.reduce_monic v _ _))
    (by rw [Sb.range_incl, Mor.range_seq, Sb.range_incl]))]

lemma reach_layer {a : ℝ} {u : PosReal} (fit : Fits w a u) (x : v.Wall A w) :
    v.reach i (BTWin.layer a u x) = BTWin.layer a u (v.reach i x) := by
  apply eq_of_le_of_rk_ge (v.reach_layer_le i fit x)
  rw [v.rk_reach hi]
  let := BTMetric.rankCC (v.Total A)
  let := BTMetric.rankCC (v.Total B)
  refine (full (S := BTWin.system (0 : v.Total A)) (T := BTWin.system (0 : v.Total B))
    x (v.reach i x) (v.rk_reach hi x).symm ?_ fit).ge
  intro b s hb
  exact (v.rk_reach hi (BTWin.layer b s x)).ge.trans (rk_mono (v.reach_layer_le i hb x))

def dimmer (hi : i.SatMono) :
    BT.Dimmer (0 : v.Total B) (0 : v.Total A) where
  emb _ := v.reach i
  le_iff {w x y} := by
    let f : BT.Frame := ⟨0,w⟩
    rw [← (v.wallCode f B).le_iff_le, code_reach, code_reach,
      (hi.reduce_monic v _ _).push_le_push, OrderIso.le_iff_le]
  onto {w y} h := by
    let f : BT.Frame := ⟨0,w⟩
    rw [← (v.wallCode f B).le_iff_le, code_reach, map_top, Mor.push_top] at h
    refine ⟨(v.wallCode f A).symm (((v.reduce _ _).map i).pull (v.wallCode f B y)), ?_⟩
    apply (v.wallCode f B).injective
    rw [code_reach, OrderIso.apply_symm_apply, Mor.push_pull, inf_eq_left.mpr h]
  rk_emb x := v.rk_reach hi x
  layer_emb fit x := (v.reach_layer hi fit x).symm

end ArithmeticIntersections.Arith.Place
end OAI.NumberTheory.Langlands
