module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Polygon
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.WitAdd
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.LabelHeat
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.SparseHeat

/-! # Coherence of polygon heaters -/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Bose Tensor

open Filter Topology Thermal Classical

variable {K : Type} [Field K] {T : Thermal K} {A B : Row Wires}

set_option backward.isDefEq.respectTransparency.types false in
/-- Every partially defined letter-permutation in the chosen bases
is free between polygon heaters (in both variance directions).
The small discrepancy in centering vanishes upon rescaling. -/
private lemma atom [SheetAPI] (P : Body)
    (a : T.Scenario) (f : Mor A.obj B.obj) (h : A.Same B)
    (hf : ∀ᶠ n in u.f, Partial (f.wireMat n)) :
    a.Wit (T.polygon A P) f (T.polygon B P) := by
  have hn : ∀ᶠ i in omega.f, ∀ z ∈ P.base, ‖z‖ ≤ Real.sqrt i.s :=
    P.base.eventually_all.mpr fun _ _ => (Real.tendsto_sqrt_atTop.comp tendsto_s).eventually
      (eventually_ge_atTop _)
  let b := P.width * (Real.log B.dim - Real.log A.dim) / 2
  refine ⟨(fun i => |b| / i.s), tendsto_const_nhds.div_atTop tendsto_s, ?_⟩
  filter_upwards [tendsto_n.eventually hf, bg_card A,bg_card B,hn,
    sites_cover (fun _ _ => P.base)] with i hi ha hb hn hc
  have hs : P.base ⊆ i.sites := fun z hz => hc _ hz (hn z hz)

  have he := bg_eq h i
  rw [mul_div_cancel₀ _ i.s_pos.ne']
  have bd : b ≤ |b| := le_abs_self _
  have bd' : -b ≤ |b| := neg_le_abs _
  have hne : P.base.Nonempty := ⟨_,P.zero_mem_base⟩
  constructor
  · refine Link.shift_labels (a.law i).toLaw (a.side i) (T.integral_over _ _ _)
      hi.mulVec_mul hne hs (abs_nonneg _) ?_
    rw [ha,hb,he]
    dsimp [b] at *
    linarith
  · refine Link.shift_labels (a.law i).toLaw (a.side i) (fun _ _ => T.integral_over ..)
      hi.transpose.mulVec_mul hne hs (abs_nonneg _) ?_
    rw [ha,hb,he]
    dsimp [b] at *
    linarith

variable (g : PolygonRawLaw T) (M : Model T) (P : Body)
include g

section

variable [SheetAPI] [ClearAPI]

private lemma free (a : T.Scenario) (f : Mor A.obj B.obj) (h : A.Same B) :
    a.Wit (T.polygon A P) f (T.polygon B P) :=
  Scenario.wit_thin _ h (g.good ..).supported (g.good ..).supported
    (fun _ => atom P a _ h)

variable [ThreadAPI]

private lemma act (e : A.Iso B) :
    M.sys.act e (M.poly A P) = M.poly B P :=
  M.pt_act_of_wi (g.good ..) (g.good ..) _ fun a =>
    ⟨free g P a _ e.same, free g P a _ e.same.symm⟩

private lemma sum (h : A.Same B) :
    M.poly h.sum P = M.sys.sum h (M.poly A P) (M.poly B P) := by
  unfold Model.poly
  have x := g.good A P
  have y := g.good B P
  have z := g.good h.sum P
  rw [← M.pt_sum x y]
  apply M.pt_eq_of_wi z (x.sum y h)
  intro a
  have l : A.Same h.sum := .rfl
  have r := h.symm.trans l
  exact Scenario.wi_bip h _ x.supported y.supported z.supported
    (free g P a _ l) (free g P a _ r)
    (free g P a _ l.symm) (free g P a _ r.symm)

end

variable [ThreadAPI]

omit [ThreadAPI] in
private lemma mul :
    M.poly (A*B) P = M.sys.mul (M.poly A P) (M.poly B P) := by
  unfold Model.poly
  rw [← M.pt_mul (g.good ..) (g.good ..),polygon_mul]

private lemma clip (C D : Codec)
    (e : Lab.Gate (C.mul D).lab (C.mul D).lab)
    (he : ∀ x, (e x).1 = x.1) :
    let z := M.sys.mul (M.poly C.row P) (0 : M.sys D.row)
    M.sys.act (Codec.act _ _ e) z = z := by
  dsimp only
  unfold Model.poly
  have x := g.good C.row P
  have y : (0 : T.Raw D.row).Good := Raw.good_zero
  erw [← M.pt_zero, ← M.pt_mul x y, ← M.pt_act (x.mul y)]
  refine M.pt_congr_dn ((x.mul y).act _) (x.mul y) ?_
  obtain ⟨t, track, ht⟩ := Codec.impl _ _ e
  obtain ⟨s, hs⟩ := Codec.has_rep _ _ e.symm
  have : ∀ n, Nonempty ((C.mul D).row.obj.Raw n) := (C.mul D).row.wire_counts.nonempty
  have pr : ∀ᶠ n in u.f, ∀ i, (t n i).1 = i.1 :=
    u.eventually_forall.mpr fun i => C.cls_eq.mp (calc
      _ = (e _).1 := congrArg Prod.fst (ht i)
      _ = _ := he _)
  filter_upwards [over_track K track, tendsto_n.eventually pr,
    tendsto_n.eventually (ht.left_inv hs e.symm_apply_apply),
    tendsto_n.eventually (hs.left_inv ht e.apply_symm_apply)] with i hi k l r tag
  let perm : Equiv.Perm (C.row.Raw i.n × D.row.Raw i.n) := ⟨t _,s _,l,r⟩
  simp only [Raw.act]
  erw [hi]
  exact send_clip _ P.zero_mem_base perm k _



private lemma tri {a b : Lab kit} (e : Lab.Gate (a.prod b) (a.prod b))
    (he : ∀ x y, (e (x,y)).1 = x) :
    let z := M.sys.act (joinIso a b) (M.sys.mul (M.poly (register a) P) 0)
    M.sys.act (gate e) z = z := by
  let C := (codec a).mul (codec b)
  let e' : Lab.Gate C.lab C.lab := e
  have k : (joinIso a b).trans (gate e) =
      (Codec.act C C e').trans (joinIso a b) :=
    ((mImpl _ _).seq (gImpl e)).unique ((Codec.impl C C e').seq (mImpl a b))
  dsimp only
  erw [← M.sys.act_trans, k, M.sys.act_trans]
  exact congrArg (M.sys.act (joinIso a b)) (clip g M P (codec a) (codec b) e' (fun _ => he _ _))

public theorem polyLaw_of_raw [SheetAPI] [ClearAPI] : PolygonLaw M where
  act e P := act g M P e
  sum h P := sum g M P h
  mul _ _ P := mul g M P
  triangular e he P := tri g M P e he

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
