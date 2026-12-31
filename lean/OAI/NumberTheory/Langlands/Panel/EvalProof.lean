module

public import OAI.NumberTheory.Langlands.Panel.EvalAPI
public import OAI.NumberTheory.Langlands.Panel.EvalMix
public import OAI.NumberTheory.Langlands.RelA.Carry
import OAI.NumberTheory.Langlands.EvalBasic
import OAI.NumberTheory.Langlands.Layout.Align
import OAI.NumberTheory.Langlands.PrefixBand

/-!
# Finite evaluation estimates

An evaluation cutwise models its blockwise score, with cost 17 times layout defect.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Panel

open scoped Ac

variable {C D : Ac.{0}} [Abel C] [Measured C] [Abel D] [Measured D] [LengthComplete D]
variable {Ω ι : Type} (P : Panel Ω C D) {X : C}

def Models (L : Layout X ι) (x : ι → BookPoint Ω) (f : Score2 (Sb (P.J X))) (δ : ℝ) : Prop :=
  (P.J.relMap L.pack).Conveys (P.mix L.split x) f δ

variable [BookAPI]

section
variable [Finite ι]

theorem conveys_mix {Y : C} {S : Split X ι} {T : Split Y ι} {R : RelA X Y}
    (h : R.Blockwise S T) (x : ι → BookPoint Ω) :
    (P.J.relMap R).Conveys (P.mix S x) (P.mix T x) (R.defect (len C)) := by
  constructor
  · intro t
    rw [mixLaw_cut, mixLaw_cut]
    exact P.push_mixedCut_error h _ _
  · intro t
    rw [mixLaw_cut, mixLaw_cut, ← AF.relMap_flip, ← RelA.defect_flip]
    exact P.push_mixedCut_error h.flip _ _

theorem Models.align {δ ε : ℝ} {L M : Layout X ι} {P : Panel Ω C D} {x f}
    (hx : P.Models L x f δ)
    (h : L.Aligns (len C) M ε) :
    P.Models M x f (δ + 2*ε) := by
  obtain ⟨R,hr,hd,he,-⟩ := h.symm
  have q := ((P.conveys_mix hr x).seq hx)
  rw [← P.exactJ.relMap_seq] at q
  apply (q.change (P.J.relMap M.pack)).mono
  rw [P.scales_J.dist₁_eq, RelA.dist₁_comm]
  linarith

theorem evalLaw_map {κ : Type} [Finite κ] (L : Layout X ι) (f : ι → κ) (x) :
    P.eval (L.map f) x = P.eval L (x ∘ f) := by
  change (P.J.relMap L.pack).carry (P.mix (L.split.map f) x) = _
  rw [mixLaw_map]; rfl

end

omit [BookAPI] [LengthComplete D] in
theorem pack_fee_le {L : Layout X ι} {η : ℝ} (h : L.Fine η) :
    (P.J.relMap L.pack).defect (len D) ≤ 1000 * η ^ 4 :=
  (P.scales_J.defect_eq _).le.trans (h.defect.trans (by linarith [show 0 ≤ η ^ 4 by positivity]))

variable [SplitAPI] [Finite Ω] [Nonempty Ω]
variable {η A : ℝ}

section
variable [Finite ι]

theorem models_eval (L : Layout X ι) (x) :
    P.Models L x (P.eval L x) (17 * L.defect (len C)) := by
  obtain ⟨_,h⟩ := P.mixLaw_exists_thin L.split x
  simpa [Models, Layout.defect, eval, P.scales_J.defect_eq] using
    (P.J.relMap L.pack).conveys_carry h

theorem conveys_eval {L : Layout X ι} (hL : L.Fine η) (x) :
    (P.J.relMap L.pack).Conveys (P.mix L.split x) (P.eval L x) (1000 * η ^ 4) :=
  (P.models_eval L x).mono (by linarith [hL.defect, show 0 ≤ η^4 by positivity])

omit [BookAPI] [SplitAPI] [Finite ι] in
theorem fine_mass {r : ℝ} {L : Layout X ι} (hL : L.Fine r) :
    Real.sqrt (len C L.obj) ≤ 5 := by
  apply (Real.sqrt_le_left (by norm_num)).mpr
  have hd := hL.defect_le_one
  unfold Layout.defect at hd
  linarith [L.pack.src_le_defect (len C), L.pack.rank_le_tgt (len C), hL.size]

theorem thin_layout_mix {L : Layout X ι} (hL : L.Fine η)
    {x} (hx : P.Calm x A) :
    (P.mix L.split x).Thin (5 * A) :=
  P.mixLaw_thin _ hx (by norm_num) (fine_mass hL)

theorem thin_eval {L : Layout X ι} (hL : L.Fine η) {x} (hx : P.Calm x A) :
    (P.eval L x).Thin (1000*A) := by
  have hd := (P.scales_J.defect_eq L.pack).le.trans hL.defect_le_one
  exact ((P.J.relMap L.pack).thin_carry hd (P.thin_layout_mix hL hx)).mono (by linarith [hx.1])

theorem taper_eval {L : Layout X ι} (hL : L.Fine η) {x} (hx : P.Calm x A) :
    (P.eval L x).Taper η (1000*A) :=
  (P.thin_eval hL hx).taper hL.pos

theorem taper_mix {L : Layout X ι} (hL : L.Fine η) {x} (hx : P.Calm x A) :
    (P.mix L.split x).Taper η (1000*A) :=
  ((P.thin_layout_mix hL hx).mono (by linarith [hx.1])).taper hL.pos

theorem close_eval {L : Layout X ι} (hL : L.Fine η) {x} (hx : P.Calm x A)
    {δ} {z} (h : P.Models L x z δ) (hd : δ ≤ 1000 * η ^ 4)
    (hz : z.Taper η (1000*A)) :
    dist z (P.eval L x) ≤ evalConst * η * A := by
  apply ((h.mono hd).close (P.conveys_eval hL x) (P.pack_fee_le hL) hL.pos
    hz (P.taper_eval hL hx)).trans
  unfold evalConst
  linarith [mul_nonneg hL.pos.le hx.1]

private theorem eval_align {L M : Layout X ι} (hL : L.Fine η) (hM : M.Fine η)
    (h : L.Aligns (len C) M (η^4)) {x} (hx : P.Calm x A) :
    dist (P.eval L x) (P.eval M x) ≤ evalConst * η * A :=
  P.close_eval hM hx ((P.models_eval L x).align h)
    (by linarith [hL.defect, show 0 ≤ η^4 by positivity]) (P.taper_eval hL hx)

end

omit [Finite Ω] [Nonempty Ω] [BookAPI] [SplitAPI] in
private theorem eval_split (S : Split X ι) (x) : P.eval S.layout x = P.mix S x := by
  change (P.J.relMap (RelA.refl X)).carry _ = _
  erw [AF.relMap_refl, RelA.carry_refl]; rfl

set_option backward.isDefEq.respectTransparency.types false in
private theorem evalSpec_aux : P.EvalSpec where
  map := P.evalLaw_map
  split_const S x := by rw [P.eval_split, mixLaw_const]
  zero L _ h := by rw [eval, mixLaw_zero _ _ h, RelA.carry_zero]
  dilate_eq L _ _ _ h := by
    unfold eval
    rw [← RelA.carry_dilate, mixLaw_dilate _ _ h]
  mix_ge := P.mixLaw_iSup
  split := P.eval_split
  mix_dist_add := P.mixLaw_dist_add
  mix_pair := P.mixLaw_pair
  ge_eval L x t := by
    simp only [eval, RelA.carry_ge, RelA.carryRadius, P.scales_J.defect_eq, Layout.defect]
    split_ifs <;> rfl
  thin h _ _ hx := P.thin_eval h hx
  refines hL hM h _ _ hx := by
    rw [← evalLaw_map]
    exact P.eval_align (hL.map _) hM h hx
  dist_error hL _ _ _ hx hy := by
    rw [← mixLaw_dist, Real.sqrt_sq dist_nonneg, abs_sub_comm]
    apply ((P.conveys_eval hL _).error_dist (P.conveys_eval hL _)
      (P.pack_fee_le hL) hL.pos (P.taper_mix hL hx) (P.taper_eval hL hx)
      (P.taper_mix hL hy) (P.taper_eval hL hy)).trans
    unfold evalConst; linarith [mul_nonneg hL.pos.le hx.1]
  pair_error hL _ _ _ _ hx hy := by
    rw [← mixLaw_pair, abs_sub_comm]
    apply ((P.conveys_eval hL _).error_pair (P.conveys_eval hL _)
      (P.pack_fee_le hL) hL.pos hL.one (P.taper_mix hL hx) (P.taper_eval hL hx)
      (P.taper_mix hL hy) (P.taper_eval hL hy)).trans
    unfold evalConst
    linarith [mul_nonneg (mul_nonneg hL.pos.le hx.1) hy.1]
  add_error hL _ _ _ _ hx hy hz := by
    rw [← mixLaw_dist_add_left, Real.sqrt_sq dist_nonneg, abs_sub_comm]
    apply ((P.conveys_eval hL _).error_add (P.conveys_eval hL _) (P.conveys_eval hL _)
      (P.pack_fee_le hL) hL.pos (P.taper_mix hL hx) (P.taper_eval hL hx)
      (P.taper_mix hL hy) (P.taper_eval hL hy)
      (P.taper_mix hL hz) (P.taper_eval hL hz)).trans
    unfold evalConst; linarith [mul_nonneg hL.pos.le hx.1]

theorem evalAPI_of_panel : EvalAPI where
  spec P := evalSpec_aux P

section Grade

variable {κ : Type} [Fintype κ] [LinearOrder κ]
variable {Y : C}

variable [Finite ι]

omit [SplitAPI] [Finite Ω] [Nonempty Ω] in
private theorem grade_models (G : Grading X Y κ)
    {L : Layout X ι} {M : Layout Y ι} {δ ε : ℝ}
    (hc : G.Copies (len C) L M ε)
    {x f} (hx : P.Models L x f δ) :
    P.Models M x ((P.exactJ.gradingMap G).rankMono.mapScore2 f) (δ + 5*ε) := by
  obtain ⟨_,_,S,T,H,R,h,hd,hx',hy'⟩ := hc
  let g := (P.exactJ.gradingMap G).rankMono.mapScore2 f
  have h₁ : (P.J.relMap R).Conveys (P.mix S x) f (δ+2*ε) := hx.align hx'
  have hm : (P.exactJ.gradingMap H).rankMono.mapScore2 (P.mix S x) = P.mix T x := by
    refine Score2.ext (funext fun t => ?_)
    rw [Grading.ge_mapScore2, mixLaw_cut, mixLaw_cut, P.gr_mixedCut h]
  have h₂ : P.Models ⟨_,T,H.grRel G R⟩ x g (δ+3*ε) := by
    have q := h₁.grade (P.exactJ.gradingMap H) (P.exactJ.gradingMap G)
    rw [hm, ← P.exactJ.relMap_grRel, P.scales_J.defect_eq] at q
    exact q.mono (by linarith)
  exact (h₂.align hy'.symm).mono (by linarith)

end Grade

theorem copyAPI_of_panel : CopyAPI where
  error P _ _ _ _ _ G η A L M x hL hM hc hx z hz := by
    let H := P.exactJ.gradingMap G
    have he : z = H.rankMono.mapScore2 (P.eval L x) := by
      refine Score2.ext (funext fun t => ?_)
      rw [H.ge_mapScore2]
      exact hz t
    rw [he]
    apply P.close_eval hM hx
      (P.grade_models G hc (P.models_eval L x))
      _ (grade_taper H (P.taper_eval hL hx))
    linarith [hL.defect, show 0 ≤ η^4 by positivity]

end OAI.NumberTheory.Langlands.Panel
