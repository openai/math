module

public import OAI.NumberTheory.Langlands.LatticeModifications.EaglePath
public import OAI.NumberTheory.Langlands.LatticeModifications.Feather

/-!
# Universal horizontal clearance

The leg width constraints are the positive orthant in panel-gap
coordinates. This allows a sharp universal choice of rent vector:
request gap twice the reciprocal speed on each panel.

Uniform overhead for pricing any chamber palette only needs
the monic budget and reserve bounds. Indeed each horizontal panel fee
can be paid from the reference width up to that panel's speed times
the budget. Applying the corresponding panel-gap functional shows
the reference gap itself is large enough to pay for aperture.

This avoids compactness and an extra geometry constant.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

variable {n : ℕ} {α : Type}

def panelGapLinear (p : ℕ) : (Fin n ⊕ α → ℝ) →ₗ[ℝ] (Fin n ⊕ α → ℝ) where
  toFun := panelGap p
  map_add' w z := by
    funext j
    rcases j with i|i
    · simp only [Pi.add_apply,panelGap,legGap,Function.comp_apply]
      split <;> ring
    · rfl
  map_smul' t w := funext (panelGap_smul w t)

variable {p : ℕ}

lemma inBand_iff_panelGap_pos (hp : 1 < p) (w : Fin n ⊕ α → ℝ) :
    InBand p w ↔ ∀ j, 0 < panelGap p w j := by
  refine ⟨InBand.panelGap_pos, fun h => ?_⟩
  cases n with
  | zero =>
    exact ⟨fun | .inl i => Fin.elim0 i | .inr j => h (.inr j),
      fun {i} => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n =>
    have mo : StrictMono (w ∘ Sum.inl) := Fin.strictMono_iff_lt_succ.mpr fun i => by
      have g := h (.inl i.castSucc)
      rw [panelGap,legGap,dite_eq_left (by exact Nat.succ_lt_succ i.isLt)] at g
      exact sub_pos.mp g
    have hp' : (1 : ℝ) < p := by exact_mod_cast hp
    have ratio (a b : Fin (n+1)) : w (.inl a) < p * w (.inl b) := by
      have g := h (.inl (Fin.last n))
      rw [panelGap,legGap,dite_eq_right (by simp)] at g
      have g' : w (.inl (Fin.last n)) < p * w (.inl 0) := sub_pos.mp g
      exact lt_of_le_of_lt (mo.monotone (Fin.le_last a)) (g'.trans_le
        (mul_le_mul_of_nonneg_left (mo.monotone (Fin.zero_le b)) (by positivity)))
    refine ⟨?_,mo,ratio⟩
    rintro (i|i)
    · by_contra! neg
      exact (ratio i i).not_ge (by simpa using mul_le_mul_of_nonpos_right hp'.le neg)
    · exact h (.inr i)

lemma panelGap_surjective [Finite α] (hp : 1 < p) :
    Function.Surjective (panelGap p (n := n) (α := α)) := by
  change Function.Surjective (panelGapLinear p)
  apply LinearMap.surjective_of_injective
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  let v (j : Fin n ⊕ α) : ℝ := principalWidth j
  have hv : InBand p v := inBand_principalWidth hp
  funext j
  change w j = 0
  by_contra ne
  let t := v j / w j
  have e : panelGap p (v - t • w) = panelGap p v := by
    change panelGapLinear p _ = panelGapLinear p _
    rw [map_sub,map_smul,hw,smul_zero,sub_zero]
  have b := (inBand_iff_panelGap_pos hp (v - t • w)).mpr (e.symm ▸ hv.panelGap_pos)
  simpa [t,div_mul_cancel₀ _ ne] using b.pos j

lemma one_le_abs_panelGap (hp : 1 < p) (w : Fin n ⊕ α → ℝ)
    (i) (hi : w i = 1) (hj : ∀ j, j ≠ i → w j = 0) :
    1 ≤ |panelGap p w i| := by
  rcases i with i | i
  · rw [panelGap,legGap]
    split
    · rename_i h
      have ne : (⟨_, h⟩ : Fin n) ≠ i :=
        ne_of_gt (show i.val < i.val + 1 from Nat.lt_succ_self _)
      rw [Function.comp_apply, Function.comp_apply, hi, hj _ (by simpa)]
      simp
    · rw [Function.comp_apply, Function.comp_apply, hi]
      by_cases hi' : i.val = 0
      · have h : 0 < n := hi' ▸ i.isLt
        rw [show (⟨0,h⟩ : Fin n) = i from Fin.ext hi'.symm, hi,mul_one]
        refine le_trans ?_ (le_abs_self _)
        rw [le_sub_iff_add_le]
        exact_mod_cast hp
      rw [hj _ (by intro e; exact hi' (congrArg Fin.val (Sum.inl.inj e.symm)))]
      simp
  · simp [panelGap,hi]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Wall ClockData PeakWidth Supply PIT _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab

private lemma lift_span {Leg : Type} (c : ClockData Leg) (w : c.Panel → ℝ) :
    ∃ z, c.span z = w := by
  let z : c.Jump → ℝ
    | ⟨.inl i,_⟩ => w (.inl i) / 2
    | ⟨.inr i,j⟩ => if (j:ℕ) = 0 then 0 else w (.inr i)
  refine ⟨z,?_⟩
  funext j
  rcases j with i|i
  · rw [c.span_inl]
    exact add_halves _
  · rw [c.span_inr]
    exact sub_zero _

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
variable {p : Nat.Primes} {l : S.Scope p} (s : Spire l)

namespace Spire

def panelRoom (i : S.clock.Panel) : (S.clock.Panel → ℝ) →ₗ[ℝ] ℝ :=
  let e := (s.q.arr false).panelEquiv
  ((LinearMap.proj (e.symm i)).comp (panelGapLinear p)).comp
    (LinearMap.pi fun j => LinearMap.proj (e j))

lemma panelRoom_span (i v) : s.panelRoom i (S.clock.span v) = s.gap v i := rfl

lemma band_iff (v) : s.band v ↔ ∀ i, 0 < s.gap v i :=
  (inBand_iff_panelGap_pos p.2.one_lt _).trans
    ((s.q.arr false).panelEquiv.symm.forall_congr_right.symm)

lemma gap_surjective : Function.Surjective s.gap := by
  intro g
  let e : _ ≃ S.clock.Panel := (s.q.arr false).panelEquiv
  obtain ⟨w,hw⟩ := panelGap_surjective p.2.one_lt (g ∘ e)
  obtain ⟨z,hz⟩ := lift_span S.clock (w ∘ e.symm)
  have ew : S.clock.span z ∘ e = w := by rw [hz]; ext; simp
  refine ⟨z,funext fun i => ?_⟩
  change panelGap p (S.clock.span z ∘ e) (e.symm i) = _
  rw [ew,hw,Function.comp_apply,e.apply_symm_apply]

lemma one_le_abs_panelRoom (i) : 1 ≤ |s.panelRoom i (Pi.single i 1)| := by
  let e : _ ≃ S.clock.Panel := (s.q.arr false).panelEquiv
  apply one_le_abs_panelGap p.2.one_lt ((Pi.single i 1 : S.clock.Panel → ℝ) ∘ e)
    (e.symm i)
  · simp
  · intro j h
    have : e j ≠ i := by rwa [Ne,← e.eq_symm_apply]
    simp [this]

end Spire

namespace PeakRent

/-- Universal clearance rent. -/
def standard (k : ℝ) : PeakRent s :=
  ⟨(s.gap_surjective (fun i => 2 / s.w i)).choose,k⟩

lemma gap_standard (k i) : s.gap (standard s k).v i = 2 / s.w i :=
  congrFun (s.gap_surjective _).choose_spec i

variable {s} (hs : s.Sane)
include hs

lemma standard_valid {k : ℝ} (hk : 0 < k) : (standard s k).Valid := by
  refine ⟨hk,(s.band_iff _).mpr fun i => ?_,fun i => ?_⟩
  · rw [gap_standard]
    exact div_pos (by norm_num) (hs.native.pos _)
  · rw [gap_standard,mul_div_cancel₀ _ (hs.native.pos _).ne']

lemma standard_wide_iff (k z) :
    (standard s k).Wide z ↔
    0 < ap z ∧ ap z < k * mx z ∧ ap z < k * my z ∧
    ∀ i, 2 * ap z < s.gap (total z) i * s.w i := by
  have e (i) :
      0 < s.gap (total z - ap z • (standard s k).v) i ↔
      2 * ap z < s.gap (total z) i * s.w i := by
    rw [← s.panelRoom_span,map_sub,map_smul,map_sub,map_smul,
      s.panelRoom_span,s.panelRoom_span,gap_standard,smul_eq_mul,
      ← mul_div_assoc,mul_comm (ap z),sub_pos,div_lt_iff₀ (hs.native.pos i)]
  constructor
  · intro h
    exact ⟨h.pos,h.x,h.y,fun i => (e i).mp ((s.band_iff _).mp h.band i)⟩
  · rintro ⟨a,b,c,d⟩
    exact ⟨a,b,c,(s.band_iff _).mpr fun i => (e i).mpr (d i)⟩

end PeakRent

namespace Feather

variable {s} {F G J : Face} (f : Feather s F)

lemma gap_bound
    (h : ∀ v, 0 ≤ v → f.horiz v = 0 ∨ s.band (f.horiz v))
    {H : G → ℝ} {μ : ℝ} {i}
    (hi : ∃ u, f.cover G u = Pi.single i 1 ∧ ∀ a, |u a| ≤ s.w i * (μ * H a)) :
    1 ≤ μ * (s.panelRoom i (f.cover G H) * s.w i) := by
  let L := (s.panelRoom i).comp (f.cover G)
  have p (v) (hv : 0 ≤ v) : 0 ≤ L v := by
    rcases h (G.extendTo F v) (Face.extendTo_nonneg hv) with e | hv
    · change 0 ≤ s.panelRoom i (S.clock.span (f.horiz (G.extendTo F v)))
      rw [e,map_zero,map_zero]
    · exact (s.gap_pos hv i).le
  have mo : Monotone L := by
    intro v w h
    have g := p _ (sub_nonneg.mpr h)
    rwa [map_sub,sub_nonneg] at g
  obtain ⟨u,e,b⟩ := hi
  have b' (a) := abs_le.mp (b a)
  have h₁ : 1 ≤ |L u| := by
    rw [show L u = s.panelRoom i (f.cover G u) from rfl,e]
    exact s.one_le_abs_panelRoom i
  have h₂ : |L u| ≤ L (s.w i • μ • H) := by
    refine abs_le.mpr ⟨?_,mo (fun a => (b' a).2)⟩
    rw [← map_neg]
    exact mo (fun a => (b' a).1)
  apply (h₁.trans h₂).trans
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,mul_assoc]
  exact le_rfl

/-- No geometry budget beyond `μ` needed for horizontal clearance.
Stock clearance remains a separate numerical test (`bx`, `by'`). -/
lemma fit_standard
    (hs : s.Sane)
    {hx : G → ℚ} {hy : J → ℚ} {k : ℝ} {C : ℚ} {μ : ℝ}
    (left : G ⊆ F) (right : J ⊆ F) (union : ∀ i ∈ F, i ∈ G ∨ i ∈ J)
    (hw : ∀ v, 0 ≤ v → f.horiz v = 0 ∨ s.band (f.horiz v))
    (xp : ∀ v, 0 ≤ v → 0 ≤ f.x v) (yp : ∀ v, 0 ≤ v → 0 ≤ f.y v)
    (x : ∀ i, 0 < hx i) (y : ∀ i, 0 < hy i)
    (aligned : f.cover G (qr hx) = f.cover J (qr hy))
    (panel : ∀ i, ∃ u, f.cover G u = Pi.single i 1 ∧ ∀ a, |u a| ≤ s.w i * (μ * hx a))
    (pos : 0 < μ) (lt : μ < C)
    (bx : 1 < k * f.x (qr (overhead F hx hy C)))
    (by' : 1 < k * f.y (qr (overhead F hx hy C))) :
    f.Fit (PeakRent.standard s k) hx hy C μ := by
  have p : 0 < C := by exact_mod_cast pos.trans lt
  refine ⟨left,right,union,x,y,p,pos,
    ⟨hw _,xp _,yp _,?_,?_⟩,aligned,panel⟩
  · exact smul_nonneg p.le (add_nonneg (Face.extendTo_nonneg (fun i => (x i).le))
      (Face.extendTo_nonneg (fun i => (y i).le)))
  · rw [PeakRent.standard_wide_iff hs,paint_ap,paint_mx,paint_my,paint_total]
    refine ⟨zero_lt_one,bx,by',fun i => ?_⟩
    have b := f.gap_bound hw (H := qr hx) (panel i)
    have e : 1 < (C : ℝ) * (s.panelRoom i (f.cover G (qr hx)) * s.w i) :=
      b.trans_lt (mul_lt_mul_of_pos_right lt
        (pos_of_mul_pos_right (zero_lt_one.trans_le b) pos.le))
    have V : qr (overhead F hx hy C) =
        (C:ℝ) • (G.extendTo F (qr hx) + J.extendTo F (qr hy)) := by
      rw [overhead,map_smul,map_add,Face.extendTo_qr,Face.extendTo_qr]
      exact (IsScalarTower.algebraMap_smul ℝ C _).symm
    have v : S.clock.span (f.horiz (qr (overhead F hx hy C))) =
        (C:ℝ) • (f.cover G (qr hx) + f.cover J (qr hy)) := by
      rw [V,map_smul,map_smul,map_add,map_add]; rfl
    rw [← s.panelRoom_span,v,map_smul,map_add,← aligned,smul_eq_mul]
    linarith only [e]

end Feather
end OAI.NumberTheory.Langlands.LatticeModifications
