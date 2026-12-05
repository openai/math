module

public import OAI.Yamabe.Surgery.CoframeLine
public import OAI.Yamabe.Surgery.CoframeWedgeGeometry

namespace OAI

/-!
Pointwise identities for signed surface calibrations under pullback and sign reversal,
including the case of zero weighted torsion.
-/

public section
noncomputable section
namespace Yamabe.Surgery

open Manifolds

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace SurfaceCalibration

/-! ## Constructor -/

section
variable (e : Alternating E ℂ 1) (q : ℝ) (l : Alternating E ℝ 1) (n : Alternating E ℂ 2)

@[simp] lemma g_ofFrame : (ofFrame e q l n).metric = complexGram e := rfl
@[simp] lemma q_ofFrame : (ofFrame e q l n).weight = q := rfl
@[simp] lemma l_ofFrame : (ofFrame e q l n).logDerivative = l := rfl
@[simp] lemma area_ofFrame : (ofFrame e q l n).area = complexArea e := rfl
lemma phaseClass_ofFrame : (ofFrame e q l n).phaseClass = phaseOrbit e n := rfl

@[simp] lemma rep_ofFrame : (ofFrame e q l n).Representable := ⟨_, _, _, _, rfl⟩
end

lemma Representable.nonempty {w : SurfaceCalibration E} (h : w.Representable) :
    w.phaseClass.Nonempty := by
  obtain ⟨e, r, d, n, rfl⟩ := h
  rw [phaseClass_ofFrame]
  exact ⟨_, phaseOrbit_self _ _⟩

/-! ## Signs -/

variable (w : SurfaceCalibration E)

@[simp] lemma g_flip : w.flip.metric = w.metric := rfl
@[simp] lemma q_flip : w.flip.weight = w.weight := rfl
@[simp] lemma l_flip : w.flip.logDerivative = w.logDerivative := rfl
@[simp] lemma area_flip : w.flip.area = -w.area := rfl

@[simp] lemma flip_flip : w.flip.flip = w := by
  refine SurfaceCalibration.ext rfl rfl rfl (neg_neg _) ?_
  simp [flip, Set.image_image]

lemma signed_of_nonneg {s : ℤ} (h : 0 ≤ s) : signed s w = w := ite_eq_left h
lemma signed_of_neg {s : ℤ} (h : s < 0) : signed s w = w.flip := ite_eq_right (not_le.mpr h)
@[simp] lemma signed_one : signed 1 w = w := signed_of_nonneg _ zero_le_one
@[simp] lemma signed_neg_one : signed (-1) w = w.flip := signed_of_neg _ neg_one_lt_zero

lemma signed_flip (s : ℤ) : signed s w.flip = (signed s w).flip := by
  unfold signed; split <;> rfl

@[simp] lemma signed_signed (s : ℤ) : signed s (signed s w) = w := by
  unfold signed; split <;> simp

lemma signed_mul {r s : ℤ} (hr : r ≠ 0) (hs : s ≠ 0) :
    signed (r * s) w = signed r (signed s w) := by
  rcases lt_or_gt_of_ne hr with hr | hr <;> rcases lt_or_gt_of_ne hs with hs | hs
  · rw [signed_of_nonneg _ (mul_pos_of_neg_of_neg hr hs).le,
      signed_of_neg _ hr, signed_of_neg _ hs, flip_flip]
  · rw [signed_of_neg _ (mul_neg_of_neg_of_pos hr hs),
      signed_of_neg _ hr, signed_of_nonneg _ hs.le]
  · rw [signed_of_neg _ (mul_neg_of_pos_of_neg hr hs),
      signed_of_nonneg _ hr.le, signed_of_neg _ hs]
  · rw [signed_of_nonneg _ (mul_pos hr hs).le, signed_of_nonneg _ hr.le, signed_of_nonneg _ hs.le]

@[simp] lemma g_signed (s : ℤ) : (signed s w).metric = w.metric := by unfold signed; split <;> rfl
@[simp] lemma q_signed (s : ℤ) : (signed s w).weight = w.weight := by unfold signed; split <;> rfl
@[simp] lemma l_signed (s : ℤ) : (signed s w).logDerivative = w.logDerivative := by unfold signed; split <;> rfl

lemma area_signed (s : ℤ) : (signed s w).area = if 0 ≤ s then w.area else -w.area := by
  unfold signed; split <;> rfl

/-! ## Pullbacks -/

section
variable (L : E →L[ℝ] F) (u : SurfaceCalibration F)

@[simp] lemma g_pull : (pull L u).metric = u.metric.pull L := rfl
@[simp] lemma q_pull : (pull L u).weight = u.weight := rfl
@[simp] lemma l_pull : (pull L u).logDerivative = u.logDerivative.pull L := rfl
@[simp] lemma area_pull : (pull L u).area = u.area.pull L := rfl

lemma pull_flip : pull L u.flip = (pull L u).flip := by
  refine SurfaceCalibration.ext rfl rfl rfl rfl ?_
  simp only [pull, flip, Set.image_image]
  rfl

lemma pull_signed (s : ℤ) : pull L (signed s u) = signed s (pull L u) := by
  unfold signed
  split
  · rfl
  · exact pull_flip _ _

end

@[simp] lemma pull_id : pull (ContinuousLinearMap.id ℝ E) w = w := by
  refine SurfaceCalibration.ext rfl rfl rfl rfl ?_
  exact Set.image_id _

lemma pull_comp (M : F →L[ℝ] G) (L : E →L[ℝ] F) (u : SurfaceCalibration G) :
    pull (M ∘L L) u = pull L (pull M u) := by
  refine SurfaceCalibration.ext rfl rfl rfl rfl ?_
  simp only [pull, Set.image_image]
  rfl

lemma pull_injective {L : E →L[ℝ] F} (h : L.IsInvertible) :
    Function.Injective (pull L) := by
  apply Function.LeftInverse.injective (g := pull L.inverse)
  intro u
  rw [← pull_comp, h.self_comp_inverse, pull_id]

lemma pull_bijective {L : E →L[ℝ] F} (h : L.IsInvertible) :
    Function.Bijective (pull L) :=
  ⟨pull_injective h, fun v =>
    ⟨pull L.inverse v, by rw [← pull_comp, h.inverse_comp_self, pull_id]⟩⟩

/-! ## Frame operations -/

section
variable (e : Alternating E ℂ 1) (q : ℝ) (l : Alternating E ℝ 1) (n : Alternating E ℂ 2)

lemma pull_ofFrame (L : F →L[ℝ] E)
    (e : Alternating E ℂ 1) (q : ℝ) (l : Alternating E ℝ 1) (n : Alternating E ℂ 2) :
    pull L (ofFrame e q l n) =
      ofFrame (e.pull L) q (l.pull L) (n.pull L) :=
  SurfaceCalibration.ext (pull_complexGram L e) rfl rfl (pull_complexArea L e) (image_pull_phaseOrbit L e n)

lemma flip_ofFrame :
    flip (ofFrame e q l n) =
      ofFrame (conjPart e) q l (conjPart n) :=
  SurfaceCalibration.ext (complexGram_conjPart e).symm rfl rfl (complexArea_conjPart e).symm
    (image_conjPart_phaseOrbit e n)

lemma ofFrame_phase {c : ℂ} (hc : ‖c‖ = 1) :
    ofFrame (c • e) q l (c • n) = ofFrame e q l n :=
  SurfaceCalibration.ext (complexGram_phase e hc) rfl rfl (complexArea_phase e hc) (phaseOrbit_smul e n hc)

lemma ofFrame_neg :
    ofFrame (-e) q l (-n) = ofFrame e q l n := by
  simpa using ofFrame_phase e q l n (c := -1) (by simp)

end

namespace Representable

lemma pull {u : SurfaceCalibration F} (h : u.Representable) (L : E →L[ℝ] F) :
    (u.pull L).Representable := by
  obtain ⟨_,_,_,_,rfl⟩ := h
  rw [pull_ofFrame]
  exact rep_ofFrame ..

variable {w : SurfaceCalibration E}

lemma flip (h : w.Representable) : w.flip.Representable := by
  obtain ⟨_,_,_,_,rfl⟩ := h
  rw [flip_ofFrame]
  exact rep_ofFrame ..

lemma signed (h : w.Representable) (s : ℤ) : (w.signed s).Representable := by
  unfold SurfaceCalibration.signed
  split
  · exact h
  · exact h.flip

lemma of_mem (h : w.Representable) {p} (hp : p ∈ w.phaseClass) :
    w = ofFrame p.1 w.weight w.logDerivative p.2 := by
  obtain ⟨_,_,_,_,rfl⟩ := h
  obtain ⟨_,hc,rfl⟩ := hp
  exact (ofFrame_phase _ _ _ _ hc).symm

lemma complexGram (h : w.Representable) {p} (hp : p ∈ w.phaseClass) :
    complexGram p.1 = w.metric :=
  congrArg SurfaceCalibration.metric (h.of_mem hp).symm

lemma complexArea (h : w.Representable) {p} (hp : p ∈ w.phaseClass) :
    complexArea p.1 = w.area :=
  congrArg SurfaceCalibration.area (h.of_mem hp).symm

lemma nonneg (h : w.Representable) (x : E) : 0 ≤ w.metric x x := by
  obtain ⟨_,_,_,_,rfl⟩ := h
  exact complexGram_nonneg ..

lemma symm (h : w.Representable) (x y : E) : w.metric x y = w.metric y x := by
  obtain ⟨_,_,_,_,rfl⟩ := h
  exact complexGram_symm ..

end Representable

/-! ## Flat Lines -/

section
variable (g : Gram E) (area : Alternating E ℝ 2) (q : ℝ) (l : Alternating E ℝ 1)

@[simp] lemma g_flat : (flat g area q l).metric = g := rfl
@[simp] lemma q_flat : (flat g area q l).weight = q := rfl
@[simp] lemma l_flat : (flat g area q l).logDerivative = l := rfl
@[simp] lemma area_flat : (flat g area q l).area = area := rfl

@[simp] lemma flat_flat : (flat g area q l).Flat := fun _ hp => hp.2.2

lemma flat_eq_ofFrame (e : Alternating E ℂ 1) (q : ℝ) (l : Alternating E ℝ 1) :
    flat (complexGram e) (complexArea e) q l = ofFrame e q l 0 := by
  refine SurfaceCalibration.ext rfl rfl rfl rfl ?_
  ext p : 1
  constructor
  · rintro ⟨hg,ha,hz⟩
    obtain ⟨c,hc,h⟩ := phase_of_complexGram_complexArea hg ha
    exact ⟨c,hc,Prod.ext h (hz.trans (smul_zero c).symm)⟩
  · rintro ⟨c,hc,rfl⟩
    exact ⟨complexGram_phase e hc, complexArea_phase e hc, smul_zero c⟩

lemma rep_flat_iff :
    (flat g area q l).Representable ↔ ∃ e : Alternating E ℂ 1, complexGram e = g ∧ complexArea e = area := by
  constructor
  · intro h
    obtain ⟨p,hg,ha,_⟩ := h.nonempty
    exact ⟨_,hg,ha⟩
  · rintro ⟨e,rfl,rfl⟩
    rw [flat_eq_ofFrame]
    exact rep_ofFrame ..

@[simp] lemma flat_ofFrame (e : Alternating E ℂ 1) (q : ℝ) (l : Alternating E ℝ 1) (n : Alternating E ℂ 2) :
    (ofFrame e q l n).Flat ↔ n = 0 := by
  constructor
  · intro h
    exact h _ (phaseOrbit_self e n)
  · rintro rfl
    rw [← flat_eq_ofFrame]
    exact flat_flat _ _ _ _

lemma flip_flat :
    flip (flat g area q l) = flat g (-area) q l := by
  refine SurfaceCalibration.ext rfl rfl rfl rfl ?_
  ext p : 1
  constructor
  · rintro ⟨p,⟨hg,ha,hz⟩,rfl⟩
    simp [flat,hg,ha,hz]
  · rintro ⟨hg,ha,hz⟩
    refine ⟨(conjPart p.1,conjPart p.2), ?_, ?_⟩
    · simp [flat,hg,ha,hz]
    · simp

end

lemma Flat.pull {u : SurfaceCalibration F} (h : u.Flat) (L : E →L[ℝ] F) : (u.pull L).Flat := by
  rintro _ ⟨p,hp,rfl⟩
  simp [h p hp]

variable {w : SurfaceCalibration E}

lemma Flat.flip (h : w.Flat) : w.flip.Flat := by
  rintro _ ⟨p,hp,rfl⟩
  simp [h p hp]

lemma Flat.signed (h : w.Flat) (s : ℤ) : (w.signed s).Flat := by
  unfold SurfaceCalibration.signed
  split
  · exact h
  · exact h.flip

lemma Flat.eq_flat (h : w.Flat) (hw : w.Representable) :
    w = flat w.metric w.area w.weight w.logDerivative := by
  obtain ⟨e,q,l,n,rfl⟩ := hw
  obtain rfl := (flat_ofFrame ..).mp h
  exact (flat_eq_ofFrame e q l).symm

lemma Flat.ext {u v : SurfaceCalibration E} (hu : u.Flat) (hv : v.Flat)
    (hu' : u.Representable) (hv' : v.Representable) (hg : u.metric = v.metric) (hq : u.weight = v.weight)
    (hl : u.logDerivative = v.logDerivative) (ha : u.area = v.area) : u = v := by
  rw [hu.eq_flat hu']
  rw [hg,ha,hq,hl]
  exact (hv.eq_flat hv').symm

lemma pull_flat_of_rep (L : E →L[ℝ] F) {g : Gram F} {area : Alternating F ℝ 2}
    {q : ℝ} {l : Alternating F ℝ 1} (h : (flat g area q l).Representable) :
    pull L (flat g area q l) = flat (g.pull L) (area.pull L) q (l.pull L) :=
  ((flat_flat _ _ _ _).pull L).eq_flat (h.pull L)

lemma pull_flat {L : E →L[ℝ] F} (hL : L.IsInvertible) (g : Gram F) (area : Alternating F ℝ 2)
    (q : ℝ) (l : Alternating F ℝ 1) :
    pull L (flat g area q l) = flat (g.pull L) (area.pull L) q (l.pull L) := by
  refine SurfaceCalibration.ext rfl rfl rfl rfl ?_
  ext p : 1
  constructor
  · rintro ⟨p,⟨hg,ha,hz⟩,rfl⟩
    simp [flat, ← pull_complexGram, ← pull_complexArea, hg, ha, hz]
  · rintro ⟨hg,ha,hz⟩
    refine ⟨(Alternating.pull L.inverse p.1,0), ⟨?_,?_,rfl⟩, ?_⟩
    · dsimp only
      rw [← pull_complexGram, hg]
      change g.pull (L ∘L L.inverse) = g
      rw [hL.self_comp_inverse]
      rfl
    · dsimp only
      rw [← pull_complexArea, ha, ← Alternating.pull_comp, hL.self_comp_inverse, Alternating.pull_id]
    · exact Prod.ext
        (by dsimp; rw [← Alternating.pull_comp, hL.inverse_comp_self, Alternating.pull_id])
        hz.symm

end SurfaceCalibration
end Yamabe.Surgery

end

end

end OAI
