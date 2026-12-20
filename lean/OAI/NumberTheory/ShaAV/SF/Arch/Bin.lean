module

public import OAI.NumberTheory.ShaAV.SF.Arch.Pattern
public import OAI.NumberTheory.ShaFiniteness.Flags.Balanced

/- Modified from ShaFiniteness.Arch.Bin; see also credits in ShaFiniteness. -/

/-!
# Grid bins as balanced readings

The orbit condition suffices for boundary control; no conditioning
on auxiliary bits is needed. We also record the approximate absorption
of a marker-dependent shift by passing through a refinement.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Photon

open OAI.NumberTheory.RankCircuits

variable {dim d m D : ℕ} [NeZero d] [NeZero m] [NeZero D]

def binV (h : m ∣ D) (e : Xtor dim ≃+ Xtor dim) (x : TapeBits → GridV dim D) (w : TapeBits) : GridV dim m :=
  snapV h (projectV e (x w))

variable {h : m ∣ D} {g : d ∣ D} {x y : TapeBits → GridV dim D}

lemma OrbitV.snap_balanced (hx : OrbitV h x) : Balanced (fun w => snapV h (x w)) := by
  apply balanced_of_prob_constant (hx.loc.map (snapV h))
  intro a b
  obtain ⟨g,hg⟩ := hx.move (a-b)
  refine prob_gate_congr g fun w => ?_
  rw [hg, snap_addV, ← eq_sub_iff_add_eq, sub_sub_cancel]

lemma OrbitV.bin_balanced (hx : OrbitV h x) (e : Xtor dim ≃+ Xtor dim) : Balanced (binV h e x) :=
  (hx.projected e).snap_balanced

lemma bin_finerV (h : m ∣ d) (g : d ∣ D) (e : Xtor dim ≃+ Xtor dim) (x : TapeBits → GridV dim D)
    (u v : TapeBits) (he : binV g e x u = binV g e x v) :
    binV (h.trans g) e x u = binV (h.trans g) e x v := by
  simpa only [binV, snap_snapV] using congrArg (snapV h) he

lemma OrbitV.prob_ne_bin (hx : OrbitV g x) (h : m ∣ d) (e : Xtor dim ≃+ Xtor dim)
    {r : ℝ} (hxy : ∀ w, dist (e (x w)) (e (y w)) ≤ r) :
    prob (fun w => binV (h.trans g) e x w ≠ binV (h.trans g) e y w) ≤
      18 * dim * m * (r + 3/d) := by
  classical
  have hr : 0 ≤ r := dist_nonneg.trans (hxy default)
  let p : GridV dim d → Prop := fun i => i ∈ edgeV h (r + 2/d)
  refine le_trans (b := prob fun w => p (binV g e x w)) (prob_mono fun w hne => ?_) ?_
  · exact of_not_not fun hw => hne (agree_via_snapV h g _ _ r hw (hxy w))
  rw [(hx.bin_balanced e).prob_eq_frac p, frac_card, div_le_iff₀ (by positivity)]
  have hc := edge_cardV (dim := dim) h (r + 2/d) (by positivity)
  rw [show Finset.univ.filter p = edgeV h (r + 2/d) by ext; simp [p]]
  rw [Nat.card_eq_fintype_card] at hc
  exact hc.trans_eq (by ring)

variable {n : ℕ}

omit [NeZero d] in
lemma PatternV.bin_gate {f : n ∣ D} (p : PatternV dim f g) (e : Xtor dim ≃+ Xtor dim)
    (t : GridV dim D) (q : GridV dim n) (w : TapeBits) :
    binV h e (p.pos t) ((p.gate q)⁻¹ w) = binV h e (p.pos (GridV.inc f q + t)) w := by
  rw [binV, binV, p.gate_pos]

lemma PatternV.prob_ne_bin {f : n ∣ D} (p : PatternV dim f g) (h : m ∣ d) (e : Xtor dim ≃+ Xtor dim)
    {C R : ℝ} (hb : ∀ w, |(p.b w : ℝ)| ≤ C)
    {z z' : GridV dim D} (hz : dist (e z) (e z') ≤ R) :
    prob (fun w => binV (h.trans g) e (p.pos z) w ≠ binV (h.trans g) e (p.pos z') w) ≤
      18 * dim * m * (C*R + 3/d) :=
  (p.orbit z).prob_ne_bin h e fun w =>
    (p.pos_dist e z z' w).trans (mul_le_mul (hb w) hz dist_nonneg
      ((abs_nonneg _).trans (hb w)))

variable {u : ParamV} {K : Amb} [NumberField K] [IsGalois ℚ K]
    (B : ArenaV u K) {M : Type} (l : LayoutV u M)

def shiftCenterV (f : M → u.Γ) (w : TapeBits) : u.Grid u.D :=
  centerV B l ((l.shift f)⁻¹ w)

lemma shiftCenter_orbitV (f : M → u.Γ) :
    OrbitV (dvd_refl u.D) (shiftCenterV B l f) := by
  rw [show shiftCenterV B l f = _ from funext (center_shiftV B l f)]
  apply offset_orbitV

/-- Shift rounded after projection. -/
def roundedV (g : d ∣ u.D) (e : Xtor u.dim ≃+ Xtor u.dim) (a : u.Γ) : u.Γ :=
  B.iso.symm ((projectV e).symm (GridV.inc g (snapV g (projectV e (B.iso a)))))

lemma rounded_eqV (g : d ∣ u.D) (e : Xtor u.dim ≃+ Xtor u.dim) (f : M → u.Γ) (w : TapeBits) :
    projectV e (shiftCenterV B l (roundedV B g e ∘ f) w) =
    projectV e (centerV B l w) + GridV.inc g (snapV g (projectV e (B.iso (f (l.mark w))))) := by
  simp [shiftCenterV, center_shiftV, roundedV, offsetPosV]

lemma rounded_distV (g : d ∣ u.D) (e : Xtor u.dim ≃+ Xtor u.dim) (f : M → u.Γ) (w : TapeBits) :
    dist (e (shiftCenterV B l f w)) (e (shiftCenterV B l (roundedV B g e ∘ f) w)) ≤ 1 / d := by
  rw [← project_valV, ← project_valV, rounded_eqV, shiftCenterV, center_shiftV,
    offsetPosV, map_add, AddSubgroup.coe_add, AddSubgroup.coe_add, GridV.coe_inc, dist_add_left]
  exact snap_distV ..

lemma rounded_binV (g : d ∣ u.D) (e : Xtor u.dim ≃+ Xtor u.dim) (f : M → u.Γ) (w : TapeBits) :
    binV g e (shiftCenterV B l (roundedV B g e ∘ f)) w =
      binV g e (centerV B l) w + snapV g (projectV e (B.iso (f (l.mark w)))) := by
  rw [binV, rounded_eqV, snap_addV, binV]

lemma center_depV : DependsOn (centerV B l) l.y.bits := l.y.dep.map _

lemma center_bin_depV (h : m ∣ u.D) (e : Xtor u.dim ≃+ Xtor u.dim) :
    DependsOn (binV h e (centerV B l)) l.y.bits :=
  (center_depV B l).map (snapV h ∘ projectV e)

variable {α : Type*} {q : M → α}

lemma balanced_bin_jointV (h : m ∣ u.D) (e : Xtor u.dim ≃+ Xtor u.dim) (hq : Balanced (q ∘ l.mark)) :
    Balanced (fun w => (binV h e (centerV B l) w, q (l.mark w))) :=
  (((center_orbitV B l).mono h).bin_balanced e).prod hq (center_bin_depV ..)
    (l.mark.dep.map q) (Finset.disjoint_coe.mpr l.disj)

lemma balanced_shift_jointV (h : m ∣ u.D) (e : Xtor u.dim ≃+ Xtor u.dim) (hq : Balanced (q ∘ l.mark))
    (f : M → u.Γ) :
    Balanced (fun w => (binV h e (shiftCenterV B l f) w, q (l.mark w))) := by
  simpa only [binV, shiftCenterV, l.mark_inv_shift]
    using (balanced_bin_jointV B l h e hq).gate ((l.shift f)⁻¹)

lemma rounded_joint_iffV (g : d ∣ u.D) (e : Xtor u.dim ≃+ Xtor u.dim)
    (q : M → α) (a : α → u.Γ) (x y : TapeBits) :
    let p := binV g e (centerV B l)
    let r := binV g e (shiftCenterV B l (roundedV B g e ∘ (a ∘ q)))
    ((p x, q (l.mark x)) = (p y, q (l.mark y))) ↔ ((r x, q (l.mark x)) = (r y, q (l.mark y))) := by
  simp only [Prod.mk.injEq, rounded_binV, Function.comp_apply]
  by_cases h : q (l.mark x) = q (l.mark y) <;> simp [h]

end OAI.NumberTheory.ShaFiniteness.Photon
