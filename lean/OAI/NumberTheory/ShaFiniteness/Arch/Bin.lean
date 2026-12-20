module

public import OAI.NumberTheory.ShaFiniteness.Arch.Pattern
public import OAI.NumberTheory.ShaFiniteness.Flags.Balanced

/-!
# Grid bins as balanced readings

The orbit condition suffices for boundary control; no conditioning
on auxiliary bits is needed. We also record the approximate absorption
of a marker-dependent shift by passing through a refinement.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Photon

open OAI.NumberTheory.RankCircuits EC

variable {d m D : ℕ} [NeZero d] [NeZero m] [NeZero D]

def bin (h : m ∣ D) (e : Pt ≃+ Pt) (x : TapeBits → Grid D) (w : TapeBits) : Grid m :=
  snap h (project e (x w))

variable {h : m ∣ D} {g : d ∣ D} {x y : TapeBits → Grid D}

lemma Orbit.snap_balanced (hx : Orbit h x) : Balanced (fun w => snap h (x w)) := by
  apply balanced_of_prob_constant (hx.loc.map (snap h))
  intro a b
  obtain ⟨g,hg⟩ := hx.move (a-b)
  refine prob_gate_congr g fun w => ?_
  rw [hg, snap_add, ← eq_sub_iff_add_eq, sub_sub_cancel]

lemma Orbit.bin_balanced (hx : Orbit h x) (e : Pt ≃+ Pt) : Balanced (bin h e x) :=
  (hx.projected e).snap_balanced

lemma bin_finer (h : m ∣ d) (g : d ∣ D) (e : Pt ≃+ Pt) (x : TapeBits → Grid D)
    (u v : TapeBits) (he : bin g e x u = bin g e x v) :
    bin (h.trans g) e x u = bin (h.trans g) e x v := by
  simpa only [bin, snap_snap] using congrArg (snap h) he

lemma Orbit.prob_ne_bin (hx : Orbit g x) (h : m ∣ d) (e : Pt ≃+ Pt)
    {r : ℝ} (hxy : ∀ w, dist (e (x w)) (e (y w)) ≤ r) :
    prob (fun w => bin (h.trans g) e x w ≠ bin (h.trans g) e y w) ≤
      18 * m * (r + 3/d) := by
  classical
  have hr : 0 ≤ r := dist_nonneg.trans (hxy default)
  let p : Grid d → Prop := fun i => i ∈ edge h (r + 2/d)
  refine le_trans (b := prob fun w => p (bin g e x w)) (prob_mono fun w hne => ?_) ?_
  · exact of_not_not fun hw => hne (agree_via_snap h g _ _ r hw (hxy w))
  rw [(hx.bin_balanced e).prob_eq_frac p, frac_card, div_le_iff₀ (by positivity)]
  have hc := edge_card h (r + 2/d) (by positivity)
  rw [show Finset.univ.filter p = edge h (r + 2/d) by ext; simp [p]]
  rw [Nat.card_eq_fintype_card] at hc
  exact hc.trans_eq (by ring)

variable {n : ℕ}

omit [NeZero d] in
lemma Pattern.bin_gate {f : n ∣ D} (p : Pattern f g) (e : Pt ≃+ Pt)
    (t : Grid D) (q : Grid n) (w : TapeBits) :
    bin h e (p.pos t) ((p.gate q)⁻¹ w) = bin h e (p.pos (Grid.inc f q + t)) w := by
  rw [bin, bin, p.gate_pos]

lemma Pattern.prob_ne_bin {f : n ∣ D} (p : Pattern f g) (h : m ∣ d) (e : Pt ≃+ Pt)
    {C R : ℝ} (hb : ∀ w, |(p.b w : ℝ)| ≤ C)
    {z z' : Grid D} (hz : dist (e z) (e z') ≤ R) :
    prob (fun w => bin (h.trans g) e (p.pos z) w ≠ bin (h.trans g) e (p.pos z') w) ≤
      18 * m * (C*R + 3/d) :=
  (p.orbit z).prob_ne_bin h e fun w =>
    (p.pos_dist e z z' w).trans (mul_le_mul (hb w) hz dist_nonneg
      ((abs_nonneg _).trans (hb w)))

variable {E : Geo} {u : Param} {K : Amb} [NumberField K] [IsGalois ℚ K]
    (B : Arena E u K) {M : Type} (l : Layout u M)

def shiftCenter (f : M → u.Γ) (w : TapeBits) : Grid u.D :=
  center B l ((l.shift f)⁻¹ w)

lemma shiftCenter_orbit (f : M → u.Γ) :
    Orbit (dvd_refl u.D) (shiftCenter B l f) := by
  rw [show shiftCenter B l f = _ from funext (center_shift B l f)]
  apply offset_orbit

/-- Shift rounded after projection. -/
def rounded (g : d ∣ u.D) (e : Pt ≃+ Pt) (a : u.Γ) : u.Γ :=
  B.iso.symm ((project e).symm (Grid.inc g (snap g (project e (B.iso a)))))

lemma rounded_eq (g : d ∣ u.D) (e : Pt ≃+ Pt) (f : M → u.Γ) (w : TapeBits) :
    project e (shiftCenter B l (rounded B g e ∘ f) w) =
    project e (center B l w) + Grid.inc g (snap g (project e (B.iso (f (l.mark w))))) := by
  simp [shiftCenter, center_shift, rounded, offsetPos]

lemma rounded_dist (g : d ∣ u.D) (e : Pt ≃+ Pt) (f : M → u.Γ) (w : TapeBits) :
    dist (e (shiftCenter B l f w)) (e (shiftCenter B l (rounded B g e ∘ f) w)) ≤ 1 / d := by
  rw [← project_val, ← project_val, rounded_eq, shiftCenter, center_shift,
    offsetPos, map_add, AddSubgroup.coe_add, AddSubgroup.coe_add, Grid.coe_inc, dist_add_left]
  exact snap_dist ..

lemma rounded_bin (g : d ∣ u.D) (e : Pt ≃+ Pt) (f : M → u.Γ) (w : TapeBits) :
    bin g e (shiftCenter B l (rounded B g e ∘ f)) w =
      bin g e (center B l) w + snap g (project e (B.iso (f (l.mark w)))) := by
  rw [bin, rounded_eq, snap_add, bin]

lemma center_dep : DependsOn (center B l) l.y.bits := l.y.dep.map _

lemma center_bin_dep (h : m ∣ u.D) (e : Pt ≃+ Pt) :
    DependsOn (bin h e (center B l)) l.y.bits :=
  (center_dep B l).map (snap h ∘ project e)


variable {α : Type*} {q : M → α}

lemma balanced_bin_joint (h : m ∣ u.D) (e : Pt ≃+ Pt) (hq : Balanced (q ∘ l.mark)) :
    Balanced (fun w => (bin h e (center B l) w, q (l.mark w))) :=
  (((center_orbit B l).mono h).bin_balanced e).prod hq (center_bin_dep ..)
    (l.mark.dep.map q) (Finset.disjoint_coe.mpr l.disj)

lemma balanced_shift_joint (h : m ∣ u.D) (e : Pt ≃+ Pt) (hq : Balanced (q ∘ l.mark))
    (f : M → u.Γ) :
    Balanced (fun w => (bin h e (shiftCenter B l f) w, q (l.mark w))) := by
  simpa only [bin, shiftCenter, l.mark_inv_shift]
    using (balanced_bin_joint B l h e hq).gate ((l.shift f)⁻¹)

lemma rounded_joint_iff (g : d ∣ u.D) (e : Pt ≃+ Pt)
    (q : M → α) (a : α → u.Γ) (x y : TapeBits) :
    let p := bin g e (center B l)
    let r := bin g e (shiftCenter B l (rounded B g e ∘ (a ∘ q)))
    ((p x, q (l.mark x)) = (p y, q (l.mark y))) ↔ ((r x, q (l.mark x)) = (r y, q (l.mark y))) := by
  simp only [Prod.mk.injEq, rounded_bin, Function.comp_apply]
  by_cases h : q (l.mark x) = q (l.mark y) <;> simp [h]

end OAI.NumberTheory.ShaFiniteness.Photon
