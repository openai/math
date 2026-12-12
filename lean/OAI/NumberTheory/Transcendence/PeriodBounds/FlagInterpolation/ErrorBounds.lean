module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.ApproximateImages
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.MovingCoordinates
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.UltraproductFlags

/-!
# Mist API

 Reuses and adapts especially
Firefly Shade, Growth; compare Noise there. Unify the three slots
using shade: Haze means low after multiplying by a shade,
for some suitable ramp.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Matrix Filter

variable {Ω I J L : Type*} {u : Ultrafilter Ω}
  {K S : LogScale u} {ξ : Splits} {C D : ℝ} {r : Fin 3}

section
variable {α β : Type*} [Norm α] [Norm β] {x : UltraGerm u α} {y : UltraGerm u β}

lemma Mist.relax (h : Mist K ξ D r x) (hle : C ≤ D) : Mist K ξ C r x := by
  fin_cases r
  · exact LogScale.Bound.mono h (neg_le_neg hle)
  · exact h
  · exact h

lemma Mist.mono (h : Mist K ξ C r x) (hle : y.map (‖·‖) ≤ x.map (‖·‖)) : Mist K ξ C r y := by
  fin_cases r
  · exact le_trans hle h
  · obtain ⟨_,hs,h⟩ := h
    exact ⟨_, hs, h.mono hle⟩
  · obtain ⟨_,hs,h⟩ := h
    exact ⟨_, hs, h.mono hle⟩

lemma Mist.dorm (h : Mist K ξ C 1 x) : Mist K ξ D 2 x := by
  obtain ⟨_,hs,h⟩ := h
  rcases ξ.le.lt_or_eq with lt | eq
  · exact ⟨_,Pitch.pow K ξ.pos,(h.stepDn ((Pitch.pow K ξ.pos).gap hs lt)).toLow⟩
  · rw [← eq] at hs
    exact ⟨_, hs, h⟩

lemma Mist.of_bound (h : K.Bound x (-C)) (hp : 0 < C) :
    Mist K ξ C r x := by
  have hm : Mist K ξ C 1 x := ⟨_, Pitch.pow K ξ.pos_s, ((show K.Low x from ⟨_,hp,h⟩).stepDn
    ((Pitch.pow K ξ.pos_s).gap (Pitch.self K) ξ.lt)).toLow⟩
  fin_cases r
  · exact h
  · exact hm
  · exact hm.dorm

lemma Mist.tiny (h : Mist K ξ C r x) (hp : 0 < C) : K.log.Tiny x := by
  fin_cases r
  · exact (show K.Low x from ⟨_,hp,h⟩).stepDn ((Pitch.self K).over_log one_pos)
  · obtain ⟨_,hs,h⟩ := h
    exact h.stepDn (hs.over_log ξ.pos_s)
  · obtain ⟨_,hs,h⟩ := h
    exact h.stepDn (hs.over_log ξ.pos)

end

variable {x y : UltraGerm u ℂ}

lemma Mist.haze (h : Mist K ξ D r x) (hlt : C < D) : Haze K ξ C r x := ⟨_,hlt,h⟩

lemma Haze.relax (h : Haze K ξ D r x) (hle : C ≤ D) : Haze K ξ C r x :=
  let ⟨_,hd,h⟩ := h; ⟨_,hle.trans_lt hd,h⟩

lemma Haze.mist (h : Haze K ξ C r x) : Mist K ξ C r x :=
  let ⟨_,hd,h⟩ := h; h.relax hd.le

lemma Haze.mono (h : Haze K ξ C r x) (hle : y.map (‖·‖) ≤ x.map (‖·‖)) : Haze K ξ C r y :=
  let ⟨_,hd,h⟩ := h; ⟨_,hd,h.mono hle⟩

lemma haze_zero_iff : Haze K ξ C 0 x ↔ K.Low (K.shade (-C) * x) := by
  constructor
  · rintro ⟨d,hcd,h⟩
    exact ⟨d-C, sub_pos.mpr hcd, ((K.bound_shade _).mul h).mono (by linarith)⟩
  · rintro ⟨b,hb,h⟩
    have he := (K.bound_shade C).mul h
    rw [← _root_.mul_assoc, mul_comm (K.shade C), K.shade_neg_mul, one_mul] at he
    exact ⟨C+b, by linarith, he.mono (by linarith)⟩

lemma haze_ne_iff (hr : r ≠ 0) : Haze K ξ C r x ↔ Mist K ξ C r x := by
  refine ⟨Haze.mist, fun h => ⟨C+1, by linarith, ?_⟩⟩
  fin_cases r
  · exact (hr rfl).elim
  · exact h
  · exact h

namespace Haze

private def scale (K : LogScale u) (ξ : Splits) (r : Fin 3) (S : LogScale u) : Prop :=
  match r with
  | 0 => S = K
  | 1 => Pitch K ξ.s S
  | 2 => Pitch K ξ.a S

private lemma toLog (hs : scale K ξ r S) (c : ℝ) :
    ∀ᶠ ω in u, c * K.log.height ω ≤ S.height ω := by
  fin_cases r
  · change S = K at hs
    subst S
    exact (Pitch.self K).over_log one_pos c
  · exact Pitch.over_log hs ξ.pos_s c
  · exact Pitch.over_log hs ξ.pos c

private lemma uniform : Haze K ξ C r x ↔
    ∃ S, scale K ξ r S ∧ S.Low ((if r = 0 then K.shade (-C) else 1) * x) := by
  by_cases hr : r = 0
  · subst r
    simp [haze_zero_iff, scale]
  · rw [haze_ne_iff hr, ite_eq_right hr, one_mul]
    fin_cases r
    · exact (hr rfl).elim
    · rfl
    · rfl

lemma zero : Haze K ξ C r 0 := by
  rw [uniform, mul_zero]
  fin_cases r
  · exact ⟨K,rfl,LogScale.good_zero _⟩
  · exact ⟨_,Pitch.pow K ξ.pos_s,LogScale.good_zero _⟩
  · exact ⟨_,Pitch.pow K ξ.pos,LogScale.good_zero _⟩

lemma neg (hx : Haze K ξ C r x) : Haze K ξ C r (-x) := by
  rw [uniform] at *
  rw [mul_neg]
  exact let ⟨_,hs,h⟩ := hx; ⟨_,hs,h.neg⟩

lemma add (hx : Haze K ξ C r x) (hy : Haze K ξ C r y) : Haze K ξ C r (x+y) := by
  rw [uniform] at *
  rw [mul_add]
  obtain ⟨s,hs,h⟩ := hx
  obtain ⟨t,ht,h'⟩ := hy
  rcases Below.total s t with le | ge
  · exact ⟨_,hs,h.add (le.low h')⟩
  · exact ⟨_,ht,(ge.low h).add h'⟩

lemma sum {s : Finset I} {f : I → UltraGerm u ℂ} (h : ∀ i ∈ s, Haze K ξ C r (f i)) :
    Haze K ξ C r (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

lemma mul (hx : Haze K ξ C r x) (hy : K.log.Mild y) : Haze K ξ C r (x*y) := by
  rw [uniform] at *
  rw [← _root_.mul_assoc]
  obtain ⟨_,hs,h⟩ := hx
  exact ⟨_,hs,h.low_mul (hy.stepUp (toLog hs))⟩

lemma mul' (hx : K.log.Mild x) (hy : Haze K ξ C r y) : Haze K ξ C r (x*y) :=
  mul_comm y x ▸ hy.mul hx

lemma tiny (h : Haze K ξ C r x) (hc : 0 ≤ C) : K.log.Tiny x :=
  let ⟨_,hd,h⟩ := h; h.tiny (hc.trans_lt hd)

end Haze

lemma Mist.zero {K : LogScale u} : Mist K ξ C r (0 : UltraGerm u ℂ) := Haze.zero.mist

/-! ### Matrix API -/

namespace MarginError

variable {X X' : Matrix J I (UltraGerm u ℂ)} {Y : Matrix L J (UltraGerm u ℂ)}

lemma relax (h : MarginError K ξ D r X) (hle : C ≤ D) : MarginError K ξ C r X :=
  fun i j => (h i j).relax hle

lemma zero : MarginError K ξ C r (0 : Matrix J I (UltraGerm u ℂ)) :=
  fun _ _ => Haze.zero

lemma neg (hx : MarginError K ξ C r X) : MarginError K ξ C r (-X) :=
  fun i j => (hx i j).neg

lemma add (hx : MarginError K ξ C r X) (hx' : MarginError K ξ C r X') : MarginError K ξ C r (X+X') :=
  fun i j => (hx i j).add (hx' i j)

lemma sub (hx : MarginError K ξ C r X) (hx' : MarginError K ξ C r X') : MarginError K ξ C r (X-X') :=
  sub_eq_add_neg X X' ▸ hx.add hx'.neg

lemma tiny (h : MarginError K ξ C r X) (hc : 0 ≤ C) : K.log.All .tiny X :=
  fun i j => (h i j).tiny hc

lemma mul [Fintype J] (hy : MarginError K ξ C r Y) (hx : K.log.All .mild X) :
    MarginError K ξ C r (Y * X) :=
  fun _ _ => Haze.sum fun _ _ => (hy _ _).mul (hx _ _)

lemma mul' [Fintype J] (hy : K.log.All .mild Y) (hx : MarginError K ξ C r X) :
    MarginError K ξ C r (Y * X) :=
  fun _ _ => Haze.sum fun _ _ => Haze.mul' (hy _ _) (hx _ _)

end MarginError

/-! ### Hovering -/

variable [Fintype I] {F : Tape (UltraGerm u ℂ) I}
  {G : Tape (UltraGerm u ℂ) J} {H : Tape (UltraGerm u ℂ) L}
  {X X' : Matrix J I (UltraGerm u ℂ)} {Y : Matrix L J (UltraGerm u ℂ)}

lemma Maps.hover (h : Maps F G X) : ApproximateFlagImage K ξ C r F G X :=
  fun _ => ⟨_, MarginError.zero, by rw [add_zero]; exact fun _ hx => h hx⟩

lemma ApproximateFlagImage.relax (h : ApproximateFlagImage K ξ D r F G X) (hle : C ≤ D) : ApproximateFlagImage K ξ C r F G X :=
  fun p => let ⟨_,he,hp⟩ := h p; ⟨_,he.relax hle,hp⟩

lemma ApproximateFlagImage.congr (h : ApproximateFlagImage K ξ C r F G X) (hd : MarginError K ξ C r (X-X')) :
    ApproximateFlagImage K ξ C r F G X' := by
  intro p
  obtain ⟨E, he, hp⟩ := h p
  exact ⟨_, hd.add he, by rw [← add_assoc, add_sub_cancel]; exact hp⟩

lemma ApproximateFlagImage.mul_maps [Fintype J] (hy : ApproximateFlagImage K ξ C r G H Y)
    (hx : Maps F G X) (hxm : K.log.All .mild X) :
    ApproximateFlagImage K ξ C r F H (Y * X) := by
  intro p
  obtain ⟨E, he, hp⟩ := hy p
  exact ⟨_, he.mul hxm, fun _ h => by rw [← Matrix.add_mul, ← mulVec_mulVec]; exact hp (hx h)⟩

lemma Maps.mul_hover [Fintype J] (hy : Maps G H Y)
    (hx : ApproximateFlagImage K ξ C r F G X) (hym : K.log.All .mild Y) :
    ApproximateFlagImage K ξ C r F H (Y * X) := by
  intro p
  obtain ⟨E, he, hp⟩ := hx p
  exact ⟨_, MarginError.mul' hym he, fun _ h => by
    rw [← Matrix.mul_add, ← mulVec_mulVec]; exact hy (hp h)⟩

lemma ApproximateFlagImage.std {d : I → ℤ} {e : J → ℤ}
    (h : ApproximateFlagImage K ξ C r (FlagInterpolation.std d) (FlagInterpolation.std e) X) {i : I} {j : J}
    (hlt : e j < d i) : Haze K ξ C r (X j i) := by
  classical
  obtain ⟨E, he, hp⟩ := h (d i)
  have hz := (mem_std.mp (hp ((single_std (i := i)).mpr le_rfl))) j hlt
  have heq : X j i + E j i = 0 := by simpa using hz
  rw [eq_neg_of_add_eq_zero_left heq]
  exact (he j i).neg

variable [DecidableEq I] {F' : Tape (UltraGerm u ℂ) I}

lemma Nearby.refl : Nearby K ξ C r F F :=
  ⟨1, push_one _, by simp [(Mist.zero (K := K) (ξ := ξ) (C := C) (r := r))]⟩

lemma Nearby.relax (h : Nearby K ξ D r F F') (hle : C ≤ D) :
    Nearby K ξ C r F F' :=
  let ⟨_,hm,hd⟩ := h; ⟨_,hm,fun i j => (hd i j).relax hle⟩

lemma Nearby.hover (h : Nearby K ξ D r F F') (hlt : C < D) :
    ApproximateFlagImage K ξ C r F F' 1 := by
  obtain ⟨_, rfl, h⟩ := h
  exact Maps.to_push.hover.congr fun i j => (h i j).haze hlt

lemma Nearby.ht {N : ℕ} (h : Nearby K ξ D r F F') (hf : Fits N F) (hf' : Fits N F') :
    FlagInterpolation.ht F = FlagInterpolation.ht F' := by
  obtain ⟨M,rfl,-⟩ := h
  have hm := hf'.lo
  rw [push, hf.lo, Submodule.map_top, LinearMap.range_eq_top] at hm
  rw [ht_push (mulVec_surjective_iff_isUnit.mp hm) hf.finite]

lemma ApproximateFlagImage.push [Fintype J]
    (h : ApproximateFlagImage K ξ C r F G X) {P : Matrix I I (UltraGerm u ℂ)} {Q : Matrix J J (UltraGerm u ℂ)}
    (hu : IsUnit P) (hp : K.log.All .mild P⁻¹) (hq : K.log.All .mild Q) :
    ApproximateFlagImage K ξ C r (push P F) (push Q G) (Q * X * P⁻¹) :=
  (Maps.to_push.mul_hover h hq).mul_maps (push_le.mp (push_left hu F).le) hp

lemma ApproximateFlagImage.push_one (h : ApproximateFlagImage K ξ C r F F' 1) {P : Matrix I I (UltraGerm u ℂ)}
    (hu : IsUnit P) (hp : K.log.All .mild P) (hinv : K.log.All .mild P⁻¹) :
    ApproximateFlagImage K ξ C r (FlagInterpolation.push P F) (FlagInterpolation.push P F') 1 := by
  simpa only [Matrix.mul_one, matR hu] using h.push hu hinv hp

omit [DecidableEq I] in
lemma hover_fuse {F : Ω → Tape ℂ I} {G : Ω → Tape ℂ J} [Finite J]
    {M : Ω → Matrix J I ℂ}
    (h : ∀ p, ∃ E, MarginError K ξ C r (matrixGerm u E) ∧
      ∀ᶠ ω in u, ∀ x, x ∈ F ω p → (M ω + E ω) *ᵥ x ∈ G ω p) :
    ApproximateFlagImage K ξ C r (fuse u F) (fuse u G) (matrixGerm u M) := by
  intro p
  obtain ⟨E, he, h⟩ := h p
  refine ⟨_, he, fun x hx => ?_⟩
  obtain ⟨x, rfl⟩ := fuseVec_surjective u x
  rw [← matrixGerm_add, ← fuseVec_mul]
  exact fuseVec_mem.mpr ((h.and (fuseVec_mem.mp hx)).mono fun _ hh => hh.1 _ hh.2)

/-- In particular one can take the orthogonal projections in the Euclidean norm.
It's enough to bound each entry of their difference
(which suffices also if one bounds the operator norm). -/
lemma hover_of_proj {F F' : Ω → Tape ℂ I}
    (h : ∀ p, ∃ P P' : Ω → Matrix I I ℂ,
      MarginError K ξ C r (matrixGerm u (fun ω => P' ω - P ω)) ∧
      ∀ᶠ ω in u, (∀ x ∈ F ω p, P ω *ᵥ x = x) ∧ (∀ x, P' ω *ᵥ x ∈ F' ω p)) :
    ApproximateFlagImage K ξ C r (fuse u F) (fuse u F') 1 := by
  rw [← matrixGerm_one]
  apply hover_fuse
  intro p
  obtain ⟨P,P',hd,h⟩ := h p
  exact ⟨_, hd, h.mono fun ω hω x hx => by
    rw [add_mulVec, sub_mulVec, one_mulVec, hω.1 x hx, add_sub_cancel]
    exact hω.2 x⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
