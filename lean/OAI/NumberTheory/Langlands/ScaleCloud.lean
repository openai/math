module

public import OAI.NumberTheory.Langlands.ThroughScale
public import OAI.NumberTheory.Langlands.Cloud.ThroughCloud
public import OAI.NumberTheory.Langlands.Wires.Ticks

/-!
# Scale a cloud

The running structure scales along with the wires.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace Wires.Running

universe u

variable {N C : Ac.{u}} [Abel C] [Depths C] [Measured C] [Tensor N]
variable {W : Wires N C} {S : Store}
variable (R : W.Running S) {a : ℝ} (ha : 0 < a)
variable {X Y : N}

def scaleTicks : (W.scale ha).Ticks S where
  activeAt d := R.activeAt (a * d)
  storedAt d := R.storedAt (a * d)
  rank_unit := R.rank_unit
  rank_tensor := R.rank_tensor
  rk_wr {d} {X Y} f Z := by
    let g : Mor (W.eval (a * d) X) (W.eval (a * d) Y) := f
    change (len C).rk ((R.activeAt (a * d)).wr g Z) / a = (len C).rk g / a * W.rank Z
    rw [R.rk_wr, mul_div_right_comm]
  wr_ok f Z := by
    obtain ⟨f, rfl⟩ := (W.scaleMat_bijective ha).surjective f
    intro d e h
    have := W.coeff_down (R.active.wr f Z) (mul_le_mul_of_nonneg_left h ha.le)
    rw [R.coeff_wr, R.coeff_wr] at this
    exact this
  move_ok m := fun f => by
    obtain ⟨f, rfl⟩ := (W.scaleMat_bijective ha).surjective f
    intro d e h
    have := W.coeff_down (R.stored.move m f) (mul_le_mul_of_nonneg_left h ha.le)
    rw [R.coeff_move, R.coeff_move] at this
    exact this

theorem ticks_wr (f : W.Mat X Y) (Z : N) :
    (R.scaleTicks ha).active.wr (W.scaleMat ha f) Z = W.scaleMat ha (R.active.wr f Z) :=
  (W.scale ha).coeff_ext fun d => (R.coeff_wr f Z (a * d)).symm

theorem ticks_wl (Z : N) (f : W.Mat X Y) :
    (R.scaleTicks ha).active.wl Z (W.scaleMat ha f) = W.scaleMat ha (R.active.wl Z f) :=
  (W.scale ha).coeff_ext fun d => (R.coeff_wl Z f (a * d)).symm

theorem ticks_move (m : S.Move) (f : W.Mat X Y) :
    (R.scaleTicks ha).move m (W.scaleMat ha f) = W.scaleMat ha (R.stored.move m f) :=
  (W.scale ha).coeff_ext fun d => (R.coeff_move m f (a * d)).symm

theorem ticks_inner : (R.scaleTicks ha).Inner := by
  intro r hr m hm
  obtain ⟨u, hu, hu'⟩ := R.stored.inner hr hm
  let u' : IsoA ((W.scale ha).wire (tUnit N)) ((W.scale ha).wire (tUnit N)) :=
    { hom := W.scaleMat ha u.hom
      inv := W.scaleMat ha u.inv
      hom_inv := by rw [← W.scaleMat_seq, u.hom_inv, W.scaleMat_aid]
      inv_hom := by rw [← W.scaleMat_seq, u.inv_hom, W.scaleMat_aid] }
  refine ⟨u', ?_, ?_⟩
  · intro j k h
    simp only [u', ticks_move, hu h]
  · intro X Y f
    obtain ⟨f, rfl⟩ := (W.scaleMat_bijective ha).surjective f
    simp only [u', ticks_move, ticks_wr, ticks_wl, ← W.scaleMat_seq, hu']

variable [DirectedStore S]

def scale : (W.scale ha).Running S :=
  (R.scaleTicks ha).mkRunning (R.ticks_inner ha)

theorem scale_wr (f : W.Mat X Y) (Z : N) :
    (R.scale ha).active.wr (W.scaleMat ha f) Z = W.scaleMat ha (R.active.wr f Z) :=
  R.ticks_wr ha f Z

theorem scale_wl (Z : N) (f : W.Mat X Y) :
    (R.scale ha).active.wl Z (W.scaleMat ha f) = W.scaleMat ha (R.active.wl Z f) :=
  R.ticks_wl ha Z f

theorem scale_move (m : S.Move) (f : W.Mat X Y) :
    (R.scale ha).stored.move m (W.scaleMat ha f) = W.scaleMat ha (R.stored.move m f) :=
  R.ticks_move ha m f

theorem scale_supports (t) (f : W.Mat X Y) :
    (R.scale ha).stored.Supports t (W.scaleMat ha f) ↔ R.stored.Supports t f := by
  simp only [Stored.Supports, R.scale_move, (W.scaleMat_bijective ha).injective.eq_iff]

theorem scale_handles (h : R.HasHandles) : (R.scale ha).HasHandles := by
  intro t ht
  obtain ⟨E, r, s, hs⟩ := h t ht
  refine ⟨E, r, W.scaleMat ha s, ⟨(R.scale_supports ha ..).mpr hs.supports, ?_, ?_⟩⟩
  · rw [← W.scaleMat_seq, hs.invol, W.scaleMat_aid]
  · intro X Y f
    obtain ⟨f, rfl⟩ := (W.scaleMat_bijective ha).surjective f
    simpa only [scale_wr, scale_wl, ← W.scaleMat_seq, scale_supports] using hs.release f

end Wires.Running

namespace Cloud

variable (B : Cloud)

/-- Change unit: width `d` is now what was width `a * d`, length is
divided by `a`. Underlying categories are unchanged. -/
abbrev scale (a : ℝ) (ha : 0 < a) : Cloud where
  N := B.N
  C := B.C.bump ha
  W := B.W.scale ha
  S := B.S
  R := B.R.scale ha
  handles := B.R.scale_handles ha B.handles

variable (a : ℝ) (ha : 0 < a)

theorem scale_len (M : (B.scale a ha).C) :
    len (B.scale a ha).C M = len B.C M / a := rfl

instance [B.Central] : (B.scale a ha).Central where
  toTau := Tau.scale B.C ha
  tau_range' s := tau_range (C := B.C) (a * s)
  tau_ker' s := tau_ker (C := B.C) (a * s)
  wr' d s := Central.wr' (B := B) (a * d) (a * s)
  move' d s := Central.move' (B := B) (a * d) (a * s)

theorem scale_tau [B.Central] (s : ℝ) (M : B.C) :
    tau (C := (B.scale a ha).C) s M = tau (a * s) M := rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem scale_scalar [B.Central] (s : ℝ) (X : B.N) :
    (B.scale a ha).W.scalar s X = B.W.scaleMat ha (B.W.scalar (a * s) X) := rfl

end Cloud
end OAI.NumberTheory.Langlands
