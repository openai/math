module

public import OAI.NumberTheory.ShaFiniteness.Flags.Meter

/-!
# Renaming addresses
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open Set Function

namespace Gate

variable (e : ℕ ↪ ℕ)

def renameFn (g : Gate) (w : TapeBits) : TapeBits :=
  extend e (g (w ∘ e)) w

@[simp] lemma renameFn_eval (g : Gate) (w : TapeBits) (i : ℕ) :
    renameFn e g w (e i) = g (w ∘ e) i :=
  e.injective.extend_apply ..

lemma renameFn_out (g : Gate) (w : TapeBits) {i} (h : i ∉ range e) :
    renameFn e g w i = w i :=
  extend_apply' _ _ _ h

lemma renameFn_one (w : TapeBits) : renameFn e 1 w = w := by
  funext i
  by_cases h : i ∈ range e
  · obtain ⟨j,rfl⟩ := h; simp
  · exact renameFn_out _ _ _ h

lemma renameFn_mul (g h : Gate) (w : TapeBits) :
    renameFn e (g * h) w = renameFn e g (renameFn e h w) := by
  funext i
  by_cases hi : i ∈ range e
  · obtain ⟨j,rfl⟩ := hi
    rw [renameFn_eval, renameFn_eval, mul_apply, show renameFn e h w ∘ e = h (w ∘ e) from
      funext (renameFn_eval e h w)]
  · rw [renameFn_out _ _ _ hi, renameFn_out _ _ _ hi, renameFn_out _ _ _ hi]

lemma based_renameFn {g : Gate} {I} (h : g.On I) : Based (renameFn e g) (e '' I) where
  out w i hi := by
    by_cases him : i ∈ range e
    · obtain ⟨j,rfl⟩ := him
      rw [renameFn_eval]
      exact h.out _ fun hj => hi ⟨j,hj,rfl⟩
    · exact renameFn_out _ _ _ him
  agree x y a := by
    rintro _ ⟨i,hi,rfl⟩
    rw [renameFn_eval, renameFn_eval]
    exact h.agree (fun j hj => a _ ⟨j,hj,rfl⟩) _ hi

/-- Map gate addresses through an embedding. -/
def rename : Gate →* Gate where
  toFun g := {
    perm := {
      toFun := renameFn e g
      invFun := renameFn e g⁻¹
      left_inv w := by rw [← renameFn_mul, inv_mul_cancel, renameFn_one]
      right_inv w := by rw [← renameFn_mul, mul_inv_cancel, renameFn_one] }
    finite := by
      obtain ⟨I,h⟩ := g.finite
      refine ⟨I.map e, ?_⟩
      rw [Finset.coe_map]
      exact based_renameFn e h }
  map_one' := ext (renameFn_one e)
  map_mul' g h := ext (renameFn_mul e g h)

@[simp] lemma rename_eval (g : Gate) (w : TapeBits) (i : ℕ) :
    rename e g w (e i) = g (w ∘ e) i := renameFn_eval ..

lemma rename_out (g : Gate) (w : TapeBits) {i} (h : i ∉ range e) :
    rename e g w i = w i := renameFn_out _ _ _ h

lemma On.rename {g : Gate} {I} (h : g.On I) :
    (rename e g).On (e '' I) := based_renameFn e h

end Gate

namespace Chamber

variable (e : ℕ ↪ ℕ)

/-- Rename both gate and vector. -/
def rename (z : Chamber) : Chamber :=
  ⟨Gate.rename e z.gate, z.vec.embDomain e⟩

@[simp] lemma gate_rename (z : Chamber) : (z.rename e).gate = Gate.rename e z.gate := rfl
@[simp] lemma vec_rename (z : Chamber) : (z.rename e).vec = z.vec.embDomain e := rfl

lemma On.mono {z : Chamber} {I J} (h : z.On I) (le : I ⊆ J) : z.On J :=
  ⟨h.gate.mono le, h.support.trans le⟩

lemma On.rename {z : Chamber} {I} (h : z.On I) :
    (z.rename e).On (e '' I) where
  gate := h.gate.rename e
  support := by simpa using image_mono (f := e) h.support

lemma on_univ (z : Chamber) : z.On univ := by
  obtain ⟨I,h⟩ := z.gate.finite
  exact ⟨h.mono (subset_univ _), subset_univ _⟩

lemma rename_range (z : Chamber) : (z.rename e).On (range e) := by
  simpa using z.on_univ.rename e

end Chamber

end OAI.NumberTheory.ShaFiniteness
