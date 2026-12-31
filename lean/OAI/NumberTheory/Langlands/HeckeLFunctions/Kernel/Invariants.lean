module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Chart
import OAI.NumberTheory.Langlands.PTensor.Separation

/-!
# Detecting validity on invariants

Paper 3 §26. To commute independent invariants with
the projective tensor product we use slicing. Here
the individual grade pieces are Hilbert.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel

open PTensor

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V]

variable {Γ : Type}

/-- Invariant unary charts vs full unary charts. -/
public structure Legs.Restricts (L L₀ : Legs U) (u : Γ → U →L[ℂ] U) : Prop where
  invariant (g d x) : u g (L.i d x) = L.i d x
  eq (d) {x} (h : ∀ g, u g x = x) : L.proj d x = L₀.proj d x

section

variable [CompleteSpace U]

private theorem slice_map {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (p : U →L[ℂ] U) (q : V →L[ℂ] H) (f : H →L[ℂ] ℂ) (x) :
    slice f (map p q x) = p (slice (f ∘L q) x) := by
  induction x using PTensor.induction_on with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | add _ _ ih jh => simp [ih, jh]
  | tmul => simp

private theorem map_eq
    {L L₀ : Legs U} {u : Γ → U →L[ℂ] U} (h : L.Restricts L₀ u)
    (R : Legs V) (d e : Fin 3) (x)
    (hx : ∀ g, map (u g) (.id ℂ V) x = x) :
    map (L.proj d) (R.proj e) x = map (L₀.proj d) (R.proj e) x := by
  have he : map (L.proj d) (R.p e) x = map (L₀.proj d) (R.p e) x := by
    refine slice_ext (fun y => ?_)
    rw [slice_map, slice_map]
    apply h.eq
    intro g
    conv_rhs => rw [← hx g, slice_map]
    rfl
  have he' := congrArg (map (.id ℂ U) (R.i e)) he
  simp only [← ContinuousLinearMap.comp_apply, ← map_comp, ContinuousLinearMap.id_comp] at he'
  exact he'

end

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
variable [CompleteSpace U] [CompleteSpace V]

/-- Künneth invariants criterion.

Suppose `p` picks degree two according to the full unary charts `r₀`, `s₀` (sum
over degree pairs). The chart using invariant legs then identifies exactly
the invariant degree-two classes.
-/
public theorem Chart.valid_iff_invariant [One Γ] (C : Chart U V W)
    (p : W → W)
    (r₀ : Legs U) (s₀ : Legs V)
    (hp : ∀ w, p w = C.box (∑ d : Fin 3, map (s₀.proj d.rev) (r₀.proj d) (C.box.symm w)))
    {u : Γ → U →L[ℂ] U} {v : Γ → V →L[ℂ] V}
    (hu : u 1 = .id ℂ U) (hv : v 1 = .id ℂ V)
    (hr : C.r.Restricts r₀ u) (hs : C.s.Restricts s₀ v)
    (t : Γ → Γ → W →L[ℂ] W)
    (ht : ∀ g h y x, t g h (C.cross y x) = C.cross (v g y) (u h x))
    (w : W) :
    C.Valid w ↔ p w = w ∧ ∀ g h, t g h w = w := by
  have act (g h) (z) : t g h (C.box z) = C.box (map (v g) (u h) z) := by
    induction z using PTensor.induction_on with
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | add _ _ ih jh => simp [ih, jh]
    | tmul => rw [map_tmul]; exact ht ..
  have main (hw : ∀ g h, t g h w = w) : C.Valid w ↔ p w = w := by
    have hw' (g h) : map (v g) (u h) (C.box.symm w) = C.box.symm w :=
      C.box.injective (by rw [← act, C.box.apply_symm_apply, hw])
    have ej (d : Fin 3) :
        map (C.s.proj d.rev) (C.r.proj d) (C.box.symm w) =
        map (s₀.proj d.rev) (r₀.proj d) (C.box.symm w) := by
      rw [map_eq hs C.r _ _ _ (fun g => hu ▸ hw' g 1)]
      apply (comm ℂ V U).injective
      rw [comm_map, comm_map]
      exact map_eq hr s₀ _ _ _ fun g => by rw [← comm_map, ← hv, hw']
    simp [Chart.Valid, C.includeK_coords, ej, hp w]
  refine ⟨fun h => ?_, fun h => (main h.2).mpr h.1⟩
  have hw (g k) : t g k w = w := by
    refine h.induction_on (P := fun x => t g k x = x) ?_ ?_ ?_
    · exact isClosed_eq (by fun_prop) continuous_id
    · intros; rw [ht, hs.invariant, hr.invariant]
    · intros; rw [map_add]; congr
  exact ⟨(main hw).mp h, hw⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel
