module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.SignedDefect

/-!
# Closed edge matchings

The sole obstruction to pairing is that the sum of a skew edge functional
may be nonzero. Self-folds are important; this ensures that edges mapped
symmetrically do not contribute extra parity obstructions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open scoped unitInterval

namespace Scroll

/-- Match basis: an involution respecting labels. -/
private lemma matching {E Y : Type*} [Fintype E] (t : E → Y)
    (r : Y → Y) (hr : Function.Involutive r)
    (h : ∀ g : Y → ℝ, (∑ e, (g (t e) - g (r (t e)))) = 0) :
    ∃ u : E → E, Function.Involutive u ∧ ∀ e, t (u e) = r (t e) := by
  classical
  let n y := Fintype.card {e // t e = y}
  have sym y : n y = n (r y) := by
    have he z : r z = y ↔ z = r y := by rw [← hr.injective.eq_iff (a := z), hr y]
    specialize h (fun z => if z = y then 1 else 0)
    rw [Finset.sum_sub_distrib, sub_eq_zero] at h
    simpa [he, n, Fintype.card_subtype] using h
  let f y : {e // t e = y} ≃ Fin (n y) := Fintype.equivFin _
  let w (e : E) := (f (t e) ⟨e, rfl⟩).val
  have val (e y) (hy : t e = y) : (f y ⟨e, hy⟩).val = w e := by subst y; rfl
  have ex (e) : ∃ d, t d = r (t e) ∧ w d = w e := by
    have hy : w e < n (r (t e)) := (sym (t e)) ▸ (f (t e) ⟨e, rfl⟩).isLt
    obtain ⟨⟨d,hd⟩, h⟩ := (f _).surjective ⟨_, hy⟩
    exact ⟨d, hd, by rw [← val d _ hd, h]⟩
  choose u tu wu using ex
  refine ⟨u, fun e => ?_, tu⟩
  have ht : t (u (u e)) = t e := by rw [tu, tu, hr]
  have : (⟨u (u e), ht⟩ : {d // t d = t e}) = ⟨e, rfl⟩ :=
    (f _).injective (Fin.ext (by rw [val, val, wu, wu]))
  exact Subtype.mk.inj this

variable {X : Type*} {ι : Type}

private def back (a : I → X) : I → X := fun t => a (σ t)

private lemma back_back : Function.Involutive (back (X := X)) := by
  intro a
  funext t
  simp [back]

private def forward (f : ℂ → X) (j : Fin 3) : I → X := fun t => f (edge j t)

private def label (p : Scroll X ι) (e : Edge ι) : I → X := fun t =>
  p.f e.1 (edge e.2 (if p.neg e.1 then 1 - (t : ℝ) else t))

private lemma label_side {p : Scroll X ι} {M : Mesh ι} (h : M.neg = p.neg)
    (e : Edge ι) (t) :
    label p e t = p.f e.1 (M.side e t) := by
  simp [label, Mesh.side, h]

private lemma sewn_iff_label (p : Scroll X ι) :
    p.Sewn ↔ ∃ u : Edge ι → Edge ι, Function.Involutive u ∧
      ∀ e, label p (u e) = back (label p e) := by
  constructor
  · rintro ⟨M,h,hc,hf⟩
    refine ⟨M.twin, M.invol, fun e => ?_⟩
    funext t
    rw [back, label_side h, label_side h, hf (hc.notMem (M.twin e)) _ t.property, Mesh.twin_twin]
    rfl
  · rintro ⟨u,hu,hl⟩
    let M : Mesh ι := ⟨p.neg, u, ∅, hu, nofun⟩
    have h : M.neg = p.neg := rfl
    refine ⟨M, h, rfl, ?_⟩
    intro e _ t ht
    have hr : label p e = back (label p (M.twin e)) := by
      change _ = back (label p (u e))
      rw [hl, back_back]
    rw [← show ((⟨t, ht⟩ : I) : ℝ) = t from rfl]
    rw [← label_side h, hr, back, label_side h]
    rfl

private def flux (g : (I → X) → ℝ) (f : ℂ → X) : ℝ :=
  ∑ j, (g (forward f j) - g (back (forward f j)))

private lemma sewn_iff_flux [Finite ι] (p : Scroll X ι) :
    p.Sewn ↔ ∀ g, p.sum (flux g) = 0 := by
  let := Fintype.ofFinite ι
  have eq (g) : p.sum (flux g) =
      ∑ e : Edge ι, (g (label p e) - g (back (label p e))) := by
    rw [Fintype.sum_prod_type, sum, tsum_fintype]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [flux, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases h : p.neg i
    · have hl : label p (i, j) = forward (p.f i) j := by
        funext t; simp [label, h, forward]
      simp [hl, sign, h]
    · have hl : label p (i, j) = back (forward (p.f i) j) := by
        funext t; simp [label, h, back, forward]
      rw [hl, back_back]
      simp [sign, h]
  simp_rw [eq, sewn_iff_label]
  constructor
  · rintro ⟨u,hu,hl⟩ g
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    simp_rw [← hl]
    exact (Equiv.sum_comp hu.toPerm (fun e => g (label p e))).symm
  · exact matching _ _ back_back

lemma sewn_double (a : ℂ → X) : (double a).Sewn :=
  (sewn_iff_flux _).mpr fun _ => double_sum ..

lemma sewn_of_double_plus [Finite ι] {a : ℂ → X} {p : Scroll X ι}
    (h : ((double a).plus p).Sewn) : p.Sewn := by
  simp only [sewn_iff_flux, plus_sum, double_sum, zero_add] at h ⊢
  exact h

end Scroll

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
