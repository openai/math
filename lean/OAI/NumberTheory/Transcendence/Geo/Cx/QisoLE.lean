module

public import OAI.NumberTheory.Transcendence.Geo.Cx.TowerExact

/-!
# Quasi-isomorphisms through a degree

`f.QisoLE b` means isomorphism on cohomology up to and including b.

Tower comparison lemmas with diagonal hypotheses (using completed
product totalization, no boundedness condition).
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Cx

section

variable {X : Cx} {Y : Cx} {Z : Cx} {b : ℤ}

namespace Hom

/-- Quasi-isomorphism through degree b. -/
def QisoLE (f : X ⟶ₖ Y) (b : ℤ) : Prop :=
  ∀ i ≤ b, Function.Bijective (f.H i)

variable {f : X ⟶ₖ Y} {g : Y ⟶ₖ Z}

lemma Qiso.qisoLE (h : f.Qiso) (b : ℤ) : f.QisoLE b := fun i _ => h i

namespace QisoLE

lemma mono (h : f.QisoLE b) {a : ℤ} (e : a ≤ b) : f.QisoLE a :=
  fun i hi => h i (hi.trans e)

lemma comp (hg : g.QisoLE b) (hf : f.QisoLE b) : (g.comp f).QisoLE b := by
  intro i hi; rw [comp_H]; exact (hg i hi).comp (hf i hi)

lemma cancel_left (hg : g.QisoLE b) (h : (g.comp f).QisoLE b) : f.QisoLE b := by
  intro i hi
  apply ((hg i hi).of_comp_iff' _).mp
  simpa only [comp_H] using! h i hi

lemma cancel_right (hf : f.QisoLE b) (h : (g.comp f).QisoLE b) : g.QisoLE b := by
  intro i hi
  apply (Function.Bijective.of_comp_iff _ (hf i hi)).mp
  simpa only [comp_H] using! h i hi

end QisoLE

lemma injective_H_of (f : X ⟶ₖ Y) {i j : ℤ} (h : i+1=j)
    (hs : Function.Surjective (f.f i)) (hi : Function.Injective (f.f j)) :
    Function.Injective (f.H j) := by
  rw [H_inj_iff]
  intro x _ hx
  obtain ⟨y,w⟩ := hx.exists_d_eq h
  obtain ⟨z,rfl⟩ := hs y
  exact (bdry_iff h _).mpr ⟨z, hi (by rw [← f.comm, w])⟩

lemma surjective_H_of (f : X ⟶ₖ Y) {i j : ℤ} (h : i+1=j)
    (hs : Function.Surjective (f.f i)) (hi : Function.Injective (f.f j)) :
    Function.Surjective (f.H i) := by
  rw [H_surj_iff]
  intro x hx
  obtain ⟨y,rfl⟩ := hs x
  exact ⟨y, (cycle_iff h _).mpr (hi (by rw [← f.comm, hx.d_zero, map_zero])), by simp⟩

end Hom

lemma fiber.H_zero_iff {i j : ℤ} (h : i+1=j) (f : X ⟶ₖ Y) :
    Subsingleton ((fiber f).H j) ↔ Function.Surjective (f.H i) ∧ Function.Injective (f.H j) :=
  ⟨fun hv => ⟨surj_of_exact_zero ((les f).right h) hv, inj_of_exact_zero ((les f).mid _) hv⟩,
   fun hs => zero_of_exact_surj_inj ((les f).right h) ((les f).left h) ((les f).mid j) hs.1 hs.2⟩

lemma Hom.QisoLE.fiber_H_zero {f : X ⟶ₖ Y} (hf : f.QisoLE b) (j) (hj : j ≤ b) :
    Subsingleton ((fiber f).H j) :=
  (fiber.H_zero_iff (sub_add_cancel j 1) f).mpr ⟨(hf _ (by omega)).2, (hf j hj).1⟩

end

namespace Tower.Hom

open CategoryTheory

variable {X : ℕ → Cx} {Y : ℕ → Cx}
variable {T : Tower X} {U : Tower Y}
variable (f : T.Hom U)

lemma π_totFiber :
    f.fiber.π.comp f.totFiber.hom = Cx.fiber.map T.π U.π (π_tot f).symm := by
  ext
  all_goals simp

lemma tot_fiber_H_zero (i)
    (h : ∀ p, Subsingleton ((Cx.fiber (f.app p)).H (vdeg i p))) :
    Subsingleton ((Cx.fiber f.tot).H i) := by
  have := f.fiber.exact_of_columns i h
  exact (iso_qiso f.totFiber i).1.subsingleton

lemma injective_tot_H (i)
    (hs : ∀ p, Function.Surjective ((f.app p).H (vdeg (i-1) p)))
    (hi : ∀ p, Function.Injective ((f.app p).H (vdeg i p))) :
    Function.Injective (f.tot.H i) :=
  inj_of_exact_zero ((Cx.fiber.les _).mid i)
    (f.tot_fiber_H_zero i fun p => (Cx.fiber.H_zero_iff (by vomega) _).mpr ⟨hs p, hi p⟩)

lemma lift_tot_H {i} (y : U.tot.H i)
    (h0 : ∃ x, (f.app 0).H i x = U.π.H i y)
    (h : ∀ p, Subsingleton ((Cx.fiber (f.app (p+1))).H (vdeg (i+1) (p+1)))) :
    ∃ x, f.tot.H i x = y := by
  apply ((Cx.fiber.les _).right rfl y).mp
  apply (iso_qiso f.totFiber (i+1)).1
  apply f.fiber.edge_injective _ (fun p => f.fiber.exact_H_subsingleton p (h p))
  rw [map_zero, map_zero, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, π_totFiber,
    ← Cx.fiber.naturality]
  exact ((Cx.fiber.les _).right rfl _).mpr h0

lemma surjective_tot_H (i)
    (hs : ∀ p, Function.Surjective ((f.app p).H (vdeg i p)))
    (hi : ∀ p, Function.Injective ((f.app (p+1)).H (vdeg (i+1) (p+1)))) :
    Function.Surjective (f.tot.H i) := by
  intro y
  have hh := hs 0
  rw [show vdeg i 0 = i by vomega] at hh
  exact f.lift_tot_H y (hh _) fun p =>
    (Cx.fiber.H_zero_iff (by vomega) _).mpr ⟨hs _, hi p⟩

lemma qisoLE_tot {b} (h : ∀ p, (f.app p).QisoLE b) : f.tot.QisoLE b :=
  fun i _ =>
    ⟨f.injective_tot_H i (fun p => (h p _ (by vomega)).2) (fun p => (h p _ (by vomega)).1),
     f.surjective_tot_H i (fun p => (h p _ (by vomega)).2) (fun _ => (h _ _ (by vomega)).1)⟩

end Tower.Hom
end OAI.NumberTheory.Transcendence.Cx
