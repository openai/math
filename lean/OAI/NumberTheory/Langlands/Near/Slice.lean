module

public import OAI.NumberTheory.Langlands.Near.Tower

/-!
# Completed sample levels
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

variable {X H : Type} [Group H]

lemma continuous_deck {B : Type} [NormedCommRing B] (k : H) :
    Continuous (deck (X := X) (B := B) k) :=
  AddMonoidHomClass.continuous_of_bound _ 1 (fun f => by rw [norm_deck,one_mul])

variable [TopologicalSpace H] {p : ℕ} [Fact p.Prime] {R : Scalars X (Cp p)}

namespace Samples

variable (S : Samples R H)

def basic (U : Levels H) : Scalars (X × H) (Cp p) where
  carrier := {f | f ∈ S.A ∧ Level U f}
  add_mem' h g := ⟨add_mem h.1 g.1, h.2.add g.2⟩
  mul_mem' h g := ⟨mul_mem h.1 g.1, h.2.mul g.2⟩
  algebraMap_mem' _ := ⟨S.A.algebraMap_mem _, fun k _ => AlgHom.commutes (deck k) _⟩

def slice (U : Levels H) := (S.basic U).topologicalClosure

variable {U : Levels H}

lemma slice_mem {f} (hf : f ∈ S.A) (hu : Level U f) : f ∈ S.slice U :=
  (S.basic U).le_topologicalClosure ⟨hf,hu⟩

lemma slice_base (U : Levels H) {a} (ha : a ∈ R) : base a ∈ S.slice U :=
  S.slice_mem (S.lift ha) (level_base _ _)

lemma closed_slice (U : Levels H) : IsClosed (S.slice U : Set (Column X H (Cp p))) :=
  (S.basic U).isClosed_topologicalClosure

lemma slice_ind {Z : Set (Column X H (Cp p))} {f} (hf : f ∈ S.slice U)
    (hz : IsClosed Z) (h : ∀ g ∈ S.A, Level U g → g ∈ Z) : f ∈ Z :=
  closure_minimal (s := (S.basic U : Set (Column X H (Cp p))))
    (fun g m => h g m.1 m.2) hz hf

lemma slice_anti : Antitone S.slice := fun _ _ e _ hf =>
  S.slice_ind hf (S.closed_slice _) (fun _ m b => S.slice_mem m (b.mono e))

lemma level_slice {f} (hf : f ∈ S.slice U) : Level U f := fun k hk =>
  without_expected_type S.slice_ind hf (isClosed_eq (continuous_deck k) continuous_id)
    (fun _ _ b => b _ hk)

lemma deck_slice (k : H) {f} (hf : f ∈ S.slice U) : deck k f ∈ S.slice U :=
  without_expected_type S.slice_ind hf ((S.closed_slice U).preimage (continuous_deck k))
    (fun _ m b => S.slice_mem (S.move _ m) (b.moved _))

variable [IsTopologicalGroup H] [CompactSpace H]

lemma scalar_slice {a} (ha : base a ∈ S.slice U) : a ∈ R.topologicalClosure := by
  apply div_nat_mem _ (Fintype.card_ne_zero (α := Cell U))
  rw [← sumAt_base (rep U)]
  exact S.slice_ind ha (R.isClosed_topologicalClosure.preimage (continuous_sumAt _))
    (fun _ m b => R.le_topologicalClosure (S.trace_rep m b))

end Samples

namespace Purity

open ArithmeticGeometry.Langlands

variable [IsTopologicalGroup H] [CompactSpace H] {S : Samples R H} (pu : Purity S)
include pu

lemma slice_trace (U : Levels H) {v : ℝ} (h : 1 < v) :
    ∃ f ∈ S.slice U, sumAt (rep U) f = 1 ∧ ‖f‖ ≤ v := by
  classical
  obtain ⟨d⟩ := pu.almost U v h
  refine ⟨infl (code U) (d.g 1 * d.f 1),
    S.slice_mem (((S.atLevel_iff U).mp (mul_mem (d.g_mem _) (d.f_mem _))))
      (level_infl _ _), ?_, ?_⟩
  · rw [sum_rep_infl,d.dual.trace]
  · rw [norm_infl (code_surj U)]
    exact (norm_mul_le ..).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (d.forward _)).trans (d.back _))

lemma slice_roots [Nonempty X] (U : Levels H) {r : ℝ} (lo : err p < r) (hi : r ≤ 1) :
    Roots p (S.slice U) r := by
  classical
  intro f hf b
  obtain ⟨g,⟨m,l⟩,near⟩ := Metric.mem_closure_iff.mp hf r ((err_pos p).trans lo)
  obtain ⟨a,rfl⟩ := l.down
  rw [dist_eq_norm_sub] at near
  have bound := NA.sub_le b (near.le.trans hi)
  rw [sub_sub_cancel,norm_infl (code_surj U)] at bound
  obtain ⟨y,ym,yb,gap⟩ := (pu.almost U).roots pu.roots lo hi a m bound
  exact ⟨infl (code U) y, S.slice_mem ym (level_infl _ _),
    by rwa [norm_infl (code_surj U)],
    NA.sub_trans_le near.le (by rwa [← map_pow, ← map_sub,norm_infl (code_surj U)])⟩

end Purity
end OAI.NumberTheory.Langlands.Near
