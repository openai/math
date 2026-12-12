module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.LiteralProduct
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Radius

/-!
# Presentation equivalence by layout and output permutations
-/

@[expose] public noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

namespace PP

variable {A B C : Type}

/-- Equivalence of solution spaces by permuting ports and outputs. -/
def Track (p : PP A) (q : PP B) (e : A ≃ B) : Prop :=
  ∃ σ : p.portLayout.port ≃ q.portLayout.port,
    p.portLayout.net.Local q.portLayout.net σ ∧
    ∀ v x, p.Sol v x ↔ q.Sol (v ∘ σ.symm) (x ∘ e.symm)

lemma Track.refl (p : PP A) : Track p p (.refl _) :=
  ⟨.refl _, fun _ _ _ => id, fun _ _ => Iff.rfl⟩

lemma Track.trans {p : PP A} {q : PP B} {r : PP C} {e : A ≃ B} {f : B ≃ C}
    (h : Track p q e) (k : Track q r f) : Track p r (e.trans f) := by
  obtain ⟨σ,hσ,hs⟩ := h
  obtain ⟨τ,hτ,ks⟩ := k
  exact ⟨σ.trans τ, hτ.comp hσ, fun v x => (hs v x).trans (ks _ _)⟩

lemma Track.symm {p : PP A} {q : PP B} {e : A ≃ B}
    (h : Track p q e) : Track q p e.symm := by
  obtain ⟨σ,hσ,hs⟩ := h
  exact ⟨σ.symm, hσ.symm, fun v x => by rw [hs]; simp [Function.comp_def]⟩

lemma track_reindex (p : PP A) (e : A ≃ B) : Track p (p.reindex e) e :=
  ⟨.refl _, fun _ _ _ => id, fun _ _ => by simp [sol_reindex, Function.comp_def]; rfl⟩

variable [Fintype A] [Fintype B] [Fintype C]

lemma track_swap (p : PP A) (q : PP B) : Track (p.prod q) (q.prod p) (.prodComm A B) :=
  ⟨.prodComm .., fun _ _ _ h => ⟨h.2,h.1⟩, sol_prod_swap p q⟩

lemma track_assoc (p : PP A) (q : PP B) (r : PP C) :
    Track ((p.prod q).prod r) (p.prod (q.prod r)) (.prodAssoc A B C) :=
  ⟨.prodAssoc .., fun _ _ _ h => ⟨h.1.1,h.1.2,h.2⟩, sol_prod_assoc p q r⟩

lemma track_gens (g : Gen A) (k : Gen B) :
    Track (g.pp.prod k.pp) (g.prod k).pp (.refl _) :=
  ⟨.refl _, fun _ _ _ => id,
    fun v x => (sol_prod_gens g k v x).trans (sol_pp ..).symm⟩

lemma track_unit_right (p : PP A) (y : ℝ) :
    Track (p.prod (wire y Unit)) p (.prodPUnit A) := by
  refine ⟨.prodPUnit _, fun _ _ _ h => h.1, fun v x => ?_⟩
  rw [sol_prod_wire_right]
  exact ⟨fun h => h (), fun h _ => h⟩

lemma track_unit_left (p : PP A) (y : ℝ) :
    Track ((wire y Unit).prod p) p (.punitProd A) :=
  (track_swap _ _).trans (track_unit_right p y)

lemma track_pulse [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq B]
    {L : Layout ℝ A} {K : Layout ℝ B}
    (e : A ≃ B) (h : L.Local K e) :
    Track (Gen.pulse L).pp (Gen.pulse K).pp e := by
  refine ⟨e,h,fun v x => ?_⟩
  rw [sol_pp, sol_pp]
  change (1 : Matrix A A ℂ) *ᵥ v = x ↔
    (1 : Matrix B B ℂ) *ᵥ (v ∘ e.symm) = x ∘ e.symm
  rw [one_mulVec, one_mulVec]
  exact (e.symm.surjective.injective_comp_right).eq_iff.symm

lemma track_wires [Nonempty A] [Nonempty B] (y : ℝ) :
    Track ((wire y A).prod (wire y B)) (wire y (A × B)) (.refl _) := by
  unfold wire
  rw [Gen.wire_pulse, Gen.wire_pulse, Gen.wire_pulse]
  suffices Track ((Gen.pulse (.atom y A)).prod (Gen.pulse (.atom y B))).pp
      (Gen.pulse (.atom y (A × B))).pp (.refl _) from (track_gens ..).trans this
  rw [Gen.pulse_prod]
  exact track_pulse _ (fun _ _ _ h hy => Prod.ext (h.1 hy) (h.2 hy))

end PP

namespace Rep

variable {ι : Type} {W : Env ι} {d : Bulk ι} {X Y : Frame ι}

lemma lit_track {p : Rep W d X} {q : Rep W d Y} {e : ∀ i, X i ≃ Y i}
    (h : ∀ i, (p.pp i).Track (q.pp i) (e i)) :
    p.Lit q (fun i => (e i).pmat ℂ) := by
  choose σ hl ht using h
  refine lit_of_solution σ hl ?_
  intro i v x hx
  rw [Equiv.pmat_mulVec]
  exact (ht i v x).mp hx
