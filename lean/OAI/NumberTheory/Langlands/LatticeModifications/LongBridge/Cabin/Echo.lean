module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Prism.Pledge

/-! Hooks make a pledge. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open Filter Pane
open scoped ENNReal Topology
variable [Serre.Available.{0}] {I : Type} {g : PIT.Fog I} {d : Dial g}
variable {A : Type} [GeneralizedBooleanAlgebra A] {μ : A → ℝ} {Ω : A}

namespace Cabin

variable {Y Z : g.world}
    {a : Cabin A d Y} {b : Cabin A d Z}
    {f : Mor Y Z} {u : Mor a.prism.X b.prism.X}

/-- Intertwining via icons. -/
structure Echo (a : Cabin A d Y) (b : Cabin A d Z) (f : Mor Y Z)
    (u : Mor a.prism.X b.prism.X) : Prop where
  left : a.icon.IsIso
  right : b.icon.IsIso
  sq : u ≫ₐ b.icon = a.icon ≫ₐ f

omit [GeneralizedBooleanAlgebra A] in
lemma exists_echo (ha : a.icon.IsIso) (hb : b.icon.IsIso) (f : Mor Y Z) :
    ∃ u, Echo a b f u := by
  refine ⟨(a.icon ≫ₐ f) ≫ₐ hb.iso.inv, ha, hb, ?_⟩
  change (_ ≫ₐ hb.iso.inv) ≫ₐ hb.iso.hom = _
  rw [Mor.seq_assoc, hb.iso.inv_hom, Mor.seq_aid]

omit [GeneralizedBooleanAlgebra A] in
lemma Echo.push (e : Echo a b f u) (S) :
    b.icon.push (u.push S) = f.push (a.icon.push S) := by
  rw [← Mor.seq_push, e.sq, Mor.seq_push]

omit [GeneralizedBooleanAlgebra A] in
lemma Echo.base (e : Echo a b f u) (h : f.push a.top ≤ b.top) :
    u.push a.prism.m ≤ b.prism.m := by
  apply e.right.monic.push_le_push.mp
  rw [e.push]
  exact h

abbrev Hooks (a : Cabin A d Y) (c : Clock) (s : Scope μ Ω) (j : ℚ)
    (H : (t : s.R.T) → s.R.M t → Sb Y) : Prop :=
  ∀ᶠ t in s.R.U.f, ∀ m, a.icon.pull (H t m) ⊓ a.prism.m =
    a.prism.leaf c j (s.cell m) t.1 0

lemma Echo.pledge {s : Scope μ Ω} {c : Clock} {j : ℚ}
    (e : Echo a b f u)
    (h : f.push a.top ≤ b.top)
    {H H'} (ha : a.Hooks c s j H) (hb : b.Hooks c s j H')
    (pays : ∀ k, Covers s k (fun t => f.push (H t (k t))) (fun t => H' t (k t))) :
    a.prism.Pledge b.prism c s j u where
  base := e.base h
  cell k := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (pays k)
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [ha, hb] with t ta tb
    apply ENNReal.div_le_div_right
    unfold Scope.mask
    rw [← ta, ← tb]
    apply error_test b.icon
    · rw [e.push]
      exact f.push_mono (Mor.push_le_iff.mpr inf_le_left)
    · exact le_inf inf_le_right
        (inf_le_left.trans ((u.push_mono inf_le_right).trans (e.base h)))

end Cabin
end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
