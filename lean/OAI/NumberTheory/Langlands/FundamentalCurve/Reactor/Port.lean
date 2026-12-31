module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Window
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Vault
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Witness

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Entangle MeasureTheory Filter Set Topology
open scoped ENNReal Matrix.Norms.Elementwise

variable {I : Type} {U : UFrame I} {s : I → ℝ} {X P : I → Plate}

/-- A pure summand whose top is winning. -/
structure Port (w : Window U s P) (X : I → Plate) where
  f : ∀ i, (X i).obj → (P i).obj
  emb : ∀ i, Emb (X i) (P i) (f i)
  win : w.Wins (fun i => f i ⊤)

namespace Port
variable {w : Window U s P} (r : Port w X)

abbrev ff (a : PSeq X) : PSeq P := fun i => r.f i (a i)
abbrev lim (a : PSeq X) := w.q (r.ff a)
abbrev roof := r.lim ⊤

lemma bot : r.ff ⊥ = ⊥ := funext fun i => (r.emb i).foot.bot

lemma rk_lim (a) :
    Tendsto (fun i => s i * rk (a i)) U.f (𝓝 (rk (r.lim a))) :=
  (w.q.tendsto_rk _).congr fun i => congrArg _ ((r.emb i).rank _)

lemma inf (a b) : r.lim (a ⊓ b) = r.lim a ⊓ r.lim b :=
  (congrArg w.q (show r.ff _ = r.ff a ⊓ r.ff b from
    funext fun i => (r.emb i).inf ..)).trans (map_inf w.q _ _)

lemma sup (a b) : r.lim (a ⊔ b) = r.lim a ⊔ r.lim b :=
  (congrArg w.q (show r.ff _ = r.ff a ⊔ r.ff b from
    funext fun i => (r.emb i).foot.sup ..)).trans (map_sup w.q _ _)

lemma mono : Monotone r.lim := fun _ _ h => inf_eq_left.mp (by rw [← r.inf,inf_eq_left.mpr h])

lemma reg_ff (a) : PReg U (r.ff a) ↔ PReg U a :=
  eventually_congr (.of_forall fun i => (r.emb i).reg _)

lemma d_lim {a} (h : w.Wins (r.ff a)) (T) :
    Tendsto (fun i => s i * (X i).c.d T (a i)) U.f (𝓝 (w.view.c.d T (r.lim a))) := by
  apply (h.tendsto T).congr'
  exact ((r.reg_ff _).mp h.regular).mono fun i u =>
    congrArg _ ((r.emb i).d _ u)

lemma pure {x} (le : x ≤ r.roof) (reg : w.view.c.reg x) :
    ∃ a, r.lim a = x ∧ w.Wins (r.ff a) := by
  obtain ⟨b,rfl,h⟩ := w.law.attain x reg
  choose a ha using fun i => (r.emb i).onto (b i ⊓ r.f i ⊤) inf_le_right
  refine ⟨a,?_⟩
  rw [lim,show r.ff a = b ⊓ r.ff ⊤ from funext ha,map_inf w.q]
  exact ⟨inf_eq_left.mpr le,w.law.nest_lower h r.win le⟩

lemma tab_lim {a b} (ha : w.Wins (r.ff a)) (hb : w.Wins (r.ff b))
    (h : a ≤ b) {T} (ht : T ∈ ST.K) (t) :
    Tendsto (fun i => s i * tab (X i) T (h i) t)
      U.f (𝓝 (tab w.view T (r.mono h) t)) := by
  apply (w.law.interval T ht ha hb (fun i => (r.emb i).mono (h i)) (r.mono h) t).congr'
  exact ((r.reg_ff _).mp ha.regular).mono fun i u =>
    congrArg _ ((r.emb i).tab_eq u _ _ _)


end Port
end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
