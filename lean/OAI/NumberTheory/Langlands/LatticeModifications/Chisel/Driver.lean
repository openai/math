module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chisel.Advice

/-!
# Geometry for slot advice consumption
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chisel
open FieldSetup FieldSetup.Scope.Quake Filter _root_.Topology Crystal
set_option autoImplicit false

universe u

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {q : l.Quake} {y : ℕ → S.QuakeShape}
  {I : Type u} {U : UFrame I} {v : I → Venue l y} {k : ℕ} {X : Plinth v k}

structure Base (q : l.Quake) (r : S.Reading) (c : ℝ) (a : S.clock.Osc → ℝ) : Prop where
  sound : Sound q c
  home {z} : z ∈ q.shape.cone r p → a + z ∈ (lot q r c).D

structure Day (X : Plinth v k) (β : I → ℝ) (c : ℝ) (i : I)
    (x : ((v i).quake k).Loupe X.reading) : Prop
    extends Base ((v i).quake k) X.reading c X.base where
  pos : 0 < β i
  root : x ∈ X.root i

def Driver (U : UFrame I) (X : Plinth v k) (β : I → ℝ) (c : ℝ) : Prop :=
  ∀ᶠ i in U.f, ∃ x, Day X β c i x

structure Facetable (U : UFrame I) (X : Plinth v k) (β : I → ℝ) (c : ℝ) : Prop where
  gate {D} : Advised U X β c D → Gate X.cone (fun z => D (X.tower β z))
  holes {D} : Advised U X β c D → X.NoHoles U β D
  turn {z η} : CanRise X.cone z η →
    ∃ G : X.Grille, G.Rooted U β z ∧
      ∀ D, Advised U X β c D → ∀ w, (∀ᶠ i in U.f, w i ∈ X.cone) → G.Entails U β z η w D

variable {r : S.Reading} {a z : S.clock.Osc → ℝ} {c : ℝ}

lemma Sound.cover (hq : Sound q c) (x : q.Loupe r) (hz : z ∈ (lot q r c).D) :
    ∃ W : (lot q r c).Window (Grain p), W.x = x ∧ z ∈ W.band ∧ Chart W 0 :=
  hq.axis.cover hq.toll le_rfl (add_zero _).le x hz

lemma lo_mem {W : (lot q r c).Window (Grain p)} (hz : z ∈ W.band) :
    W.lo ∈ (lot q r c).D :=
  W.valid ⟨le_rfl, fun i => ((hz i).1.trans (hz i).2).le⟩

namespace Priced
variable {f : q.Pair → ℝ} (h : Priced r c f)

include h

lemma bdd : BddBelow (Set.range f) := ⟨0, Set.forall_mem_range.mpr h.nonneg⟩

lemma regular (hq : Sound q c) : (lot q r c).Regular (Grain p) f where
  bdd := h.bdd
  cover x _ hz := by
    obtain ⟨W,he,hw,hW⟩ := hq.cover x hz
    exact ⟨W,he,hw,h.compare W hW (lo_mem hw)⟩

lemma valued {x : q.Loupe r} (hz : z ∈ (lot q r c).D) :
    0 ≤ (lot q r c).value f x z :=
  (lot q r c).le_value hz (fun y _ => h.nonneg y)

end Priced

abbrev level (X : Plinth v k) (β : I → ℝ) (i : I) (z : S.clock.Osc → ℝ) :=
  X.base + β i • z

variable {β : I → ℝ} {i : I} {x : ((v i).quake k).Loupe X.reading}
  (h : Day X β c i x)
include h

lemma Day.level_mem (hz : z ∈ X.cone) :
    level X β i z ∈ (lot ((v i).quake k) X.reading c).D :=
  h.home (X.goodCone.smul_mem h.pos hz)

lemma Day.tower_eq : X.tower β z i = x.shell (level X β i z) := by
  have hr : X.root i = some x := h.root
  simp [Plinth.tower,hr,level]

lemma Day.floor {f} (hf : Priced X.reading c f) (hz : z ∈ X.cone) {b} :
    (∀ y ∈ X.tower β z i, b ≤ f y) ↔
      b ≤ (lot ((v i).quake k) X.reading c).value f x (level X β i z) := by
  rw [h.tower_eq]
  exact ⟨fun hy => Slope.Pit.le_value _ (h.level_mem hz) hy,
    fun hy _ hy' => hy.trans (Slope.Pit.value_le _ hf.bdd hy')⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Chisel
