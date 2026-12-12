module

public import OAI.NumberTheory.Transcendence.Schanuel.Specialization.Stability
public import OAI.NumberTheory.Transcendence.Schanuel.Specialization.Paths
public import OAI.NumberTheory.Transcendence.Schanuel.Flags.Moment

/-!
# A path diagram at the center

Choose paths, slopes and a diagram from the generation theorem. A common degree bound makes
all the frames and arcs in the diagram admissible for specialization.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization

open Filter Holonomy Flags Variation Slices ArithmeticPlane

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {K : IntermediateField ℚ ℂ} {y z : Option ι → K}

structure PathDiagram (y z : Option ι → K) (d m : ℕ) where
  c : Center y z
  n : ℕ
  hd : d ≤ n
  hm : m < n
  g : Diagram (Option ι) n m d
  gen : Generated y z c.t g
  slope : g.D → Coord (Slots (Option ι) m) → K
  seed : g.F₀ = Flags.seed n (bigSite m c.t) slope
  N : ℕ
  large : (m+1) + d ≤ N
  r₀ : Ready N g.G₀ g.F₀
  r₁ : Ready N g.G₁ g.F₁
  r₂ : Ready N g.G₂ g.F₂
  r₃ : SetUp N g.G₃ g.F₃

namespace PathDiagram

lemma available [Generation] (h : Counterexample y z K.val.toRingHom) (d m : ℕ) :
    Nonempty (PathDiagram y z d m) := by
  obtain ⟨c⟩ := Center.exists h
  let n := m+1+d
  have hd : d ≤ n := Nat.le_add_left _ _
  have hm : m < n := by omega
  have ht : Algebra.trdeg ℚ K < Cardinal.aleph0 := by simp [h.trdeg]
  obtain ⟨g, hg⟩ := Generation.produce ht y z c.t c.points c.logs hm hd
  obtain ⟨s, hs⟩ := hg.seeded
  have a := eventually_ready hg.weight₀ hg.trans₀.1
  have b := eventually_ready hg.weight₁ hg.trans₁.1
  have e := eventually_ready hg.weight₂ hg.trans₂.1
  have f := eventually_setUp g.F₃ hg.weight₃
  have h₀ := eventually_ge_atTop (m+1+d)
  obtain ⟨N, r₀, r₁, r₂, r₃, hl⟩ := (a.and (b.and (e.and (f.and h₀)))).exists
  exact ⟨⟨c, n, hd, hm, g, hg, s, hs, N, hl, r₀, r₁, r₂, r₃⟩⟩

variable {d m : ℕ} (e : PathDiagram y z d m)

abbrev base : Holonomy.Site e.c.pole (Slots (Option ι) m) := bigSite m e.c.t

def solo (j : e.g.D) : Arc (Big e.n (Option ι) m) where
  degree := deg
  basis u := (Holonomy.cmp e.n (e.base.ray (algebraMap K ℂ ∘ e.slope j) u))⁻¹

lemma solo_weighs (j : e.g.D) (u : ℂ) : ((e.solo j).atPt u).SplitsWeights :=
  (gradedScaling_cmp _ _).ge.inv

lemma pieces (u : ℂ) :
    Pieces (e.g.F₀.atPt u) (fun j => (e.solo j).atPt u) := by
  rw [e.seed]
  exact ⟨fun _ _ => rfl, Matrix.glBlockDiagonal_inv_val _⟩

lemma pieces₀ :
    Pieces e.g.G₀ (fun j => (e.solo j).atPt 0) :=
  e.gen.center.symm ▸ e.pieces 0

lemma ready (j : e.g.D) :
    Ready e.N ((e.solo j).atPt 0) (e.solo j) :=
  e.r₀.slice e.pieces₀ e.pieces j

lemma deg_le : ∀ i : Big e.n (Option ι) m, deg i ≤ e.N :=
  (e.ready (Classical.arbitrary _)).boundF

end PathDiagram

end OAI.NumberTheory.Transcendence.Schanuel.Specialization
