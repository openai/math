module

public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.Comparison
public import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Evaluation
import OAI.NumberTheory.Transcendence.Arcs.Gap.L2

/-!
# Lattice plans with scores

Syntax to prescribe the scored join-meet parts of the approximations.
As with `Seed`, through the cloud the shape is fixed; here bounded
shift data needn't be fixed.

Uses `OAI.NumberTheory.Transcendence.Schanuel.Pairing.Read` syntax and sealing. Series credits in
`Syntax` and `CompatibleLocalPrices.Air`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel ShiftedLattice Presentation Filter Topology

variable {ι : Type}

/-- Join-meet term on labels with through-cloud score data.
Both score fields (sequence on the label, scalar at the leaf) are in raw units;
they add. -/
abbrev Sheet (ι : Type) (α : Type*) := ShearCalibration (α × (ι → ℝ))

/-- Join-meet term on scored gates. -/
abbrev Plan (G : Reg ι → Type*) (X : Reg ι) := Sheet ι (Script G X)

namespace Sheet

variable {α : Type*}

/-- Score bounds. -/
def Marks (B : ℝ) (p : Sheet ι α) : Prop :=
  p.All fun a s => ∀ i, |a.2 i| + |s| ≤ B

lemma Marks.mono {B C : ℝ} {p : Sheet ι α}
    (h : Marks B p) (l : B ≤ C) :
    Marks C p :=
  h.imp fun _ _ h i => (h i).trans l

variable {W : Type*} [Lattice W] [Book W]

def play (U : Ultrafilter ι) (f : α → W) (p : Sheet ι α) : W :=
  p.read fun a => shift (f a.1) (limUnder U a.2)

variable (U : Ultrafilter ι) (f : α → W)

lemma play_leaf (a : α) (t : ι → ℝ) (s : ℝ) :
    play U f (.leaf (a,t) s) = shift (f a) (limUnder U t + s) :=
  shift_shift _ _ _

lemma play_sup (p q : Sheet ι α) :
    play U f (p.sup q) = p.play U f ⊔ q.play U f :=
  rfl

lemma play_inf (p q : Sheet ι α) :
    play U f (p.inf q) = p.play U f ⊓ q.play U f :=
  rfl

lemma play_guard (a : α) (w : ℝ) (p : Sheet ι α) :
    play U f (p.guard (a,0) w) = clip (p.play U f) (f a) w := by
  have : limUnder U (0 : ι → ℝ) = 0 := tendsto_const_nhds.limUnder_eq
  rw [play, Pairing.Term.read_guard, this, shift_zero]
  rfl

lemma strip_play (p : Sheet ι α) {a : α} {w : ℝ} (h : p.Sealed (a,0) w) :
    Strip (p.play U f) (f a) w := by
  rcases h with ⟨hw, q, rfl⟩
  rw [play_guard]
  exact clip_strip _ _ hw

lemma play_congr (p : Sheet ι α) {g : α → W}
    (h : p.All fun a _ => f a.1 = g a.1) :
    p.play U f = p.play U g :=
  p.interp_congr fun _ ha =>
    congrArg (shift · _) (Pairing.Term.all_iff.mp h _ ha)

lemma dist_play [MetricSpace W] [Priced W] (p : Sheet ι α) (g : α → W)
    {d : ℝ} (h : p.All fun a _ => dist (f a.1) (g a.1) ≤ d) :
    dist (p.play U f) (p.play U g) ≤ p.size * d := by
  induction p with
  | leaf a =>
    rcases a with ⟨a,t⟩
    rw [play_leaf, play_leaf, dist_shift, Pairing.Term.size, Nat.cast_one, one_mul]
    exact h
  | sup _ _ i j =>
    rw [play_sup, play_sup, Pairing.Term.size, Nat.cast_add, add_mul]
    exact (dist_sup_le ..).trans (add_le_add (i h.1) (j h.2))
  | inf _ _ i j =>
    rw [play_inf, play_inf, Pairing.Term.size, Nat.cast_add, add_mul]
    exact (dist_inf_le ..).trans (add_le_add (i h.1) (j h.2))

end Sheet

/-- Re-export through a private import. -/
lemma tendsto_score {U : Ultrafilter ι} {t : ι → ℝ} {B : ℝ}
    (h : ∀ᶠ i in U, |t i| ≤ B) :
    Tendsto t U (𝓝 (limUnder U t)) :=
  Arcs.Scene.Gap.tendsto_ultra_of_abs h

lemma lim_score {U : Ultrafilter ι} {t : ι → ℝ} {B : ℝ}
    (h : ∀ᶠ i in U, |t i| ≤ B) :
    |limUnder U t| ≤ B :=
  le_of_tendsto (tendsto_score h).abs h

namespace Plan

variable {G : Reg ι → Type*} {X Y : Reg ι}

/-- Only using primitives already present in a given seed. -/
def Reads (x : Seed G X) (p : Plan G Y) : Prop :=
  p.All fun a _ => a.1.gates ⊆ x.gates

lemma Reads.given {p : Plan G Y} {x : Seed G X} (h : Reads x p)
    {P : ∀ X, G X → Prop} (g : x.All P) :
    p.All fun a _ => a.1.All P :=
  h.imp fun _ _ l => Script.all_iff.mpr fun _ h => Seed.all_iff.mp g _ (l h)

/-- Size and score bounds, on scale R. -/
structure Form (R : ℝ) (M : ℕ) (p : Plan G X) : Prop where
  size : p.size ≤ M
  depth : p.All fun a _ => a.1.depth ≤ M
  marks : p.Marks (M * R)

lemma Form.mono {R : ℝ} {M N : ℕ} {p : Plan G X} (h : Form R M p)
    (hR : 0 ≤ R) (l : M ≤ N) :
    Form R N p where
  size := h.size.trans l
  depth := h.depth.imp fun _ _ v => v.trans l
  marks := h.marks.mono (by gcongr)

/-- Final clip about the baseline. -/
abbrev Guard (w : ℝ) (p : Plan G X) : Prop :=
  p.Sealed (Script.ident X, 0) w

end Plan

end OAI.NumberTheory.Transcendence.VolumeComparison
