module

public import OAI.NumberTheory.ShaFiniteness.Ops.Term
public import OAI.NumberTheory.ShaFiniteness.Ops.Space

/-!
# Centering by copies

Orthogonality/additivity on copying an atom in disjoint addresses
implies it pairs nonpositively with every test invariant under gates
on its (infinite) block.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Tensor
open OAI.NumberTheory.HeckeWeil.AR Ops Filter Topology

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

open Set hiding pair_comm

variable {A D : Set ℕ}

def Both (s : Site w B) (x y : V → s.X) : Prop :=
  pair (s.price y) (s.price x) = 0 ∧
    s.price (fun v => cadd (x v) (y v)) = cadd (s.price x) (s.price y)

/-- An atom whose copies already satisfy the product property with all
atoms on addresses outside their block. -/
def Good (s : Site w B) (c : V → Chamber) : Prop :=
  ∀ (e : ℕ ↪ ℕ) (d : V → Chamber), (∀ v, (d v).On (range e)ᶜ) →
    Both s (s.meter.eval ∘ readdr e c) (s.meter.eval ∘ d)

omit [FlagTheory.{1}] in
lemma embedding_into (ha : A.Infinite) : ∃ f : ℕ ↪ ℕ, range f ⊆ A := by
  exact ⟨(ha.natEmbedding _).trans (.subtype _), range_subset_iff.mpr fun n => (ha.natEmbedding _ n).2⟩

variable {s : Site w B} {c : V → Chamber} (good : Good s c)
variable (e : ℕ ↪ ℕ) (y : s.X) (hy : ∀ g : Gate, g.On (range e) → s.meter.act g y = y)
include good hy

private lemma copies (n : ℕ) :
    let x := s.atom (readdr e c)
    ∃ d, size (s.atom d) ^ 2 = n * size x ^ 2 ∧ n * pair x y ≤ pair (s.atom d) y := by
  intro x
  induction n with
  | zero =>
    refine ⟨fun _ => ⟨1, 0⟩, ?_⟩
    simp [Site.atom, Function.comp_def, ← Pi.zero_def, s.law.zero]
  | succ n ih =>
    obtain ⟨d, energy, gain⟩ := ih
    obtain ⟨f, hf⟩ := embedding_into
      ((infinite_range_of_injective e.injective).sdiff (addresses d).finite_toSet)
    let b := readdr f c
    have hd : ∀ v, (d v).On (range f)ᶜ :=
      (addresses_subset d).mp (fun _ i j => (hf j).2 i)
    obtain ⟨zero, eq⟩ := good f d hd
    change pair (s.atom d) (s.atom b) = 0 at zero
    let k := fun v => (b v).combine (d v)
    have sum : s.atom k = cadd (s.atom d) (s.atom b) :=
      (congrArg s.price (funext fun v => s.meter.eval_combine
        ((c v).rename_range f) (hd v) disjoint_compl_right)).trans (eq.trans (cadd_comm ..))
    obtain ⟨g, support, move⟩ := s.meter.realize_rename e f (addresses c)
    have X : s.meter.act g x = s.atom b :=
      s.act_atom (fun v => move _ (on_addresses c v))
    have Y := hy g (support.mono (union_subset (image_subset_range _ _)
      ((image_subset_range _ _).trans (fun _ i => (hf i).1))))
    refine ⟨k, ?_, ?_⟩
    · rw [sum, size_sq_cadd, zero, energy, ← X, size_gateAct, Nat.cast_succ]; ring
    · have same : pair x y = pair (s.atom b) y :=
        (pair_gateAct s.meter.action g x y).symm.trans (congrArg₂ pair X Y)
      rw [sum, Nat.cast_succ, add_mul, one_mul]
      exact (add_le_add gain same.le).trans (pair_cadd ..)

lemma Good.center : pair y (s.atom (readdr e c)) ≤ 0 := by
  rw [pair_comm]
  set x := s.atom (readdr e c)
  by_contra! h
  have p : 0 < pair x y ^ 2 := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (size x ^ 2 * size y ^ 2 / pair x y ^ 2)
  have pos : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
  obtain ⟨d, energy, gain⟩ := copies good e y hy n
  change _ = _ * size x ^ 2 at energy
  change _ * pair x y ≤ _ at gain
  have sq := pow_le_pow_left₀ (by positivity) (gain.trans (pair_le _ _)) 2
  rw [mul_pow, mul_pow, energy] at sq
  linarith only [sq, mul_lt_mul_of_pos_left ((div_lt_iff₀ p).mp hn) pos]

end OAI.NumberTheory.ShaFiniteness.Tensor
