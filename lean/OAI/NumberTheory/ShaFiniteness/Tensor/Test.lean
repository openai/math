module

public import OAI.NumberTheory.ShaFiniteness.Ops.Space
public import OAI.NumberTheory.ShaFiniteness.Ops.Term
public import OAI.NumberTheory.ShaFiniteness.Flags.Sample

/-!
# Countable tests for lexicographic optimization

Variant with a richer syntax (lattice operations and shifts), and
atom energies themselves prioritized lexicographically, rather than via
one summable series. For comparisons, we only need the preservation of
traces. The tests are:

* Atom: maximize squared size.
* Lattice join: minimize trace.
* Other: maximize trace.

We interleave all these tests using codes which place the children
of an expression before the expression itself.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Tensor
open OAI.NumberTheory.HeckeWeil.AR Ops Filter Topology

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

abbrev Query (V : Type) := V → Chamber.Sample

def question (q : Query V) : V → Chamber := Chamber.ofSample ∘ q

/-- Test expressions (addresses can be renamed at evaluation). -/
inductive Test (V : Type) where
  | atom (q : Query V)
  | zero
  | lift (x : Test V) (a : ℚ)
  | stretch (x : Test V) (a : ℚ)
  | join (x y : Test V)
  | meet (x y : Test V)

namespace Test

section
omit [FlagTheory.{1}]

def queryCode (V : Type) [Fintype V] : Query V ↪ ℕ :=
  ⟨_, (Countable.exists_injective_nat _).choose_spec⟩

def code : Test V → ℕ
  | atom q => Nat.pair 0 (queryCode V q) + 1
  | zero => Nat.pair 1 0 + 1
  | lift x a => Nat.pair 2 (Nat.pair x.code (Encodable.encode a)) + 1
  | stretch x a => Nat.pair 3 (Nat.pair x.code (Encodable.encode a)) + 1
  | join x y => Nat.pair 4 (Nat.pair x.code y.code) + 1
  | meet x y => Nat.pair 5 (Nat.pair x.code y.code) + 1

lemma code_injective : Function.Injective (code (V := V)) := by
  intro x y
  induction x generalizing y <;> cases y <;>
    simp [code, Nat.pair_eq_pair, Encodable.encode_injective.eq_iff] <;> grind

variable (x y : Test V) (a : ℚ)

lemma lt_code_lift : x.code < (lift x a).code := by
  rw [code]; exact Nat.lt_succ_of_le ((Nat.left_le_pair ..).trans (Nat.right_le_pair ..))

lemma lt_code_stretch : x.code < (stretch x a).code := by
  rw [code]; exact Nat.lt_succ_of_le ((Nat.left_le_pair ..).trans (Nat.right_le_pair ..))

lemma lt_code_join₁ : x.code < (join x y).code := by
  rw [code]; exact Nat.lt_succ_of_le ((Nat.left_le_pair ..).trans (Nat.right_le_pair ..))

lemma lt_code_join₂ : y.code < (join x y).code := by
  rw [code]; exact Nat.lt_succ_of_le ((Nat.right_le_pair ..).trans (Nat.right_le_pair ..))

lemma lt_code_meet₁ : x.code < (meet x y).code := by
  rw [code]; exact Nat.lt_succ_of_le ((Nat.left_le_pair ..).trans (Nat.right_le_pair ..))

lemma lt_code_meet₂ : y.code < (meet x y).code := by
  rw [code]; exact Nat.lt_succ_of_le ((Nat.right_le_pair ..).trans (Nat.right_le_pair ..))

end

def eval (s : Site w B) (e : ℕ ↪ ℕ) : Test V → s.X
  | atom q => s.atom (readdr e (question q))
  | zero => 0
  | lift x a => shift (x.eval s e) a
  | stretch x a => dil a (x.eval s e)
  | join x y => x.eval s e ⊔ y.eval s e
  | meet x y => x.eval s e ⊓ y.eval s e

lemma eval_atom (s : Site w B) (q) :
    (atom q).eval s (.refl _) = s.atom (question q) := by
  rw [eval]
  exact congrArg s.atom (funext fun v => Chamber.rename_refl _)

def result (s : Site w B) (e : ℕ ↪ ℕ) (x : Test V) : ℝ :=
  let v := x.eval s e
  match x with
  | atom _ => size v ^ 2
  | join .. => - len v
  | _ => len v

lemma eval_transfer {u s} {t : Site w B} (f : Transfer u s t)
    (e : ℕ ↪ ℕ) (x : Test V) :
    f.Rel (fun i => x.eval (s i) e) (x.eval t e) := by
  induction x with
  | atom => simp only [eval]; exact f.atom _
  | zero => simp only [eval]; exact f.zero
  | lift _ _ ih => simp only [eval]; exact f.shift ih _
  | stretch _ _ ih => simp only [eval]; exact f.dil ih _
  | join _ _ ih ik => simp only [eval]; exact f.sup ih ik
  | meet _ _ ih ik => simp only [eval]; exact f.inf ih ik

lemma result_transfer {u s} {t : Site w B} (f : Transfer u s t)
    (e : ℕ ↪ ℕ) (x : Test V) :
    Tendsto (fun i => x.result (s i) e) u (𝓝 (x.result t e)) := by
  have h := x.eval_transfer f e
  cases x with
  | atom => exact (f.size_limit h).pow _
  | join => exact (f.trace h).neg
  | _ => exact f.trace h

variable (s : Site w B) (e : ℕ ↪ ℕ)

private lemma locality (x : Test V) :
    ∃ A : Finset ℕ, ∀ g : Gate, (∀ z : Chamber, z.On A →
      s.meter.act g (s.meter.eval z) = s.meter.eval (z.rename e)) →
    gateAct s.meter.action g (x.eval s (.refl _)) = x.eval s e := by
  induction x with
  | atom q =>
    refine ⟨addresses (question q), fun g h => ?_⟩
    rw [eval_atom, eval]
    exact s.act_atom fun v => h _ (on_addresses _ v)
  | zero => exact ⟨∅, by simp [eval]⟩
  | lift _ _ ih =>
    obtain ⟨A, hA⟩ := ih
    exact ⟨A, fun g h => by rw [eval, eval, gateAct_shift, hA g h]⟩
  | stretch _ _ ih =>
    obtain ⟨A, hA⟩ := ih
    exact ⟨A, fun g h => by rw [eval, eval, gateAct_dil, hA g h]⟩
  | join _ _ ih ik | meet _ _ ih ik =>
    obtain ⟨A, hA⟩ := ih
    obtain ⟨D, hD⟩ := ik
    refine ⟨A ∪ D, fun g h => ?_⟩
    rw [Finset.coe_union] at h
    rw [eval, eval, ← hA g (fun z hz => h z (hz.mono Set.subset_union_left)),
      ← hD g (fun z hz => h z (hz.mono Set.subset_union_right))]
    first | exact gateAct_sup .. | exact gateAct_inf ..

lemma result_rename (x : Test V) : x.result s (.refl _) = x.result s e := by
  obtain ⟨A, hA⟩ := x.locality s e
  obtain ⟨g, -, hg⟩ := s.meter.realize_rename_id e A
  unfold result
  rw [← hA g hg]
  cases x <;> simp

end Test
end OAI.NumberTheory.ShaFiniteness.Tensor
