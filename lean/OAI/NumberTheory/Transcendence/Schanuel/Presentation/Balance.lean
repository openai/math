module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Drift

/-!
# Balancing criterion

The span and origin inequalities together with the market structure
suffice to deduce that every matrix isomorphism scales sublinearly under amplification
of copies (Anchor requirement). Indeed this property composes; for a
scored diagonal, the distance-square upper bound scales additively by
independence, whereas the self-pairing scales quadratically.

This handles scores whose second moments exhibit escape of mass, without
needing a truncation argument.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso

open Filter Matrix Circuit ShiftedLattice
open scoped BigOperators Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι} {A B : ThermalReg w}

private lemma doubled (A : ThermalReg w)
    {s} (h : Admissible w.U A.toFrame s) {c : ℝ}
    (l : Tendsto (fun i => 𝔼 j, (s i j)^2) w.U (𝓝 c)) :
    let t : ∀ i, (A ◇ A) i → ℝ := fun i j => s i j.1 + s i j.2
    ∃ k : Admissible w.U (A ◇ A).toFrame t,
      (show A ◇ A ⇝ A ◇ A from dial A h ⨷ dial A h) = (dial (A ◇ A) k : MatrixIso _ _) ∧
      Tendsto (fun i => 𝔼 j, (t i j)^2) w.U (𝓝 (c+c)) := by
  intro t
  have a := h.fst A.toReg
  have b := h.snd A.toReg
  have L : Tendsto (fun i => 𝔼 j, (t i j)^2) w.U (𝓝 (c+c)) := by
    simpa [t, add_sq, ← Finset.univ_product_univ, Finset.expect_product,
      Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.expect_mul]
      using ((l.add ((h.center.const_mul 2).mul h.center)).add l)
  have k : Admissible w.U (A ◇ A).toFrame t :=
    ⟨by simpa [t, Finset.expect_add_distrib] using a.center.add b.center,
     _, L.eventually (ge_mem_nhds (lt_add_one _))⟩
  refine ⟨k, ?_, L⟩
  apply ext; funext i
  rw [mat_par, mat_dial, mat_dial, expDiag, expDiag, diagonal_kronecker_diagonal]
  simp [t, add_div, Real.exp_add]

/-- Induction on matrix isomorphisms at a fixed thermal scale. -/
@[elab_as_elim] lemma induction
    {motive : ∀ (A B : ThermalReg w), MatrixIso A B → Prop}
    (d : MatrixIso A B)
    (tight : ∀ {A B : ThermalReg w} (g : MatrixIso A B),
      Tight w.U w.temp g.mat → Tight w.U w.temp g.back → motive A B g)
    (diag : ∀ (A : ThermalReg w) {s} (h : Admissible w.U A.toFrame s),
      motive A A (dial A h))
    (seq : ∀ {A B C : ThermalReg w} (g : A ⇝ B) (k : B ⇝ C),
      motive A B g → motive B C k → motive A C (g ⨟ k)) :
    motive A B d := by
  suffices ∀ {X Y M N} (h : OK w.U w.temp X Y M N),
      motive (X.post w) (Y.post w) ⟨M,N,h⟩ from this d.ok
  intro X Y M N h
  induction h with
  | tight _ _ a b => exact tight _ a b
  | diag h => exact diag _ h
  | seq _ _ a b => exact seq _ _ a b

variable (X : ThermalReg w → Type*) [Wires X] [∀ a, Lattice (X a)] [∀ a, Book (X a)]
    [∀ a, MetricSpace (X a)] [LatticeAction X] [∀ a, Priced (X a)]
    [∀ a, CAT.Space (X a)] (o : ∀ a, X a)
    (span : SpanLaw X) (ho : OriginLaw X o)
    (pair : ∀ A B, o (A ◇ B) = o A ⊠ o B)

include span ho pair

private lemma pair_decay (n : ℕ) (A : ThermalReg w) {s} (h : Admissible w.U A.toFrame s)
    {c : ℝ} (l : Tendsto (fun i => 𝔼 j, (s i j)^2) w.U (𝓝 c)) :
    pairing (o A) (run (dial A h) (o A)) (o A) (run (dial A h) (o A)) ≤ c / 2^n := by
  let : IsometricGates X := LatticeAction.rig
  induction n generalizing A c with
  | zero =>
    rw [pow_zero, div_one]
    refine (pairing_le ..).trans ?_
    rw [← sq]
    exact (ho.phaseInvariant A).dist_sq_le_of_span span h
      (fun _ e => l.eventually (ge_mem_nhds (by linarith)))
  | succ n ih =>
    obtain ⟨k,e,m⟩ := doubled A h l
    have b := ih _ k m
    rw [pair, ← e, run_par, pairing_double, add_div] at b
    rw [pow_succ, ← div_div]
    linarith

lemma balanced (d : MatrixIso A B) : Balanced (o B) (run d (o A)) := by
  let : IsometricGates X := LatticeAction.rig
  induction d using MatrixIso.induction with
  | tight g h _ => rw [ho.of_tight g h]
  | diag A h =>
    rw [balanced_iff]
    obtain ⟨l,k⟩ := (ho.phaseInvariant A).hinges span h
    have m := l.tendsto_second k
    exact le_antisymm (ge_of_tendsto'
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)))
      (fun n => pair_decay X o span ho pair n A h m)) (pairing_nonneg ..)
  | seq _ _ ih ik =>
    rw [run_seq]
    exact ik.trans (ih.run _)
