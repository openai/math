module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.Delay
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Tactic

/-!
# Turning a bit

Toggle replica bit number m in the first block of a pair
(at stage m+1); asymptotic invariance detects products.

Cf. OAI.NumberTheory.Transcendence.Schanuel.D.Ancient.Fold (strategy and some code adapted):
using the exact two-copy test of PeriodRelations Circuit.
Unlike there, approximate invariance under inserting late bits is
automatic for every state, and we have insertion of a single bit.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Reel

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open OAI.NumberTheory.Transcendence.Schanuel.Circuit renaming seq_assoc → g_assoc

lemma diagonal_cross {S : Type*} [GateSystem S] {A B : S} {Y : S → Type*} [Wires Y]
    (u : Y A) (v : Y B) :
    run crossG ((u ⊠ v) ⊠ u ⊠ v) = (u ⊠ v) ⊠ u ⊠ v := by
  simp [crossG, weaveG, wakeG, run_seq]

variable {R : Type 1} [GateSystem R] [Coherent R]

/-- Exchange the first components of two copies of A and B. -/
abbrev switchG {A B : R} : (A ◇ B) ◇ A ◇ B ⇝ (A ◇ B) ◇ A ◇ B :=
  swapG ⨟ crossG

variable {A B C D : Reel R} {m n : ℕ}

lemma Square.switch : Square (A := (A ◇ B) ◇ A ◇ B)
    (B := (A ◇ B) ◇ A ◇ B) (n := n) switchG switchG := by
  intro _ _
  dsimp +instances only [show (GateSystem.pair : Reel R → Reel R → Reel R) = join from rfl,
    join, switchG, crossG, weaveG, wakeG]
  circuit

/-- Toggle a just-created bit. -/
def toggle (a : A.birth ≤ m) : A.obj (m+1) ⇝ A.obj (m+1) :=
  invG (A.next a) ⨟ swapG ⨟ A.next a

lemma toggle_twice (a : A.birth ≤ m) :
    toggle a ⨟ toggle a = idG := by
  unfold toggle; circuit

lemma toggle_pair (a : A.birth ≤ m) (b : B.birth ≤ m) :
    toggle (A := A ◇ B) (max_le a b) = toggle a ⨷ toggle b := by
  change toggle (A := join A B) _ = _
  dsimp +instances only [toggle, join, weaveG, wakeG]
  circuit

lemma toggle_natural (a : A.birth ≤ m) (b : B.birth ≤ n)
    (g : A.obj m ⇝ B.obj n) :
    advance a b g ⨟ toggle b = toggle a ⨟ advance a b g := by
  unfold advance toggle
  circuit

lemma next_toggle_left (a : A.birth ≤ m) (b : B.birth ≤ m) :
    (A ◇ B).next (max_le a b) ⨟ toggle a ⨷ idG =
      switchG ⨟ (A ◇ B).next (max_le a b) := by
  dsimp +instances only [show (GateSystem.pair : Reel R → Reel R → Reel R) = join from rfl,
    join, toggle, switchG, crossG, weaveG, wakeG]
  circuit

lemma both (a : A.birth ≤ m) (b : B.birth ≤ m) : (A ◇ B).birth ≤ m :=
  max_le a b

variable {X : R → Type 1} [Wires X] [∀ A, MetricSpace (X A)] [IsometricGates X] [Nice X] [∀ A, Nonempty (X A)]

section
variable (a : A.birth ≤ m) (b : B.birth ≤ m)

/-- Turn the bit m of A. -/
def turn (p : Rep X (A ◇ B)) : Rep X (A ◇ B) :=
  perform (ahead (both a b) 1) (ahead (both a b) 1) (toggle a ⨷ idG) p

lemma isometry_turn : Isometry (turn (X := X) a b) :=
  Isometry.of_dist_eq fun p q => by
    rw [turn, turn, dist_perform, div_self (shrink_pos _).ne', one_mul]

lemma wMap_turn [∀ A, Space (X A)] [∀ A, WSpace (X A)] [PreservesInterpolation X] :
    WMap (turn (X := X) a b) :=
  wMap_perform ..

lemma turn_turn (p : Rep X (A ◇ B)) : turn a b (turn a b p) = p := by
  rw [turn, turn, ← perform_seq, par_seq_par, toggle_twice, id_seq, par_id_id, perform_id]

lemma turn_emit (p : Rep X ((A ◇ B) ◇ A ◇ B)) :
    turn a b (emit (both a b) p) =
      emit (both a b) (run switchG p) := by
  rw [← perform_gate switchG (both (both a b) (both a b)) (both (both a b) (both a b))
    (fun _ _ => Square.switch),
    turn, emit_apply, ← perform_seq, ← perform_seq, next_toggle_left a b]

lemma turn_pack (p : Rep X A) (q : Rep X B) :
    turn a b (p ⊠ q) =
      perform (ahead a 1) (ahead a 1) (toggle a) p ⊠ q :=
  (perform_par (ahead a 1) (ahead a 1) (ahead b 1) (ahead b 1) _ _ _ _).trans
    (by rw [perform_id])

lemma turn_perform (c : C.birth ≤ n) (d : D.birth ≤ n)
    (f : A.obj m ⇝ C.obj n) (g : B.obj m ⇝ D.obj n) (p : Rep X (A ◇ B)) :
    turn c d (perform (both a b) (both c d) (f ⨷ g) p) =
      perform (both a b) (both c d) (f ⨷ g) (turn a b p) := by
  rw [← perform_advance (both a b) (both c d), advance_par a c b d,
    turn, turn, ← perform_seq, ← perform_seq, par_seq_par, par_seq_par, toggle_natural,
    seq_id, id_seq]

lemma turn_run (c : C.birth ≤ m) (d : D.birth ≤ m)
    (f : A ⇝ C) (g : B ⇝ D)
    (s : ∀ n, m ≤ n → Square (f.g n) (f.g (n+1)))
    (t : ∀ n, m ≤ n → Square (g.g n) (g.g (n+1)))
    (p : Rep X (A ◇ B)) :
    turn c d (run (f ⨷ g) p) = run (f ⨷ g) (turn a b p) := by
  simp only [← perform_gate (f ⨷ g) (both a b) (both c d)
    (fun n h => (s n h).par (t n h))]
  exact turn_perform a b c d (f.g m) (g.g m) p

lemma turn_weave (c : C.birth ≤ m) (d : D.birth ≤ m)
    (p : Rep X (A ◇ B)) (q : Rep X (C ◇ D)) :
    turn (both a c) (both b d) (run weaveG (p ⊠ q)) =
      run weaveG (turn a b p ⊠ turn c d q) := by
  simp only [← perform_gate weaveG (ahead (both (both a b) (both c d)) 1)
    (ahead (both (both a c) (both b d)) 1) (fun _ _ => Square.weave), turn]
  rw [toggle_pair a c, ← perform_par, ← perform_seq, ← perform_seq]
  apply congrArg (perform _ _ · (p ⊠ q))
  change weaveG ⨟ (toggle a ⨷ toggle c) ⨷ idG =
    (toggle a ⨷ idG) ⨷ (toggle c ⨷ idG) ⨟ weaveG
  unfold weaveG wakeG
  circuit

end

/-! ## Detection -/

variable {f : ℕ → ℕ}

lemma tendsto_emit (t : Tendsto f atTop atTop) (a : ∀ n, A.birth ≤ f n)
    (p : Rep X A) :
    Tendsto (fun n => emit (a n) (p ⊠ p)) atTop (𝓝 p) :=
  Metric.tendsto_nhds.2 fun _ e =>
    (t.eventually (emit_late p e)).mono fun n h => h (a n)

lemma tendsto_emit_symm (t : Tendsto f atTop atTop) (a : ∀ n, A.birth ≤ f n)
    (p : Rep X A) :
    Tendsto (fun n => (emit (a n)).symm p) atTop (𝓝 (p ⊠ p)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h := ((tendsto_const_nhds (x := p)).dist (tendsto_emit t a p)).mul_const (√2)
  rw [dist_self, zero_mul] at h
  refine h.congr fun n => ?_
  exact (div_eq_iff (by positivity)).mp (by rw [← dist_emit (a n), Equiv.apply_symm_apply]) |>.symm

lemma tendsto_dist_turn (t : Tendsto f atTop atTop)
    (a : ∀ n, A.birth ≤ f n) (b : ∀ n, B.birth ≤ f n)
    (p : Rep X (A ◇ B)) :
    Tendsto (fun n => dist (turn (a n) (b n) p) p) atTop
      (𝓝 (dist (run switchG (p ⊠ p)) (p ⊠ p) / √2)) := by
  have h := tendsto_emit_symm t (fun n => both (a n) (b n)) p
  refine (((((continuous_run switchG).tendsto _).comp h).dist h).div_const _).congr fun n => ?_
  rw [← dist_emit (both (a n) (b n)), Function.comp_apply,
    ← turn_emit, Equiv.apply_symm_apply]

lemma turn_criterion [∀ A, Space (X A)] [Saturated X] (t : Tendsto f atTop atTop)
    (a : ∀ n, A.birth ≤ f n) (b : ∀ n, B.birth ≤ f n)
    (p : Rep X (A ◇ B)) :
    Tendsto (fun n => turn (a n) (b n) p) atTop (𝓝 p) ↔
      ∃ u : Rep X A, ∃ v : Rep X B, p = u ⊠ v := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h := tendsto_dist_turn t a b p
  rw [switchG, run_seq, run_swap] at h
  constructor
  · intro k
    apply Saturated.split_of_cross
    rw [← dist_eq_zero]
    exact (div_eq_zero_iff.mp (tendsto_nhds_unique h k)).resolve_right (by positivity)
  · rintro ⟨u,v,rfl⟩
    rwa [diagonal_cross, dist_self, zero_div] at h

/-! ## Transport to paired layers -/

variable {U V : Reel R}

def wind (a : A.birth ≤ m) (b : B.birth ≤ m) (z : A ◇ B ⇝ U)
    (p : Rep X U) : Rep X U :=
  run z (turn a b (run (invG z) p))

section
variable (a : A.birth ≤ m) (b : B.birth ≤ m) (z : A ◇ B ⇝ U)

lemma isometry_wind : Isometry (wind (X := X) a b z) :=
  (isometry_run _).comp ((isometry_turn a b).comp (isometry_run _))

lemma wMap_wind [∀ A, Space (X A)] [∀ A, WSpace (X A)] [PreservesInterpolation X] :
    WMap (wind (X := X) a b z) :=
  (PreservesInterpolation.wMap_run _).comp ((wMap_turn ..).comp (PreservesInterpolation.wMap_run _))

lemma wind_zip (p : Rep X (A ◇ B)) :
    wind a b z (run z p) = run z (turn a b p) := by
  rw [wind, run_inv]

lemma wind_perform (u : U.birth ≤ m+1)
    (h : ∀ n, m+1 ≤ n → Square (z.g n) (z.g (n+1))) (p : Rep X U) :
    wind a b z p = perform u u
      (invG (z.g (m+1)) ⨟ toggle a ⨷ idG ⨟ z.g (m+1)) p := by
  let k := ahead (both a b) 1
  rw [wind, ← perform_gate z k u h, turn,
    ← perform_gate (invG z) u k (fun _ e => (h _ e).inv),
    ← perform_seq, ← perform_seq, ← g_assoc]

end

lemma wind_criterion [∀ A, Space (X A)] [Saturated X] (t : Tendsto f atTop atTop)
    (a : ∀ n, A.birth ≤ f n) (b : ∀ n, B.birth ≤ f n) (z : A ◇ B ⇝ U) (p : Rep X U) :
    Tendsto (fun n => wind (a n) (b n) z p) atTop (𝓝 p) ↔
      ∃ u : Rep X A, ∃ v : Rep X B, p = run z (u ⊠ v) := by
  obtain ⟨p,rfl⟩ : ∃ q, p = run z q := ⟨_, (run_inv' ..).symm⟩
  simp only [wind_zip, (isometry_run z).injective.eq_iff]
  exact (isometry_run z).isEmbedding.tendsto_nhds_iff.symm.trans (turn_criterion t a b p)

lemma wind_weave {A' B' U' : Reel R}
    (a : A.birth ≤ m) (b : B.birth ≤ m) (c : C.birth ≤ m) (d : D.birth ≤ m)
    (a' : A'.birth ≤ m) (b' : B'.birth ≤ m)
    (z : A ◇ B ⇝ U) (w : C ◇ D ⇝ V)
    (za : A ◇ C ⇝ A') (zb : B ◇ D ⇝ B')
    (z' : A' ◇ B' ⇝ U') (g : U ◇ V ⇝ U')
    (sa : ∀ n, m ≤ n → Square (za.g n) (za.g (n+1)))
    (sb : ∀ n, m ≤ n → Square (zb.g n) (zb.g (n+1)))
    (e : z ⨷ w ⨟ g = weaveG ⨟ za ⨷ zb ⨟ z')
    (p : Rep X U) (q : Rep X V) :
    wind a' b' z' (run g (p ⊠ q)) =
      run g (wind a b z p ⊠ wind c d w q) := by
  have h (x : Rep X (A ◇ B)) (y : Rep X (C ◇ D)) :
      run g (run z x ⊠ run w y) =
        run z' (run (za ⨷ zb) (run weaveG (x ⊠ y))) := by
    rw [← run_par, ← run_seq, e, run_seq, run_seq]
  obtain ⟨p,rfl⟩ : ∃ r, p = run z r := ⟨_, (run_inv' ..).symm⟩
  obtain ⟨q,rfl⟩ : ∃ r, q = run w r := ⟨_, (run_inv' ..).symm⟩
  rw [h, wind_zip, wind_zip, wind_zip, h,
    turn_run (both a c) (both b d) _ _ _ _ sa sb, turn_weave a b c d]

end OAI.NumberTheory.Transcendence.PeriodBounds.Reel
