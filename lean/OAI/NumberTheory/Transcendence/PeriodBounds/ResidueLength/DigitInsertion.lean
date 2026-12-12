module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.ResidueProjection
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.BitInsertion
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.MixedSlope
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Tactic

/-!
# Skimming commutes with doubling-register bit insertion

More generally, for any similar performance between reel stages.
Adapts ResidueMatch from gate to performance. Hence the entire expression
for recentering commutes with refolding: see `syncStamp` (*Arithmetic estimates* H4).
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Reel
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Particle
open scoped unitInterval

variable {R : Type 1} [GateSystem R] [Coherent R]
  {X : R → Type 1} [Wires X] [∀ A, MetricSpace (X A)]
  [IsometricGates X] [Nice X] [∀ A, Nonempty (X A)]
  {A B C D : Reel R} {m n : ℕ}

private theorem whiskSquare : Square (A := join (join A B) B) (B := join (join A B) B)
    (n := n) wakeG wakeG := by
  intro e f
  have d : (join A (join B B)).birth ≤ n := by
    dsimp only [join] at *
    exact max_le (le_of_max_le_left (le_of_max_le_left e)) (max_le
      (le_of_max_le_right e) (le_of_max_le_right e))
  exact Square.assoc.seq ((Square.id.par Square.swap).seq Square.assoc.inv d) d e f

private theorem intertwinePerform
    (a : A.birth ≤ m) (b : B.birth ≤ n) (c : C.birth ≤ m) (d : D.birth ≤ n)
    (g : A.obj m ⇝ B.obj n) (h : C.obj m ⇝ D.obj n)
    (t : A ⇝ C) (u : B ⇝ D)
    (ht : ∀ i, Square (t.g i) (t.g (i+1)))
    (hu : ∀ i, Square (u.g i) (u.g (i+1)))
    (sq : t.g m ⨟ h = g ⨟ u.g n) (x : Rep X A) :
    perform c d h (run t x) = run u (perform a b g x) := by
  rw [← perform_gate _ a c (fun _ _ => ht _), ← perform_gate _ b d (fun _ _ => hu _),
    ← perform_seq, ← perform_seq, sq]

variable [∀ A, Space (X A)]

private theorem playChord (a : A.birth ≤ m) (b : B.birth ≤ n)
    (g : A.obj m ⇝ B.obj n) (x y : Rep X A) (t : I) :
    perform a b g (chord x y t) = chord (perform a b g x) (perform a b g y) t := by
  apply eq_chord <;> simp [dist_perform] <;> exact le_of_eq (by ring)

private def InsertionMatch (a : A.birth ≤ m) (b : B.birth ≤ n) (g : A.obj m ⇝ B.obj n)
    (p : Particle (Rep X) A) (q : Particle (Rep X) B) : Prop :=
  ∃ (c : p.bath.birth ≤ m) (d : q.bath.birth ≤ n)
    (h : p.bath.obj m ⇝ q.bath.obj n), perform c d h p.bg = q.bg ∧
    perform (max_le a c) (max_le b d) (g ⨷ h) p.body = q.body

variable {a : A.birth ≤ m} {b : B.birth ≤ n} {g : A.obj m ⇝ B.obj n}
  {p : Particle (Rep X) A} {q : Particle (Rep X) B}

private theorem InsertionMatch.step' (r : InsertionMatch a b g p q) :
    InsertionMatch a b g p.step q.step := by
  obtain ⟨c, d, h, bg, body⟩ := r
  dsimp +instances only [InsertionMatch, step]
  refine ⟨max_le c c, max_le d d, h ⨷ h, ?_, ?_⟩
  · rw [perform_par c d c d, bg]
  have e : ((A ◇ p.bath) ◇ p.bath).birth ≤ m := max_le (max_le a c) c
  have f : ((B ◇ q.bath) ◇ q.bath).birth ≤ n := max_le (max_le b d) d
  rw [intertwinePerform e f _ _ ((g ⨷ h) ⨷ h) _ assocG assocG
      (fun _ => Square.assoc) (fun _ => Square.assoc), playChord,
    intertwinePerform e f e f ((g ⨷ h) ⨷ h) _ wakeG wakeG]
  · rw [perform_par (B := B ◇ q.bath)
      (max_le a c) (max_le b d) c d (g ⨷ h) h p.body p.bg, bg, body]
  · exact fun _ => whiskSquare
  · exact fun _ => whiskSquare
  · change wakeG ⨟ (g ⨷ h) ⨷ h = (g ⨷ h) ⨷ h ⨟ wakeG
    unfold wakeG; circuit
  · change assocG ⨟ g ⨷ h ⨷ h = (g ⨷ h) ⨷ h ⨟ assocG
    circuit

private theorem InsertionMatch.whipSeries (r : InsertionMatch a b g p q) (i : ℕ) :
    InsertionMatch a b g (p.series i) (q.series i) := by
  induction i with
  | zero => exact r
  | succ i ih => exact ih.step'

variable [Saturated X]

theorem perform_skim (a : A.birth ≤ m) (b : B.birth ≤ n)
    (g : A.obj m ⇝ B.obj n)
    (p : Particle (Rep X) A) (q : Particle (Rep X) B)
    (c : p.bath.birth ≤ m) (d : q.bath.birth ≤ n)
    (h : p.bath.obj m ⇝ q.bath.obj n) (bg : perform c d h p.bg = q.bg)
    (body : perform (max_le a c) (max_le b d) (g ⨷ h) p.body = q.body) :
    perform a b g (skim p) = skim q := by
  have r : InsertionMatch a b g p q := ⟨c, d, h, bg, body⟩
  apply dist_le_zero.mp
  have ht := ((skim_tendsto p).const_mul (shrink n / shrink m)).add (skim_tendsto q)
  rw [mul_zero, add_zero] at ht
  refine ge_of_tendsto' ht fun i => ?_
  obtain ⟨e, f, k, e₁, e₂⟩ := r.whipSeries i
  rw [← dist_pack_right _ _ (q.series i).bg, delta_atom, delta_atom]
  refine (dist_triangle _ (q.series i).body _).trans (add_le_add ?_ (dist_comm ..).le)
  rw [← e₁, ← perform_par, ← e₂, dist_perform]

end OAI.NumberTheory.Transcendence.PeriodBounds.Reel

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Reel
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped NNReal

variable {R : Type 1} [GateSystem R] [Coherent R]
  {X : R → Type 1} [Wires X] [∀ A, MetricSpace (X A)]
  [IsometricGates X] [Nice X] [∀ A, Nonempty (X A)]
  {A B C D : Reel R} {m : ℕ}
  (a : A.birth ≤ m) (b : B.birth ≤ m)
  (za : A ◇ A ⇝ C) (zb : B ◇ B ⇝ D)

@[expose] def stamp (x : Rep X C) : Rep X A :=
  emit a (run (invG za) x)

private theorem stamp_weave (x : Rep X (C ◇ D)) :
    stamp (A := A ◇ B) (max_le a b) (weaveG ⨟ za ⨷ zb) x =
      emit (A := A ◇ B) (max_le a b) (run weaveG (run (invG za ⨷ invG zb) x)) := by
  rw [stamp, ← run_seq, show invG (weaveG ⨟ za ⨷ zb) = invG za ⨷ invG zb ⨟ weaveG by
    unfold weaveG wakeG; circuit]

theorem stamp_skim [∀ E, Space (X E)] [Saturated X] (x : Rep X D) (y : Rep X (C ◇ D)) :
    stamp a za (skim ⟨D, x, y⟩) =
      skim ⟨B, stamp b zb x, stamp (A := A ◇ B) (max_le a b) (weaveG ⨟ za ⨷ zb) y⟩ := by
  rw [stamp_weave a b, stamp, ← skim_gate _ _ (invG zb), emit_apply]
  refine perform_skim _ _ _ _ _ (max_le b b) (ahead b 1) (B.next b) rfl ?_
  exact (emit_weave a b _).symm

theorem stamp_pack (x : Rep X C) (y : Rep X D) :
    stamp (A := A ◇ B) (max_le a b) (weaveG ⨟ za ⨷ zb) (x ⊠ y) =
      stamp a za x ⊠ stamp b zb y := by
  rw [stamp_weave a b, run_par, emit_pack a b]; rfl

theorem stamp_run (g : A ⇝ B) (h : C ⇝ D)
    (e : za ⨟ h = g ⨷ g ⨟ zb)
    (s : ∀ n, Square (g.g n) (g.g (n+1))) (x : Rep X C) :
    stamp b zb (run h x) = run g (stamp a za x) := by
  rw [stamp, stamp, ← emit_run g a b (fun n _ => s n), ← run_seq, ← run_seq]
  rw [show h ⨟ invG zb = invG za ⨟ g ⨷ g from
    cancel_seq_left za (by rw [← OAI.NumberTheory.Transcendence.Schanuel.Circuit.seq_assoc, e]; circuit)]

theorem stamp_flow [∀ E, Space (X E)]
    (r : Ray (Rep X C)) (s : Ray (Rep X A)) (e : ∀ u, stamp a za (r u) = s u)
    (t : ℝ≥0) (x : Rep X C) :
    stamp a za (r.flow t x) = s.flow t (stamp a za x) := by
  have h : Isometry (fun y : Rep X C => stamp a za y ⊠ stamp a za y) := by
    apply Isometry.of_dist_eq
    intro x y
    dsimp only [stamp]
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [sq_pack, dist_emit, dist_run, div_pow, Real.sq_sqrt (by norm_num)]
    ring
  have eq : r.map h = s.pack s :=
    Ray.ext fun u => congrArg₂ pack (e u) (e u)
  have hr := r.flow_map h t x
  rw [eq, Ray.flow_pack] at hr
  have hh := sq_pack (stamp a za (r.flow t x)) (s.flow t (stamp a za x))
    (stamp a za (r.flow t x)) (s.flow t (stamp a za x))
  rw [hr, dist_self] at hh
  apply dist_eq_zero.mp
  nlinarith only [hh]

variable [∀ E, Space (X E)] [Saturated X]

private def churn (g : B ◇ A ⇝ A ◇ B) (y : ℝ≥0 → Rep X A) (l : Line (Rep X B))
    (t : ℝ≥0) (x : Rep X B) : Rep X A :=
  skim ⟨_, l 0, ((RecenteringSystem.idle (y 0)).pack l.neg).flow t (run g (x ⊠ y t))⟩

private theorem stamp_churn
    (g : B ◇ A ⇝ A ◇ B) (h : D ◇ C ⇝ C ◇ D)
    (e : (weaveG ⨟ zb ⨷ za) ⨟ h = g ⨷ g ⨟ (weaveG ⨟ za ⨷ zb))
    (s : ∀ n, Square (g.g n) (g.g (n+1)))
    (y : ℝ≥0 → Rep X A) (y' : ℝ≥0 → Rep X C)
    (Y : ∀ u, stamp a za (y' u) = y u)
    (l : Line (Rep X B)) (l' : Line (Rep X D))
    (L : ∀ u, stamp b zb (l' u) = l u)
    (t : ℝ≥0) (x : Rep X B) (x' : Rep X D) (j : stamp b zb x' = x) :
    churn g y l t x = stamp a za (churn h y' l' t x') := by
  have ab : (A ◇ B).birth ≤ m := max_le a b
  have ba : (B ◇ A).birth ≤ m := max_le b a
  unfold churn
  rw [stamp_skim a b, stamp_flow ab _ _ ((RecenteringSystem.idle (y 0)).pack l.neg),
    stamp_run ba ab _ _ g h e s, stamp_pack b a, j, Y, L]
  intro u
  exact (stamp_pack a b za zb (y' 0) (l' (-u))).trans (congrArg₂ pack (Y _) (L _))

end OAI.NumberTheory.Transcendence.PeriodBounds.Reel

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT RecenteringSystem Reel
open scoped Alphabet NNReal

variable [Crossing.Claims] [Stabilize.{1,1}] [Digit] (F : ThermalInput) [F.Policy]
  [Fact (FlagTests.FlagTemplateLaws F.C)] (X : Type) [Alphabet X] (n : ℕ)

private theorem stampTile (b t : ℝ) :
    stamp (Nat.zero_le n) (F.freshZip X X) (F.tile _ b t) = F.tile X b t := by
  rw [stamp, ← F.zip_tile X X, run_inv]
  exact (F.paint_tile X n b t).emit_dup _

private theorem stampBeam (t : ℝ) :
    stamp (Nat.zero_le n) (F.oldZip X X) (F.beam _ t) = F.beam X t := by
  rw [stamp, ← F.zip_beam X X, run_inv]
  exact (F.paint_beam X n t).emit_dup _

variable [∀ A, WSpace (Dome F.C F.Bin A)] [PreservesInterpolation (Dome F.C F.Bin)]

variable [AddCommGroup X]

private theorem strictG : Strict (F.duplex.g X) := by
  have e : Strict (F.oldTileKey X X Equiv.addLeft) := strict_ok
  exact fun k => (e k).seq Square.swap (Nat.zero_le _)

variable [NegligiblePermutation] (r : F.Registry)
local notation "mtg" => (F.mount r.toRecord)

theorem syncStamp (t : ℝ≥0) (x : r.A (X × X)) :
    letI := r.fold
    (mtg).send t (Arena.refold n x) =
      emit (Nat.zero_le n) (run (invG (F.freshZip X X)) ((mtg).send t x)) := by
  let := r.fold
  exact stamp_churn (Nat.zero_le n) (Nat.zero_le n) (F.freshZip X X) (F.oldZip X X)
    (F.duplex.g X) (F.duplex.g (X × X)) (F.key_zip X X) (F.strictG X)
    (F.tileRay X) (F.tileRay (X × X)) (fun u => F.stampTile X n 0 u)
    (F.beamLine X) (F.beamLine (X × X)) (F.stampBeam X n)
    t (r.embed (Arena.refold n x)) (r.embed x) (r.embed_refold n x).symm

end OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput
