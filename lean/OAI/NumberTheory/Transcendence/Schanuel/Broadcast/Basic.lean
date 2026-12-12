module

public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Interpolation
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Metric
public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Alphabet

/-!
# Broadcast

Abstract interface to template states before taking the ancient limit.
Labels = alphabet elements at one site. Only dyadic alphabets.
Normalization chosen to give width = squared speed of raising top temperature.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit CAT

structure Broadcast where
  S : Type → Type 1
  [metric : ∀ X, MetricSpace (S X)]
  [complete : ∀ X, CompleteSpace (S X)]
  [space : ∀ X, Space (S X)]
  [wSpace : ∀ X, WSpace (S X)]
  [disk : ∀ X, DiskSpace (S X)]
  [wires : Wires S]
  [rig : IsometricGates S]
  [nice : Nice S]
  [saturated : Saturated S]
  [wet : PreservesInterpolation S]
  alphabet {X : Type} (x : S X) : Alphabet X
  /-- Bottom/top GHZ template. Used with `a ≤ b`. -/
  ghz (X : Type) [Alphabet X] (a b : ℝ) : S X
  dist_ghz_sq (X : Type) [Alphabet X] {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    dist (ghz X a b) (ghz X c d) ^ 2 = ((a - c)^2 + (b - d)^2) * width X
  ghz_prod (X Y : Type) [Alphabet X] [Alphabet Y] {a b : ℝ} (h : a ≤ b) :
    ghz (X × Y) a b = ghz X a b ⊠ ghz Y a b
  run_ghz {X Y : Type} [Alphabet X] [Alphabet Y] (e : X ≃ Y) {a b : ℝ} (h : a ≤ b) :
    run e (ghz X a b) = ghz Y a b
  run_byKey_ghz {X Y : Type} [Alphabet X] [Alphabet Y] (f : X → Equiv.Perm Y)
    {a b c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    run (byKey f) (ghz X a b ⊠ ghz Y c d) = ghz X a b ⊠ ghz Y c d
  dist_run_split_sq_le {X Y : Type} [Alphabet X] [Alphabet Y] [AddGroup Y]
    (e : Equiv.Perm (X × Y)) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    dist (ghz X a b ⊠ ghz Y a c) (run e (ghz X a b ⊠ ghz Y a c)) ^ 2 ≤
      4 * (c - b) ^ 2 * width ↥(Set.range fun p => (e p).2 - p.2)

instance : CoeFun Broadcast (fun _ => Type → Type 1) := ⟨Broadcast.S⟩

attribute [instance] Broadcast.metric Broadcast.complete Broadcast.space Broadcast.wSpace
  Broadcast.disk Broadcast.wires Broadcast.rig Broadcast.nice Broadcast.saturated Broadcast.wet

namespace Broadcast

variable (B : Broadcast) {X : Type}

instance [Alphabet X] : Nonempty (B X) := ⟨B.ghz X 0 0⟩

instance [Subsingleton X] : Subsingleton (B X) := by
  constructor
  intro x y
  have g : (swapG : X ◇ X ⇝ X ◇ X) = idG :=
    Equiv.ext fun _ => Subsingleton.elim _ _
  have h := sq_pack x y y x
  have s := run_swap x y
  rw [g, run_id] at s
  rw [s, dist_self, dist_comm y x] at h
  apply dist_eq_zero.mp
  nlinarith

end Broadcast
end OAI.NumberTheory.Transcendence.Schanuel

/-!
# A pointed world

Remember a sequence of origins on each register, and use gates preserving this.
This convenience allows unrestricted wiring on the resulting ancient limits.
-/

namespace OAI.NumberTheory.Transcendence.Schanuel.Broadcast

open Circuit CAT

structure Reg (B : Broadcast) where
  X : Type
  base : ℕ → B X

variable {B : Broadcast}

instance (r : B.Reg) : Alphabet r.X := B.alphabet (r.base 0)

@[ext (flat := false)]
structure Postcard (r s : B.Reg) where
  e : r.X ≃ s.X
  base (n : ℕ) : run e (r.base n) = s.base n

@[reducible]
instance : GateSystem B.Reg where
  pair r s := ⟨r.X × s.X, fun n => r.base n ⊠ s.base n⟩
  Gate := Postcard
  idG {r} := ⟨Equiv.refl _, fun n => run_id (r.base n)⟩
  invG p := ⟨p.e.symm, fun n => by change run (X := B.S) (invG p.e) _ = _; rw [← p.base n, run_inv]⟩
  seq p q := ⟨p.e.trans q.e, fun _ => by
    change run (X := B.S) (p.e ⨟ q.e) _ = _
    rw [run_seq, p.base, q.base]⟩
  par {r s t u} p q := ⟨p.e.prodCongr q.e, fun n => by
    change run (X := B.S) (p.e ⨷ q.e) (r.base n ⊠ s.base n) = t.base n ⊠ u.base n
    rw [run_par, p.base, q.base]⟩
  swapG {r s} := ⟨Equiv.prodComm r.X s.X, fun n => run_swap (r.base n) (s.base n)⟩
  assocG {r s t} := ⟨Equiv.prodAssoc r.X s.X t.X, fun n =>
    run_assoc (r.base n) (s.base n) (t.base n)⟩
  unitR := ⟨Unit, fun _ => vac (X := B.S)⟩
  leftG {r} := ⟨leftG (A := r.X), fun n => run_left (r.base n)⟩
  rightG {r} := ⟨rightG (A := r.X), fun n => run_right (r.base n)⟩

instance : Coherent B.Reg where
  ext h := by
    let X (r : B.Reg) := r.X
    let : Wires X := {
      run := fun g => g.e
      pack := Prod.mk
      vac := ()
      run_id := by intros; rfl
      run_inv := fun g => Equiv.left_inv g.e
      run_inv' := fun g => Equiv.right_inv g.e
      run_seq := by intros; rfl
      run_par := by intros; rfl
      run_swap := by intros; rfl
      run_assoc := by intros; rfl
      run_left := by intros; rfl
      run_right := by intros; rfl
    }
    apply Postcard.ext
    exact Equiv.ext (h X (.bySurjective (fun _ _ z => ⟨z.1, z.2, rfl⟩) fun _ => rfl))

variable {r s t u : B.Reg}

@[simp] lemma e_id : (idG : r ⇝ r).e = Equiv.refl r.X := rfl

@[simp] lemma e_inv (p : r ⇝ s) : (invG p).e = p.e.symm := rfl

@[simp] lemma e_seq (p : r ⇝ s) (q : s ⇝ t) : (p ⨟ q).e = p.e.trans q.e := rfl

@[simp] lemma e_par (p : r ⇝ t) (q : s ⇝ u) :
    (p ⨷ q).e = p.e.prodCongr q.e := rfl

@[simp] lemma e_swap : (swapG : r ◇ s ⇝ s ◇ r).e = Equiv.prodComm r.X s.X := rfl

@[simp] lemma e_assoc :
    (assocG : (r ◇ s) ◇ t ⇝ r ◇ s ◇ t).e = Equiv.prodAssoc r.X s.X t.X := rfl

@[simp] lemma e_left : (leftG : unitR ◇ r ⇝ r).e = Equiv.punitProd r.X := rfl

@[simp] lemma e_right : (rightG : r ◇ unitR ⇝ r).e = Equiv.prodPUnit r.X := rfl

/-! ## Old and young registers -/

variable (B)

abbrev old (X : Type) [Alphabet X] : B.Reg :=
  ⟨X, fun n => B.ghz X (-n) 0⟩

abbrev young (X : Type) [Alphabet X] : B.Reg :=
  ⟨X, fun _ => B.ghz X 0 0⟩

def oldZip (X Y : Type) [Alphabet X] [Alphabet Y] :
    B.old X ◇ B.old Y ⇝ B.old (X × Y) where
  e := Equiv.refl _
  base n := (run_id _).trans (B.ghz_prod X Y (neg_nonpos.mpr <| Nat.cast_nonneg n)).symm

def youngZip (X Y : Type) [Alphabet X] [Alphabet Y] :
    B.young X ◇ B.young Y ⇝ B.young (X × Y) where
  e := Equiv.refl _
  base _ := (run_id _).trans (B.ghz_prod X Y le_rfl).symm

variable {X Y : Type} [Alphabet X] [Alphabet Y]

def oldPerm (e : X ≃ Y) : B.old X ⇝ B.old Y where
  e := e
  base n := B.run_ghz e (neg_nonpos.mpr <| Nat.cast_nonneg n)

def youngPerm (e : X ≃ Y) : B.young X ⇝ B.young Y where
  e := e
  base _ := B.run_ghz e le_rfl

def keyG (f : X → Equiv.Perm Y) : B.old X ◇ B.young Y ⇝ B.old X ◇ B.young Y where
  e := byKey f
  base n := B.run_byKey_ghz f (neg_nonpos.mpr <| Nat.cast_nonneg n) le_rfl le_rfl

@[simp] theorem e_oldZip : (B.oldZip X Y).e = Equiv.refl (X × Y) := rfl
@[simp] theorem e_youngZip : (B.youngZip X Y).e = Equiv.refl (X × Y) := rfl
@[simp] theorem e_oldPerm (e : X ≃ Y) : (B.oldPerm e).e = e := rfl
@[simp] theorem e_youngPerm (e : X ≃ Y) : (B.youngPerm e).e = e := rfl
@[simp] theorem e_keyG (f : X → Equiv.Perm Y) : (B.keyG f).e = byKey f := rfl

/-! ## The pullback of the wire spaces -/

def Early (r : B.Reg) := B r.X

variable {B}

instance : MetricSpace (B.Early r) := inferInstanceAs (MetricSpace (B r.X))
instance : CompleteSpace (B.Early r) := inferInstanceAs (CompleteSpace (B r.X))
instance : Space (B.Early r) := inferInstanceAs (Space (B r.X))
instance : WSpace (B.Early r) := inferInstanceAs (WSpace (B r.X))
instance : DiskSpace (B.Early r) := inferInstanceAs (DiskSpace (B r.X))
instance : Nonempty (B.Early r) := inferInstanceAs (Nonempty (B r.X))

instance : Wires B.Early where
  run p := run (X := B.S) p.e
  pack := pack (X := B.S)
  vac := vac (X := B.S)
  run_id := run_id (X := B.S)
  run_inv p := run_inv (X := B.S) p.e
  run_inv' p := run_inv' (X := B.S) p.e
  run_seq p q := run_seq (X := B.S) p.e q.e
  run_par p q := run_par (X := B.S) p.e q.e
  run_swap := run_swap (X := B.S)
  run_assoc := run_assoc (X := B.S)
  run_left := run_left (X := B.S)
  run_right := run_right (X := B.S)

instance : IsometricGates B.Early where
  dist_run p := dist_run (X := B.S) p.e
  dist_pack_right := dist_pack_right (X := B.S)

instance : Nice B.Early where
  sq_pack := sq_pack (X := B.S)

instance : Saturated B.Early where
  split := Saturated.split (X := B.S)

instance : PreservesInterpolation B.Early where
  wMap_run p := PreservesInterpolation.wMap_run (X := B.S) p.e
  wMap_pack := PreservesInterpolation.wMap_pack (X := B.S)

end OAI.NumberTheory.Transcendence.Schanuel.Broadcast
