module

public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Stable
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Subfamily
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Particle

/-!
# Approximation after specified padding

For auxiliary-register stabilization. Start with a wire system `X`
and an embedding in a complete saturated system `Y` (`Gallery X`).
Keep those points of the larger system which are approximable
arbitrarily closely from the smaller system, after adjoining allowed
registers in reference states from the smaller system. This file
establishes the basic approximation properties and that these points
form a closed sub-system.

See *Arithmetic estimates* §§C2,D1 and *p-adic Schanuel* §7. Also see
OAI.NumberTheory.Transcendence.Schanuel.Circuit.Enlargement (padding density, adapted here
to restricted padding), Stable, and Subfamily.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice OAI.NumberTheory.Transcendence.Schanuel.CAT Filter

/-- Allowed auxiliary registers (finite products already included). -/
structure Mask (R : Type*) [GateSystem R] where
  ok : R → Prop
  unit : ok unitR
  pair {A B : R} : ok A → ok B → ok (A ◇ B)

section
variable {R : Type*} [GateSystem R]

instance : LE (Mask R) := ⟨fun S T => ∀ ⦃A⦄, S.ok A → T.ok A⟩
instance : Preorder (Mask R) where
  le_refl _ := fun _ => id
  le_trans _ _ _ f g := fun _ h => g (f h)

def Mask.all (R : Type*) [GateSystem R] : Mask R :=
  ⟨fun _ => True, trivial, fun _ _ => trivial⟩

/-- Tensor-compatible reference configuration. -/
structure StillBase (X : R → Type*) [Wires X] where
  o (A : R) : X A
  pair (A B : R) : o (A ◇ B) = o A ⊠ o B

end

variable {R : Type 1} [GateSystem R]

/-- Like a `Station` without the density condition. -/
structure Gallery (X : R → Type 1) [Wires X] [∀ A, MetricSpace (X A)]
    [∀ A, Lattice (X A)] [∀ A, Book (X A)] where
  Y : R → Type 1
  [wires : Wires Y]
  [metric : ∀ A, MetricSpace (Y A)]
  [lattice : ∀ A, Lattice (Y A)]
  [book : ∀ A, Book (Y A)]
  [complete : ∀ A, CompleteSpace (Y A)]
  [space : ∀ A, Space (Y A)]
  [priced : ∀ A, Priced (Y A)]
  [market : LatticeAction Y]
  [saturated : Saturated Y]
  send {A} (x : X A) : Y A
  dist_send {A} (x y : X A) : dist (send x) (send y) = dist x y
  send_vac : send vac = vac
  send_run {A B} (g : A ⇝ B) (x : X A) : send (run g x) = run g (send x)
  send_pack {A B} (x : X A) (y : X B) : send (x ⊠ y) = send x ⊠ send y
  vol_send {A} (x : X A) : vol (send x) = vol x
  send_shift {A} (x : X A) (s : ℝ) : send (shift x s) = shift (send x) s
  send_sup {A} (x y : X A) : send (x ⊔ y) = send x ⊔ send y
  send_inf {A} (x y : X A) : send (x ⊓ y) = send x ⊓ send y

namespace Gallery

attribute [instance] wires metric lattice book complete space priced market saturated
attribute [simp] dist_send send_vac vol_send

variable {X : R → Type 1} [Wires X] [∀ A, MetricSpace (X A)]
  [∀ A, Lattice (X A)] [∀ A, Book (X A)]
variable {A B C : R}

/-- Default ambient system. -/
def standard [Coherent R] (X : R → Type 1)
    [Wires X] [∀ A, MetricSpace (X A)]
    [∀ A, Lattice (X A)] [∀ A, Book (X A)]
    [∀ A, Space (X A)] [∀ A, Priced (X A)] [LatticeAction X]
    [Stabilize.{1,1}] : Gallery X where
  Y := Stable X
  send := Stable.pure
  dist_send := Stable.dist_pure
  send_vac := Stable.pure_vac
  send_run := Stable.pure_run
  send_pack := Stable.pure_pack
  vol_send := Stable.vol_pure
  send_shift := Stable.pure_shift
  send_sup := Stable.pure_sup
  send_inf := Stable.pure_inf

variable (G : Gallery X) (S : Mask R) (P : StillBase X)

instance : IsometricGates G.Y := LatticeAction.rig

lemma isometry_send : Isometry (G.send (A := A)) := Isometry.of_dist_eq G.dist_send

/-- Admission test: approximability after padding. -/
def Admits (x : G.Y A) : Prop :=
  ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ B, S.ok B ∧ ∃ y : X (A ◇ B),
    dist (x ⊠ G.send (P.o B)) (G.send y) < ε

lemma admits_send (x : X A) : G.Admits S P (G.send x) :=
  fun _ hε => ⟨unitR, S.unit, x ⊠ P.o unitR, by rwa [send_pack, dist_self]⟩

lemma closed_admits (A : R) : IsClosed {x : G.Y A | G.Admits S P x} := by
  apply isClosed_of_closure_subset
  intro x hx ε hε
  obtain ⟨y,hy,d⟩ := Metric.mem_closure_iff.mp hx (ε/2) (half_pos hε)
  obtain ⟨B,hB,z,d'⟩ := hy (half_pos hε)
  refine ⟨B,hB,z, (dist_triangle _ (y ⊠ G.send (P.o B)) _).trans_lt ?_⟩
  rw [dist_pack_right]
  exact (add_lt_add d d').trans_eq (add_halves ε)

lemma extend {C D : R} (y : G.Y A) (b : X B) (x : X (A ◇ B))
    (c : X C) (g : B ◇ C ⇝ D) :
    dist (y ⊠ G.send (run g (b ⊠ c)))
        (G.send (run (assocG ⨟ idG ⨷ g) (x ⊠ c))) =
      dist (y ⊠ G.send b) (G.send x) := by
  rw [send_run, send_pack, send_run, send_pack]
  have he : y ⊠ run g (G.send b ⊠ G.send c) =
      run (assocG ⨟ idG ⨷ g) ((y ⊠ G.send b) ⊠ G.send c) := by simp [run_seq]
  rw [he, dist_run, dist_pack_right]

variable {G S P}

lemma Admits.mono {x : G.Y A} (hx : G.Admits S P x) {T : Mask R} (h : S ≤ T) :
    G.Admits T P x := by
  intro ε hε
  obtain ⟨B,b,t⟩ := hx hε
  exact ⟨B,h b,t⟩

/-- Admission can also be proved by approximation by *admitted*
points after padding. -/
lemma admits_of_approx {x : G.Y A}
    (h : ∀ ε : ℝ, 0 < ε → ∃ B, S.ok B ∧ ∃ y : G.Y (A ◇ B),
      G.Admits S P y ∧ dist (x ⊠ G.send (P.o B)) y < ε) :
    G.Admits S P x := by
  intro ε hε
  obtain ⟨B,b,y,hy,d⟩ := h _ (half_pos hε)
  obtain ⟨C,c,z,d'⟩ := hy (half_pos hε)
  refine ⟨B ◇ C, S.pair b c, run assocG z, ?_⟩
  rw [P.pair, G.send_pack, ← run_assoc, G.send_run, dist_run]
  apply (dist_triangle _ (y ⊠ G.send (P.o C)) _).trans_lt
  rw [dist_pack_right]
  exact (add_lt_add d d').trans_eq (add_halves ε)

lemma approx_finset {ι : Type*} {A : ι → R} {y : ∀ i, G.Y (A i)}
    (hy : ∀ i, G.Admits S P (y i))
    (s : Finset ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ B, S.ok B ∧ ∀ i ∈ s, ∃ x : X (A i ◇ B),
      dist (y i ⊠ G.send (P.o B)) (G.send x) < ε := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨unitR, S.unit, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨B,b,hb⟩ := ih
    obtain ⟨C,c,x,hx⟩ := hy i hε
    refine ⟨B ◇ C, S.pair b c, fun j hj => ?_⟩
    rw [P.pair]
    rcases Finset.mem_insert.mp hj with rfl | hs
    · rw [← run_swap (P.o C) (P.o B)]
      exact ⟨_, (G.extend _ _ x _ swapG).trans_lt hx⟩
    · obtain ⟨z,hz⟩ := hb j hs
      rw [← run_id (P.o B ⊠ P.o C)]
      exact ⟨_, (G.extend _ _ z _ idG).trans_lt hz⟩

lemma approx_many {ι : Type*} [Finite ι] {A : ι → R} {y : ∀ i, G.Y (A i)}
    (hy : ∀ i, G.Admits S P (y i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B, S.ok B ∧ ∃ x : ∀ i, X (A i ◇ B),
      ∀ i, dist (y i ⊠ G.send (P.o B)) (G.send (x i)) < ε := by
  let := Fintype.ofFinite ι
  obtain ⟨B,b,h⟩ := approx_finset hy Finset.univ hε
  choose x hx using fun i => h i (Finset.mem_univ i)
  exact ⟨B,b,x,hx⟩

lemma approx_two {x y : G.Y A} (hx : G.Admits S P x) (hy : G.Admits S P y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B, S.ok B ∧ ∃ x' y' : X (A ◇ B),
      dist (x ⊠ G.send (P.o B)) (G.send x') < ε ∧
      dist (y ⊠ G.send (P.o B)) (G.send y') < ε := by
  obtain ⟨B,b,z,h⟩ := approx_many (y := fun i => cond i x y)
    (by rintro (_|_); exact hy; exact hx) hε
  exact ⟨B,b,_,_,h true,h false⟩

lemma Admits.run {x : G.Y A} (hx : G.Admits S P x) (g : A ⇝ B) :
    G.Admits S P (run g x) := by
  intro ε hε
  obtain ⟨C,c,y,d⟩ := hx hε
  refine ⟨C,c, Wiring.run (g ⨷ idG) y, ?_⟩
  rw [send_run]
  conv_lhs => lhs; rhs; rw [← run_id (G.send _)]
  rwa [← run_par, dist_run]

lemma Admits.pack {x : G.Y A} (hx : G.Admits S P x) {y : G.Y B} (hy : G.Admits S P y) :
    G.Admits S P (x ⊠ y) := by
  intro ε hε
  obtain ⟨C,c,u,d⟩ := hx (half_pos hε)
  obtain ⟨D,e,v,d'⟩ := hy (half_pos hε)
  refine ⟨_,S.pair c e, Wiring.run weaveG (u ⊠ v), ?_⟩
  have h (p : G.Y C) (q : G.Y D) :
      (x ⊠ y) ⊠ p ⊠ q = Wiring.run weaveG ((x ⊠ p) ⊠ y ⊠ q) := by
    simp [weaveG, wakeG, run_seq]
  rw [P.pair, send_run, send_pack, send_pack, h, dist_run]
  exact (dist_pack_le ..).trans_lt ((add_lt_add d d').trans_eq (add_halves ε))

variable (G S P)

def family : Subfamily G.Y where
  carrier _ := {x | G.Admits S P x}
  pack_mem hx hy := Admits.pack hx hy
  run_mem g := fun h => Admits.run h g
  vac_mem := G.send_vac ▸ G.admits_send S P vac

/-- The supported part selected by a padding rule. -/
abbrev Slot : R → Type 1 := (G.family S P).obj

def put (x : X A) : G.Slot S P A := ⟨G.send x, G.admits_send S P x⟩

@[simp] lemma val_put (x : X A) : (G.put S P x).val = G.send x := rfl

instance : CompleteSpace (G.Slot S P A) :=
  (G.closed_admits S P A).completeSpace_coe

def inclusion : Enlargement X (G.Slot S P) where
  send := G.put S P
  send_vac := Subtype.ext G.send_vac
  send_run g x := Subtype.ext (G.send_run g x)
  send_pack x y := Subtype.ext (G.send_pack x y)
  dist_send := G.dist_send
  dense y _ hε := by
    obtain ⟨B,-,z,d⟩ := (show G.Admits S P y.val from y.property) hε
    exact ⟨B,P.o B,z,d⟩

end Gallery

end OAI.NumberTheory.Transcendence.PeriodBounds
