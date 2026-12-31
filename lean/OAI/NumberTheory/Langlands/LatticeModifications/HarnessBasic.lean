module

public import OAI.NumberTheory.Langlands.LatticeModifications.TrajSpec
public import OAI.NumberTheory.Langlands.LatticeModifications.WallCable

/-!
# Harnesses

A cable per lane. Roll D turns, pack onto a numbered shelf.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory AG _root_.OAI.NumberTheory.Langlands.Witt Cable

variable {k : Type} [CommRing k] {p : ℕ} [Fact p.Prime] [ZeroCast k p]
  {X Y : Space k} {G : GD X} {H : GD Y} {f : Y ⟶ X}
  {n : ℕ}
  {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]

namespace Shelf

variable {m : ℕ} {E L : Type} (r : Shelf (Fin n) m E L)
  {R S : Type} [CommRing R] [CommRing S]

/-- Packing, returning a one-wire gauge. -/
def pack : (L → Gauge m E R) →* Gauge n Unit R where
  toFun x _ := r.fill x
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul ..

lemma map_pack (φ : R →+* S) (x : L → Gauge m E R) :
    Gauge.map φ (r.pack x) = r.pack (fun i => Gauge.map φ (x i)) :=
  funext fun _ => r.map_fill ..

variable [ZeroCast R p] [PerfectRing R p]

lemma fil_pack {a : ℤ} (ha : a ≤ 0) (x : L → Gauge m E (Laurent p R)) :
    (Gauge.matrix (r.pack x)).Fil a ↔ ∀ l, (Gauge.matrix (x l)).Fil a := by
  constructor
  · intro h l e i j
    change ((x l e).val i j).Fil a
    rw [← r.fill_diag]
    exact h () _ _
  · intro h _ i j
    change ((r.fill x).val i j).Fil a
    induction i, j using r.entry_induction with
    | diag => rw [r.fill_diag]; exact h _ _ _ _
    | other _ _ _ _ h => rw [r.fill_other _ h]; exact Laurent.zero_fil _
    | row _ _ h =>
      rw [r.fill_row _ h]
      split
      · exact Laurent.one_fil.weaken ha
      · exact Laurent.zero_fil _

lemma bounded_pack {b : ℤ} (hb : 0 ≤ b) (x : L → Gauge m E (Laurent p R)) :
    (r.pack x).Bounded b ↔ ∀ l, (x l).Bounded b := by
  rw [Gauge.Bounded, ← map_inv, r.fil_pack (by omega), r.fil_pack (by omega),
    ← forall_and]
  rfl

def packSocket (a : L → Socket p G m E) : Socket p G n Unit where
  wire g := r.pack (fun i => (a i).wire g)
  map φ g := by rw [map_pack]; exact congrArg _ (funext fun _ => Socket.map ..)
  comp g h e := by rw [← map_mul]; exact congrArg _ (funext fun _ => Socket.comp ..)
  integral _ := (r.bounded_pack le_rfl _).mpr fun _ => Socket.integral ..

lemma packSocket_back (a : L → Socket p G m E) (τ : Equiv.Perm E)
    (hτ : τ = 1) (D : ℕ) :
    r.packSocket (fun i => (a i).back τ D) = (r.packSocket a).back 1 D := by
  subst τ
  exact Socket.ext fun _ => (r.map_pack ..).symm

variable {a b : L → Socket p G m E}

def packPass (v : ∀ i, Pass (a i) (b i)) :
    Pass (r.packSocket a) (r.packSocket b) where
  T x := r.pack (fun i => (v i).T x)
  map φ x := by rw [map_pack]; exact congrArg _ (funext fun _ => Pass.map ..)
  act g := by
    simp only [packSocket, ← map_mul]
    exact congrArg _ (funext fun _ => Pass.act ..)

lemma narrow_packPass {v : ∀ i, Pass (a i) (b i)} {w}
    (h : ∀ i, (v i).Narrow w) : (r.packPass v).Narrow w :=
  fun _ _ x => (r.bounded_pack (Int.natCast_nonneg w) _).mpr fun i => h i x

end Shelf

structure Harness (p : ℕ) [Fact p.Prime] [ZeroCast k p]
    (G : GD X) (s : BankSpec) (σ : Equiv.Perm s.Wire) where
  lane : s.Lane → Cable p G s.width s.Wire σ 1

namespace Harness

variable {s : BankSpec} {σ : Equiv.Perm s.Wire} {m w : ℕ}
variable (h : Harness p G s σ)

def T (D : ℕ) (x : X A) : s.Bank (Laurent p A) :=
  fun l => ((h.lane l).roll D).T x

def Narrow (m : ℕ) : Prop :=
  ∀ l, (h.lane l).Narrow m

lemma T_zero (x : X A) : h.T 0 x = 1 := rfl

lemma T_one (x : X A) : h.T 1 x = fun l => (h.lane l).T x := by
  funext l
  unfold T
  rw [Cable.T_roll_succ, Cable.T_roll_zero, map_one, mul_one]

lemma T_succ (D : ℕ) (x : X A) :
    h.T (D+1) x = h.T 1 x * fun l => Gauge.back σ 1 (h.T D x l) := by
  rw [T_one]
  rfl

def pull (u : H.Map G f) : Harness p H s σ where
  lane l := (h.lane l).pull u

lemma T_pull (u : H.Map G f) (D : ℕ) (x : Y A) :
    (h.pull u).T D x = h.T D (f.app x) := by
  induction D with
  | zero => rfl
  | succ d ih => rw [T_succ, h.T_succ d, T_one, T_one, ih]; rfl

lemma Narrow.pull {h : Harness p G s σ} (hh : h.Narrow m)
    (u : H.Map G f) : (h.pull u).Narrow m :=
  fun l => (h.lane l).narrow_pull (hh l) u

abbrev socket (l : s.Lane) := (h.lane l).socket

variable {a : s.Lane → Socket p G s.width s.Wire}

def place (v : ∀ l, Pass (h.socket l) (a l)) : Harness p G s σ where
  lane l := (h.lane l).place (v l)

lemma Narrow.place {h : Harness p G s σ} (hh : h.Narrow m)
    {v : ∀ l, Pass (h.socket l) (a l)} (hv : ∀ l, (v l).Narrow w) :
    (h.place v).Narrow (w + m + w) :=
  fun l => (h.lane l).narrow_place (hh l) (hv l)

lemma T_place (v : ∀ l, Pass (h.socket l) (a l))
    (D : ℕ) (x : X A) (l : s.Lane) :
    (h.place v).T D x l =
      ((v l).T x)⁻¹ * (h.T D x l * Gauge.back (σ ^ D) D ((v l).T x)) := by
  induction D with
  | zero => simp [T_zero, Gauge.back_zero]
  | succ d ih =>
    rw [T_succ, h.T_succ d, Pi.mul_apply, Pi.mul_apply, T_one, T_one, ih]
    simp only [place, Cable.T_place, map_mul, map_inv, mul_assoc, mul_inv_cancel_left,
      Gauge.back_back, pow_succ, add_comm 1 d]

def pack (D : ℕ) (hσ : σ ^ D = 1) (r : s.shelf (Fin n)) :
    Cable p G n Unit 1 D where
  socket := r.packSocket h.socket
  pass := (r.packPass (fun l => ((h.lane l).roll D).pass)).cast rfl
    (r.packSocket_back _ _ hσ D)

lemma T_pack (D : ℕ) (hσ : σ ^ D = 1) (r : s.shelf (Fin n)) (x : X A) :
    (h.pack D hσ r).T x = r.pack (h.T D x) := rfl

lemma Narrow.pack {h : Harness p G s σ} (hh : h.Narrow m)
    (D : ℕ) (hσ : σ ^ D = 1) (r : s.shelf (Fin n)) :
    (h.pack D hσ r).Narrow (D * m) :=
  r.narrow_packPass (fun l => (h.lane l).narrow_roll (hh l) D)

end Harness
end OAI.NumberTheory.Langlands.LatticeModifications
