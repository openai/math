module

public import OAI.NumberTheory.Langlands.Spigot
public import OAI.NumberTheory.Langlands.FullSub.TensorFullSub
public import OAI.NumberTheory.Langlands.PiCat
import OAI.NumberTheory.Langlands.Spigot.SpigotMap
import OAI.NumberTheory.Langlands.Spigot.TowerMass
import OAI.NumberTheory.Langlands.TensorFunctorComposition

/-!
# Stock rotors

Finite stacks of towers, then diagonalize.
-/

namespace OAI.NumberTheory.Langlands.Spigot
open scoped Ac

variable {N : Ac} [Tensor N] {Y : N}

section Stack

variable (v : Spigot Y)

structure Lift where
  w : Spigot Y
  π : Mor w.carrier v.carrier

open bip

def step (c : v.Lift) : v.Lift where
  w := {
    carrier := bip v.carrier (c.w.carrier ⊗ₒ Y)
    val := (fst ≫ₐ v.val + snd ≫ₐ c.π ▷ₐ Y ≫ₐ (tBraid ..).hom) ≫ₐ Y ◁ₐ inl +
      snd ≫ₐ c.w.val ▷ₐ Y ≫ₐ (tAssoc ..).hom ≫ₐ Y ◁ₐ inr }
  π := fst

def climb : ℕ → v.Lift
  | 0 => ⟨v, aid _⟩
  | n+1 => step v (climb n)

theorem tower_climb (n) : Tower v n (v.climb n).w (v.climb n).π := by
  induction n with
  | zero => exact .leaf
  | succ n ih =>
    rw [climb]
    apply Tower.fork (q := snd) ih
    · change (lift fst snd).IsIso
      simp [Mor.IsIso.aid]
    all_goals
      have z {X X' : N} : Y ◁ₐ (0 : Mor X X') = 0 := (tLeft Y).map_zero ..
      simp [step, Mor.add_seq, ← wl_seq, z]
    rfl

theorem stack {r : N → ℝ} (hr : IsRank r)
    (all : ∀ c : ℝ, 0 < c → ∃ X, r X = c)
    (h : ℕ → ℕ) (d : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ u : ℕ → Spigot Y, r (u 0).carrier = a ∧ (∀ j, r (u j).carrier ≤ a) ∧
      ∀ j < d, ((u (j+1)).climb (h j)).w = u j := by
  induction d generalizing h a with
  | zero =>
    obtain ⟨E, he⟩ := all a ha
    exact ⟨fun _ => ⟨E, 0⟩, he, fun _ => he.le, by simp⟩
  | succ d ih =>
    have hm := one_le_mass (hr.nonneg Y) (h 0)
    have hm' := mass_pos (hr.nonneg Y) (h 0)
    obtain ⟨u, tip, bd, step⟩ := ih (fun j => h (j+1)) (div_pos ha hm')
    have rank := ((u 0).tower_climb (h 0)).rank hr
    rw [tip, div_mul_cancel₀ _ hm'.ne'] at rank
    refine ⟨fun j => Nat.casesOn j ((u 0).climb (h 0)).w u, rank, ?_, ?_⟩
    · rintro (_|j)
      · exact rank.le
      · exact (bd j).trans (div_le_self ha.le hm)
    · rintro (_|j) hj
      · rfl
      · exact step j (Nat.lt_of_succ_lt_succ hj)

theorem Tower.replace {v w w' : Spigot Y} {n} {p}
    (h : Tower v (n+1) w p) (f : Mor w'.carrier w.carrier) (hi : f.IsIso)
    (hf : w'.val ≫ₐ Y ◁ₐ f = f ≫ₐ w.val) :
    Tower v (n+1) w' (f ≫ₐ p) := by
  cases h with
  | @fork _ _ _ _ _ q t s l r =>
    apply Tower.fork (q := f ≫ₐ q) t
    · have : lift (f ≫ₐ p) (f ≫ₐ q) = f ≫ₐ lift p q := by apply ext_in <;> simp
      rw [this]
      exact hi.seq s
    · rw [wl_seq, ← Mor.seq_assoc, hf, Mor.seq_assoc, l, Mor.seq_add]
      simp only [Mor.seq_assoc]
    · rw [wl_seq, ← Mor.seq_assoc, hf, Mor.seq_assoc, r, Mor.seq_assoc]

end Stack

variable {I : Type*} {M : I → Ac} [∀ i, Tensor (M i)]
variable {P : FullSub (Ac.pi M)} [P.MulClosed] [P.UnitClosed] {Y : P.cat}

abbrev cell (v : Spigot Y) (i : I) : Spigot (Y.val i) :=
  ⟨v.carrier.val i, (P.incl.map v.val).coord i⟩

abbrev slice {v : Spigot Y} (l : Lift v) (i : I) : Lift (cell v i) :=
  ⟨l.w.cell i, (P.incl.map l.π).coord i⟩

theorem slice_climb (v : Spigot Y) (i : I) (n : ℕ) :
    slice (v.climb n) i = climb (v.cell i) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [climb, climb, ← ih]; rfl

variable (F : STFun P.cat N)

def Tail (d : I → ℕ) : Prop :=
  ∀ {X X' : P.cat} {f g : Mor X X'} (k : ℕ),
    (∀ i, k < d i → (P.incl.map f).coord i = (P.incl.map g).coord i) → F.map f = F.map g

theorem tail_iso {d} (h : Tail F d)
    {w w' : Spigot Y} (k : ℕ) (e : ∀ i, k < d i → cell w' i = cell w i) :
    ∃ f : Mor (w'.map F).carrier (w.map F).carrier, f.IsIso ∧
      (w'.map F).val ≫ₐ F Y ◁ₐ f = f ≫ₐ (w.map F).val := by
  have (i : I) : ∃ (f : Mor (cell w' i).carrier (cell w i).carrier)
      (g : Mor (cell w i).carrier (cell w' i).carrier), k < d i →
      f ≫ₐ g = aid _ ∧ g ≫ₐ f = aid _ ∧
      (cell w' i).val ≫ₐ Y.val i ◁ₐ f = f ≫ₐ (cell w i).val := by
    by_cases a : k < d i
    · rw [e i a]
      exact ⟨aid _, aid _, by simp⟩
    · exact ⟨0, 0, fun ak => absurd ak a⟩
  choose f g hfg using this
  let a : Mor w'.carrier w.carrier := Ac.piMor f
  let b : Mor w.carrier w'.carrier := Ac.piMor g
  refine ⟨F.map a, ⟨F.map b, ?_, ?_⟩, ?_⟩
  · dsimp only [Spigot.map]
    rw [← F.map_seq, ← F.map_aid]
    exact h k (fun i hi => (hfg i hi).1)
  · dsimp only [Spigot.map]
    rw [← F.map_seq, ← F.map_aid]
    exact h k (fun i hi => (hfg i hi).2.1)
  · apply (F.mul Y w.carrier).hom_isIso.cancel_right.mp
    simp only [Spigot.map, Mor.seq_assoc, F.mul_nat_left, IsoA.inv_hom_seq, IsoA.inv_hom,
      Mor.seq_aid, ← F.map_seq]
    exact h k (fun i hi => (hfg i hi).2.2)

/-- A rotor comes from finite stacks if one can pass limits of rank-bounded
families of arrows from a countably incomplete filter. -/
public theorem rotor_of_return
    (d : I → ℕ)
    {r : N → ℝ} {rho : ∀ i, M i → ℝ}
    (hr : ∀ i, IsRank (rho i))
    (ha : ∀ i (c : ℝ), 0 < c → ∃ X, rho i X = c)
    (hm : ∀ X : Ac.pi M, (∀ i, rho i (X i) ≤ 1) → P.mem X)
    (ho : ∀ X : P.cat, (∀ i, rho i (X.val i) = 1) → r (F X) = 1)
    (ht : ∀ {X X' : P.cat} {f g : Mor X X'} (k : ℕ),
      (∀ i, k < d i → (P.incl.map f).coord i = (P.incl.map g).coord i) →
        F.map f = F.map g)
    {Z : N} (e : IsoA (F Y) Z) :
    ∃ v : Spigot Z, v.Rotor r := by
  choose u root bd climb using
    fun i => stack (Y := Y.val i) (hr i) (ha i) height (d i) zero_lt_one
  let v (j : ℕ) : Spigot Y :=
    ⟨⟨_, hm (fun i => (u i j).carrier) (fun i => bd i j)⟩, Ac.piMor fun i => (u i j).val⟩
  suffices ((v 0).map F).Rotor r from ⟨_, this.post e.hom_isIso⟩
  refine ⟨⟨fun j => (v j).map F, rfl, ?_⟩, ho _ root⟩
  intro j
  have eq i (h : j < d i) :
      cell (v j) i = cell ((v (j+1)).climb (height j)).w i := by
    change _ = (slice _ i).w
    rw [slice_climb]
    exact (climb i j h).symm
  obtain ⟨f, hi, hf⟩ := tail_iso F ht j eq
  exact ⟨_, (((v (j+1)).tower_climb (height j)).map F).replace f hi hf⟩

end OAI.NumberTheory.Langlands.Spigot
