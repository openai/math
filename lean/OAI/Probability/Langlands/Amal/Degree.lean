module

public import OAI.Probability.Langlands.Amal.Slots
public import Mathlib.Order.Directed

/-!
# Prefix support for the slot action
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Amal

/-- Like a Finsupp, with the finiteness witness in Prop. This makes
the permutation action strictly functorial and additive. -/
structure Degree (κ : Type) where
  size : κ → ℕ
  finite : Set.Finite {i | size i ≠ 0}

namespace Degree

variable {κ : Type}

instance : CoeFun (Degree κ) (fun _ => κ → ℕ) := ⟨size⟩

@[ext] theorem ext {d e : Degree κ} (h : ∀ i, d i = e i) : d = e := by
  cases d; cases e; congr; exact funext h

instance : Zero (Degree κ) := ⟨⟨fun _ => 0, by simp⟩⟩

instance : Add (Degree κ) where
  add d e := ⟨fun i => d i + e i, (d.finite.union e.finite).subset (by
    intro i
    simp
    omega)⟩

@[simp] theorem zero_apply (i) : (0 : Degree κ) i = 0 := rfl
@[simp] theorem add_apply (d e : Degree κ) (i) : (d+e) i = d i + e i := rfl

instance : AddCommMonoid (Degree κ) where
  zero_add _ := ext fun _ => Nat.zero_add _
  add_zero _ := rfl
  add_comm _ _ := ext fun _ => Nat.add_comm _ _
  add_assoc _ _ _ := ext fun _ => Nat.add_assoc _ _ _
  nsmul := nsmulRec

instance : Preorder (Degree κ) := Preorder.lift size

instance : IsDirectedOrder (Degree κ) :=
  ⟨fun d e => ⟨d+e, fun _ => Nat.le_add_right _ _, fun _ => Nat.le_add_left _ _⟩⟩

end Degree

namespace Slots

variable {Λ κ : Type}

def Fits (x : Slots Λ κ) (d : Degree κ) : Prop :=
  ∀ i, (x.row i).On (Set.Iio (d i))

variable {x y : Slots Λ κ} {d e : Degree κ}

theorem one_fits : (1 : Slots Λ κ).Fits d := fun _ => Rotor.one_on

theorem Fits.mono (h : x.Fits d) (he : d ≤ e) : x.Fits e :=
  fun i => (h i).mono (fun _ hj => Nat.lt_of_lt_of_le hj (he i))

theorem Fits.mul (h : x.Fits d) (h' : y.Fits d) : (x*y).Fits d :=
  fun i => (h i).mul (h' i)

theorem fits_some (x : Slots Λ κ) : ∃ d, x.Fits d := by
  classical
  choose n hn using fun i => (x.row i).exists_bound
  let a (i : κ) := if x.row i = 1 then 0 else n i
  refine ⟨⟨a, x.finite.subset (fun i hi h => hi (ite_eq_left h))⟩, ?_⟩
  intro i
  by_cases hi : x.row i ≠ 1
  · change (x.row i).On (Set.Iio (a i))
    simpa [a,hi] using hn i
  rw [not_not.mp hi]
  exact Rotor.one_on

theorem extend (d : Degree κ) {a b : κ → ℕ → ℕ}
    (ha : ∀ i, Set.InjOn (a i) (Set.Iio (d i)))
    (hb : ∀ i, Set.InjOn (b i) (Set.Iio (d i))) :
    ∃ p : (Slots Λ κ)ˣ, ∀ i k, k < d i → (p.val.row i).dst (a i k) = b i k := by
  choose r hout hin using fun i => Rotor.extend (Λ := Λ) _ (ha i) (hb i)
  obtain ⟨p,hp⟩ := unit_synth r (d.finite.subset (fun i hi h => hi (hout i h)))
  exact ⟨p, fun i => by rw [hp]; exact hin i⟩

theorem Fits.place_conj (h : x.Fits d) {a b : κ → ℕ ↪ ℕ} (p : (Slots Λ κ)ˣ)
    (hp : ∀ i k, k < d i → (p.val.row i).dst (a i k) = b i k) :
    place a x * p.val = p.val * place b x :=
  ext fun i => (Rotor.place_conj (f := a i) (g := b i) (h i)
    (Units.map (project i) p) (hp i))

theorem place_inner (d : Degree κ) (a : κ → ℕ ↪ ℕ) :
    ∃ p : (Slots Λ κ)ˣ, ∀ x : Slots Λ κ, x.Fits d → x * p.val = p.val * place a x := by
  obtain ⟨p,hp⟩ := extend (Λ := Λ) d (fun _ => Function.injective_id.injOn)
    (fun i => (a i).injective.injOn)
  exact ⟨p, fun x h => by simpa using h.place_conj (a := fun _ => .refl _) (b := a) p hp⟩

def evens : ℕ ↪ ℕ := ⟨fun i => 2*i, by intro i j h; dsimp at h; omega⟩
def odds : ℕ ↪ ℕ := ⟨fun i => 2*i+1, by intro i j h; dsimp at h; omega⟩

@[simp] theorem evens_apply (i) : evens i = 2*i := rfl
@[simp] theorem odds_apply (i) : odds i = 2*i+1 := rfl

theorem eo_disjoint : Disjoint (Set.range evens) (Set.range odds) := by
  rw [Set.disjoint_left]
  rintro _ ⟨_,rfl⟩ ⟨_,h⟩
  rw [evens_apply, odds_apply] at h
  omega

abbrev ev : Slots Λ κ →* Slots Λ κ := place fun _ => evens
abbrev od : Slots Λ κ →* Slots Λ κ := place fun _ => odds

theorem eo_comm (x y : Slots Λ κ) : ev x * od y = od y * ev x :=
  place_comm (fun _ => eo_disjoint) x y

theorem eo_univ {f g : ℕ ↪ ℕ} (h : Disjoint (Set.range f) (Set.range g)) :
    ∃ e : ℕ ↪ ℕ, evens.trans e = f ∧ odds.trans e = g := by
  have hne (i j) : f i ≠ g j :=
    fun he => Set.disjoint_left.mp h ⟨_,rfl⟩ ⟨_,he.symm⟩
  let a (i : ℕ) := if i%2=0 then f (i/2) else g (i/2)
  have ha : Function.Injective a := by
    intro i j he
    simp only [a] at he
    split_ifs at he
    · have := f.injective he; omega
    · exact (hne _ _ he).elim
    · exact (hne _ _ he.symm).elim
    · have := g.injective he; omega

  refine ⟨⟨a,ha⟩, ?_, ?_⟩
  · ext i
    simp [a]
  · ext i
    change a (2*i+1) = g i
    simp only [a]
    rw [ite_eq_right (by omega), show (2*i+1)/2=i by omega]

end Slots

end OAI.Probability.Langlands.Amal
