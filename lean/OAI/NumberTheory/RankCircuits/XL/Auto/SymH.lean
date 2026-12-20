module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Localized
public import OAI.NumberTheory.RankCircuits.XL.Auto.Symbol
public import OAI.NumberTheory.RankCircuits.XL.Auto.Divs

/-!
# Space of centered localized symbols
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

variable (p : Primes) (t : Primes → ℤ_[p])

/-- A copy of the subrepresentation. We use this to keep implementation
details opaque to reduction. -/
structure SymModel where
  carrier : Type
  [group : AddCommGroup carrier]
  [modl : Module ℤ_[p] carrier]
  [action : DistribMulAction GA carrier]
  val : carrier →ₗ[ℤ_[p]] Symb (Divs p)
  shift : ∀ (g : GA) x, val (g • x) = g • val x
  inj : Function.Injective val
  image : ∀ s, (∃ x, val x = s) ↔ Centered s ∧ Localized p t s

lemma exists_symModel : Nonempty (SymModel p t) := by
  let U := centeredSpace ℤ_[p] (Symb (Divs p)) ⊓ localSpace p t _
  have mem (s) : s ∈ U ↔ Centered s ∧ Localized p t s := Iff.rfl
  let : DistribMulAction GA U := {
    smul := fun g s =>
      ⟨g • s.val, (mem _).mpr (by
        obtain ⟨c,l⟩ := (mem _).mp s.property
        exact ⟨c.shift g,l.shift g⟩)⟩
    one_smul _ := Subtype.ext (one_smul _ _)
    mul_smul _ _ _ := Subtype.ext (mul_smul ..)
    smul_zero _ := Subtype.ext (smul_zero _)
    smul_add _ _ _ := Subtype.ext (smul_add ..)
  }
  exact ⟨{
    carrier := U
    val := U.subtype
    shift := fun _ _ => rfl
    inj := Subtype.val_injective
    image := fun _ => ⟨by rintro ⟨x,rfl⟩; exact x.property, fun h => ⟨⟨_,h⟩,rfl⟩⟩
  }⟩


def symModel : SymModel p t :=
  Classical.choice (exists_symModel p t)

/-- Localized centered module. -/
def SymH := (symModel p t).carrier

namespace SymH

instance : AddCommGroup (SymH p t) := (symModel p t).group
instance : Module ℤ_[p] (SymH p t) := (symModel p t).modl
instance : DistribMulAction GA (SymH p t) := (symModel p t).action

variable {p t}

def val : SymH p t →ₗ[ℤ_[p]] Symb (Divs p) := (symModel p t).val

lemma val_injective : Function.Injective (val (t := t)) := (symModel p t).inj

@[simp] lemma val_shift (g : GA) (x : SymH p t) : val (g • x) = g • x.val :=
  (symModel p t).shift _ _

@[ext] lemma ext {x y : SymH p t} (h : val x = val y) : x = y :=
  val_injective h

instance : SMulCommClass GA ℤ_[p] (SymH p t) where
  smul_comm g r x := val_injective (by
    rw [val_shift, map_smul, map_smul, val_shift, smul_comm g r])

instance : AdSmooth (SymH p t) :=
  AdSmooth.of_injective val val_shift val_injective

lemma exists_val (s : Symb (Divs p)) :
    (∃ x : SymH p t, val x = s) ↔ Centered s ∧ Localized p t s :=
  (symModel p t).image s

def of (s : Symb (Divs p)) (c : Centered s) (l : Localized p t s) : SymH p t :=
  ((exists_val s).mpr ⟨c,l⟩).choose

@[simp] lemma val_of (s : Symb (Divs p)) (c : Centered s) (l : Localized p t s) :
    val (of s c l) = s :=
  ((exists_val s).mpr ⟨c,l⟩).choose_spec

variable (x : SymH p t)

lemma centered_val : Centered x.val :=
  ((exists_val _).mp ⟨x,rfl⟩).1

lemma localized_val : Localized p t x.val :=
  ((exists_val _).mp ⟨x,rfl⟩).2

lemma centered : Centered x :=
  (centered_map_iff val val_shift val_injective).mp x.centered_val

lemma localized : Localized p t x :=
  (localized_map_iff val val_shift val_injective).mp x.localized_val

@[simp] lemma stable_val (q : Primes) (U) :
    Stable q U x.val ↔ Stable q U x :=
  stable_map_iff _ val_shift val_injective

@[simp] lemma sph_val (q : Primes) :
    Sph q x.val ↔ Sph q x := x.stable_val _ _

@[simp] lemma fixed_val (L : Level) :
    Fixed L x.val ↔ Fixed L x :=
  fixed_map_iff _ val_shift val_injective

@[simp] lemma new_val (q : Primes) (n : ℕ) :
    New q n x.val ↔ New q n x :=
  new_map_iff _ val_shift val_injective

@[simp] lemma val_Hec (q : Primes) : val (Hec q x) = Hec q x.val :=
  map_Hec _ val val_shift x

@[simp] lemma val_Up (q : Primes) : val (Up q x) = Up q x.val :=
  map_Up _ val val_shift x

@[simp] lemma val_Lower (q : Primes) (n : ℕ) : val (Lower q n x) = Lower q n x.val :=
  map_Lower _ _ val val_shift x

end SymH

end OAI.NumberTheory.RankCircuits.XL.Auto
