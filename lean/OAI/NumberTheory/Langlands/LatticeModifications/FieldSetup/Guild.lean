module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.RepPrisms
public import OAI.NumberTheory.Langlands.MGL.Concrete

/-!
# Change-of-marking level from the away lattice

At each rational prime use stabilizer of the lattice in the main block,
i.e., pullback of integral GL along W with appropriate conjugation
(for our basis, `shear`). This also generates the default case of a
principal level; for convenience we keep the literal principal
subgroup `levelK` as `S.b` in that case and prove that it's what W
yields, as part of our universal law `Guild`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
open Matrix MGL

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)
  (p : Nat.Primes)

/-- Local representation transported to our basis. -/
def registerGuild : AtPrime S.n F p →* GL S.Main ℚ_[p.val] where
  toFun g := (S.shearP p)⁻¹ * S.Wp p (insertPrime g) * S.shearP p
  map_one' := by simp
  map_mul' := by intros; simp [mul_assoc]

/-- Stabilizer of the local lattice. -/
def Kp : Subgroup (AtPrime S.n F p) where
  carrier := {g | Whole (S.registerGuild p g) ∧ Whole (S.registerGuild p g)⁻¹}
  one_mem' := by
    change Whole _ ∧ Whole _
    rw [map_one, inv_one]
    exact ⟨Whole.one, Whole.one⟩
  mul_mem' {g h} := by
    rintro ⟨hg,hg'⟩ ⟨hh,hh'⟩
    change Whole _ ∧ Whole _
    rw [map_mul, _root_.mul_inv_rev]
    exact ⟨hg.mul hh, hh'.mul hg'⟩
  inv_mem' {g} h := by
    change Whole _ ∧ Whole _
    rw [map_inv, inv_inv]
    exact ⟨h.2,h.1⟩

/-- Level for the marking group. -/
def b : Subgroup (MGL S.n (Adele F)) :=
  S.tilt.elim (levelK S.n F S.conductor)
    (fun _ => arch.ker ⊓ ⨅ p, (S.Kp p).comap (primePart p))

lemma b_le : S.b ≤ FinGL S.n F := by
  unfold b
  cases S.tilt with
  | none => dsimp; exact levelK_le_finGL ..
  | some _ => exact fun _ h => mem_finGL_iff_arch.mpr h.1

lemma b_default (h : S.tilt = none) : S.b = levelK S.n F S.conductor := by
  rw [b, h]; rfl

/-- Level is compact-open and factors as the required product at all primes. -/
structure Guild : Prop extends LevelOK S.b where
  mem (g) : g ∈ S.b ↔ arch g = 1 ∧ ∀ p, primePart p g ∈ S.Kp p
  good (p : Nat.Primes) (h : ¬ p.val ∣ S.conductor) : S.Kp p = AtPrime.maxK S.n F p

variable {S}

lemma Guild.prime (u : S.Guild) (p : Nat.Primes) (h : ¬ p.val ∣ S.conductor) :
    PrimeOK S.b p where
  toLevelOK := u.toLevelOK
  max hg := by
    rw [← u.good p h]
    exact ((u.mem _).mp hg).2 p
  insert {x} hx := by
    refine (u.mem _).mpr ⟨arch_insertPrime _, fun q => ?_⟩
    by_cases e : q = p
    · subst q
      rwa [u.good p h, primePart_insertPrime]
    · have : primePart q (insertPrime x) = 1 := by
        funext v
        change eval _ _ = 1
        rw [eval_insertPrime, factorsPrime, dite_eq_right (fun z => e (v.property.symm.trans z))]
      rw [this]
      exact Subgroup.one_mem _

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
