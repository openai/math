module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Regatta
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Tier

/-!
# Bass and tracing in a neutral gallery

Extension to `Mast` of the component of `Rig` scalar escape
concerning bass (infimum at depth 0+).
`Tracer` is the enlargement law for bass tracing (constancy when
the spirit is fixed). `Masquerade` lets us get to any other spirit
at controlled cost. With `tracer` and `masquerade` from separate
modules these will be available for any Mast.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open Tags.String MGL Set

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {z : S.Timbre p} {k : ℕ} {C : ℝ}

namespace Mast

variable {a : l.Mast} {u : a.U z} {d : AutoSpace S.n F} {x y : a.String z}

def bass (u : a.U z) (d : AutoSpace S.n F) (x : a.String z) : ℝ :=
  sInf (u d '' {y | ∃ t > 0, Synch t x y})

def Tested (u : a.U z) (k : ℕ) (C : ℝ) : Prop :=
  ∃ r > (0 : ℝ), Tests u k r C

def Traced (u : a.U z) (k : ℕ) : Prop :=
  ∀ d ∈ Rig.levels S k, ∀ x y : a.String z, x.Bounded k → y.Bounded k →
    x.spirit = y.spirit → bass u d x = bass u d y

def Tracer (a : l.Mast) : Prop :=
  ∀ k, ∃ n ≥ k, ∀ {z C} (u : a.U z), Tested u n C → Traced u k

def Masquerade (a : l.Mast) : Prop :=
  ∀ k : ℕ, ∃ K : Set l.J, IsCompact K ∧
    ∀ {z} (x y : a.String z), x.Bounded k → y.Bounded k →
      ∃ j ∈ K, ((a.cue z).shift j⁻¹ x).spirit = y.spirit

lemma Traced.weaken (h : Traced u k) {m} (hle : m ≤ k) : Traced u m :=
  fun d hd x y hx hy => h d ((Rig.levels S).subset hle hd) x y
    (hx.weaken (by exact_mod_cast hle)) (hy.weaken (by exact_mod_cast hle))

lemma pick_bass {b : ℝ} (h : bass u d x < b) :
    ∃ y, (∃ t > 0, Synch t x y) ∧ u d y < b := by
  by_contra! hf
  apply h.not_ge
  exact le_csInf ⟨_,x,⟨1,one_pos,.refl _⟩,rfl⟩ (by rintro _ ⟨_,hy,rfl⟩; exact hf _ hy)

namespace Tested

variable (hu : Tested u k C)
include hu

lemma weaken {m} (hle : m ≤ k) : Tested u m C := by
  obtain ⟨r,hr,h⟩ := hu
  exact ⟨r,hr,h.weaken hle⟩

lemma shift (d : AutoSpace S.n F) (x : a.String z) (j : l.J) :
    u (Rig.mark d j) ((a.cue z).shift j⁻¹ x) = u d x := by
  obtain ⟨_,_,h⟩ := hu
  exact h.shift d x j

lemma shift_bass (d : AutoSpace S.n F) (x : a.String z) (j : l.J) :
    bass u (Rig.mark d j) ((a.cue z).shift j⁻¹ x) = bass u d x := by
  unfold bass
  apply congrArg
  ext
  constructor
  · rintro ⟨y,⟨t,ht,hy⟩,rfl⟩
    refine ⟨(a.cue z).shift j y, ⟨t,ht,?_⟩, ?_⟩
    · rw [← (a.cue z).synch_shift j⁻¹, ← Quake.shift_mul, inv_mul_cancel, Quake.shift_one]
      exact hy
    · rw [← hu.shift d _ j, ← Quake.shift_mul, inv_mul_cancel, Quake.shift_one]
  · rintro ⟨y,⟨t,ht,hy⟩,rfl⟩
    exact ⟨_,⟨t,ht, (Quake.synch_shift ..).mpr hy⟩,hu.shift ..⟩

variable (hd : d ∈ Rig.levels S k) (hx : x.Bounded k)
include hd hx

lemma bass_le (hy : ∃ t > 0, Synch t x y) : bass u d x ≤ u d y := by
  obtain ⟨_,_,h⟩ := hu
  obtain ⟨b,hb⟩ := h.lower d hd
  refine csInf_le ⟨b,?_⟩ ⟨_,hy,rfl⟩
  rintro _ ⟨_,⟨_,ht,he⟩,rfl⟩
  exact hb _ ((he.bounded_iff ht).mp hx)

lemma bass_le_self : bass u d x ≤ u d x :=
  hu.bass_le hd hx ⟨1,one_pos,.refl _⟩

end Tested

lemma Masquerade.relabel [HaveLocale] (h : a.Masquerade) (k : ℕ) :
    ∃ n ≥ k, ∀ {z C} (u : a.U z), Traced u n → Tested u n C →
      ∀ d ∈ Rig.levels S k, ∀ x y : a.String z, x.Bounded k → y.Bounded k →
        ∃ e ∈ Rig.levels S n, Rig.Via l d e ∧ bass u e y = bass u d x := by
  obtain ⟨K,hK,hK'⟩ := h k
  obtain ⟨i,hi⟩ := Rig.tier_mark k hK
  obtain ⟨j,hj⟩ := Rig.tier_shift l k (hK.image continuous_inv)
  let n := max k (max i j)
  refine ⟨n,le_max_left ..,fun u ht hu d hd x y hx hy => ?_⟩
  obtain ⟨g,hg,hs⟩ := hK' x y hx hy
  have he := (Rig.levels S).subset (show i ≤ n by omega) (hi d hd g hg)
  exact ⟨_,he,⟨g,rfl⟩,
    (ht _ he _ _ (hy.weaken (by omega))
      ((hj _ (mem_image_of_mem _ hg) hx).weaken (by omega)) hs.symm).trans
        (hu.shift_bass ..)⟩

end Mast

lemma Rig.Tested.mast {a : l.Rig} {u : a.U z} (h : Rig.Tested u k C) :
    Mast.Tested (a := a.mast) u k C := by
  obtain ⟨r,hr,(hu : Rig.Tests ..)⟩ := h
  exact ⟨r,hr,hu.mast⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
