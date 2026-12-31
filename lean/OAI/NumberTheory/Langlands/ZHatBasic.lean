module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Topology.Algebra.Ring.Basic

/-!
# Profinite integers

`ZHat` is a compact topological ring, the inverse limit of `ZMod n` for
positive `n`. We keep the implementation hidden; use `ZHat.toZMod`,
`ZHat.ext`, `ZHat.ofFamily`, `ZHat.continuous_iff`.
-/

noncomputable section

open Function Filter Topology

namespace OAI.NumberTheory.Langlands

private def coherent : Subring (∀ n : ℕ+, ZMod (n : ℕ)) where
  carrier := {x | ∀ (m n : ℕ+) (h : (m : ℕ) ∣ n), ZMod.castHom h _ (x n) = x m}
  zero_mem' _ _ _ := map_zero _
  one_mem' _ _ _ := map_one _
  add_mem' hx hy m n h :=
    (map_add _ _ _).trans (congrArg₂ (· + ·) (hx m n h) (hy m n h))
  mul_mem' hx hy m n h :=
    (map_mul _ _ _).trans (congrArg₂ (· * ·) (hx m n h) (hy m n h))
  neg_mem' hx m n h := (map_neg _ _).trans (congrArg (- ·) (hx m n h))

/-- The ring of profinite integers. -/
public def ZHat : Type := coherent

namespace ZHat

public section

@[no_expose] instance : CommRing ZHat := inferInstanceAs (CommRing coherent)
@[no_expose] instance : TopologicalSpace ZHat := inferInstanceAs (TopologicalSpace coherent)
instance : IsTopologicalRing ZHat := inferInstanceAs (IsTopologicalRing coherent)
instance : T2Space ZHat := inferInstanceAs (T2Space coherent)
instance : TotallyDisconnectedSpace ZHat :=
  inferInstanceAs (TotallyDisconnectedSpace coherent)

private def family (x : ZHat) : ∀ n : ℕ+, ZMod (n : ℕ) := Subtype.val x

private lemma embedding : IsEmbedding family := IsEmbedding.subtypeVal

instance : SecondCountableTopology ZHat := embedding.secondCountableTopology

instance : CompactSpace ZHat := by
  have hc : IsClosed (coherent : Set (∀ n : ℕ+, ZMod (n : ℕ))) := by
    change IsClosed {x : ∀ n : ℕ+, ZMod (n : ℕ) |
      ∀ (m n : ℕ+) (h : (m : ℕ) ∣ n), ZMod.castHom h _ (x n) = x m}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun m ↦ isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply n)) (continuous_apply m)
  exact isCompact_iff_compactSpace.mp hc.isCompact

/-- Reduction modulo a positive integer. -/
def toZMod (n : ℕ) [NeZero n] : ZHat →+* ZMod n :=
  (Pi.evalRingHom (fun n : ℕ+ ↦ ZMod (n : ℕ)) ⟨n, NeZero.pos n⟩).comp coherent.subtype

theorem castHom_toZMod {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) (x : ZHat) :
    ZMod.castHom h _ (toZMod n x) = toZMod m x :=
  (Subtype.prop x) ⟨m, NeZero.pos m⟩ ⟨n, NeZero.pos n⟩ h

@[ext]
theorem ext {x y : ZHat}
    (h : ∀ (n : ℕ) [NeZero n], toZMod n x = toZMod n y) : x = y :=
  embedding.injective (funext fun n ↦ h n)

section
variable (x : ∀ (n : ℕ) [NeZero n], ZMod n)
  (hx : ∀ (m n : ℕ) [NeZero m] [NeZero n] (h : m ∣ n), ZMod.castHom h _ (x n) = x m)

/-- Construct a profinite integer from compatible residues. -/
def ofFamily : ZHat :=
  ⟨fun n ↦ x n, fun m n h ↦ hx m n h⟩

@[simp] theorem toZMod_ofFamily (n : ℕ) [NeZero n] : toZMod n (ofFamily x hx) = x n := by
  rfl

end

theorem toZMod_surjective (n : ℕ) [NeZero n] : Surjective (toZMod n) := fun a ↦
  ⟨a.val, (map_natCast _ _).trans (ZMod.natCast_zmod_val a)⟩

set_option backward.isDefEq.respectTransparency.types false in
@[fun_prop] theorem continuous_toZMod (n : ℕ) [NeZero n] : Continuous (toZMod n) :=
  (continuous_apply (⟨n, NeZero.pos n⟩ : ℕ+)).comp embedding.continuous

theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → ZHat} :
    Continuous f ↔ ∀ (n : ℕ) [NeZero n], Continuous fun x ↦ toZMod n (f x) :=
  ⟨fun h n _ ↦ (continuous_toZMod n).comp h, fun h ↦
    embedding.continuous_iff.mpr (continuous_pi fun n ↦ h n)⟩

theorem tendsto_iff {X : Type*} {l : Filter X} {f : X → ZHat} {y : ZHat} :
    Tendsto f l (𝓝 y) ↔ ∀ (n : ℕ) [NeZero n], ∀ᶠ x in l, toZMod n (f x) = toZMod n y := by
  rw [embedding.toIsInducing.tendsto_nhds_iff, tendsto_pi_nhds]
  simp only [nhds_discrete, tendsto_pure]
  exact ⟨fun h n _ ↦ h ⟨n, NeZero.pos n⟩, fun h n ↦ h n⟩

instance : CharZero ZHat where
  cast_injective := by
    intro m n h
    have h' := congrArg (fun x ↦ (toZMod (m + n + 1) x).val) h
    simpa only [map_natCast, ZMod.val_natCast_of_lt (Nat.lt_succ_of_le (Nat.le_add_right m n)),
      ZMod.val_natCast_of_lt (Nat.lt_succ_of_le (Nat.le_add_left n m))] using h'

theorem denseRange_natCast : DenseRange (fun n : ℕ ↦ (n : ZHat)) := by
  intro x
  have (k : ℕ) : NeZero k.factorial := ⟨k.factorial_ne_zero⟩
  let s (k : ℕ) := (toZMod k.factorial x).val
  have ht : Tendsto (fun k ↦ (s k : ZHat)) atTop (𝓝 x) := by
    rw [tendsto_iff]
    intro n _
    apply (eventually_ge_atTop n).mono
    intro k hk
    rw [← castHom_toZMod (Nat.dvd_factorial (NeZero.pos n) hk),
      map_natCast, ZMod.natCast_zmod_val]
    exact castHom_toZMod _ _
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun k ↦ ⟨_, rfl⟩)

theorem denseRange_intCast : DenseRange (fun z : ℤ ↦ (z : ZHat)) := by
  apply DenseRange.of_comp (g := fun n : ℕ ↦ (n : ℤ))
  simpa only [Function.comp_def, Int.cast_natCast] using denseRange_natCast

instance : IsAddTorsionFree ZHat where
  nsmul_right_injective := by
    intro n hn x y e
    change n • x = n • y at e
    have : NeZero n := ⟨hn⟩
    apply sub_eq_zero.mp
    apply ext
    intro m _
    rw [map_zero, ← castHom_toZMod (dvd_mul_left m n)]
    generalize h : toZMod (n * m) (x - y) = a
    have hn' : n • a = 0 := by
      rw [← h, ← map_nsmul, smul_sub, e, sub_self, map_zero]
    have hdiv : n * m ∣ n * a.val := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul, hn']
    rw [← ZMod.natCast_zmod_val a, map_natCast, ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_of_mul_dvd_mul_left (NeZero.pos n) hdiv

end

end ZHat
end OAI.NumberTheory.Langlands
