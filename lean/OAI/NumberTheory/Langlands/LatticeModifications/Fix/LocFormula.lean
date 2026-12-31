module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fixed
public import OAI.NumberTheory.Langlands.LatticeModifications.Matrix
public import OAI.NumberTheory.Langlands.AG.Expansion

/-! # Interface: fixed-point matrix formulas -/

@[expose] public section

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space


variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {u v w : List (Step n E)}

open Step

variable [Finite E]
  [BM (Space k)] [Biv (Space k)]

variable {K : Type 1} [Field K]

namespace Fix

variable [ChainOrientation p k n E] [CorrMatrix p k n E]

/-- Formulas computing the correspondence matrix over a field extension
`K` of the rational function field, admitting an injection from `A(torus)`
(e.g. the fraction field thereof). -/
structure LocFormula (φ : A (torus p k n E) →+* K) (ι : Frac n E ℚ →+* K) : Prop where
  /-- Extension of coefficients is faithful. -/
  inj : Function.Injective φ
  /-- Restriction of operations to the torus is injective. -/
  detect {X Y : Space k} {f : X ⟶ latSpace p k n E}
    {u : Y ⟶ X} {g : Y ⟶ torus p k n E} (rf : BRep f)
    (P : IsPullback u g f (input p k n E)) :
    Function.Injective (Op.baseₗ P)
  support {u v : List (Step n E)} {α : Corr p k u v} {m : ℤ} (ha : α.HasDegree m)
    (a : Idxs u) (b : Idxs v) (hne : a.wt ≠ b.wt) :
    Corr.loc α b a = 0
  /-- Formula by expansion on the split family; flexible indexing. -/
  by_expansion {u v : List (Step n E)} {α : Corr p k u v} {m : ℤ} (ha : α.HasDegree m)
    {Y : Space k} {h : Y ⟶ pair p k u v} {g : Y ⟶ torus p k n E}
    {P : IsPullback h g (pair.fst .. ≫ chain.src ..) (input p k n E)}
    {I : Type} [Fintype I] {s : I → (torus p k n E ⟶ Y)} {e : ∀ i, s i ≫ g = 𝟙 _} {c : I → K}
    (hex : Op.Expansion φ ((Corr.rel α).base P) s e c)
    (x : I → Idxs u) (y : I → Idxs v)
    (hx : ∀ i, s i ≫ h ≫ pair.fst .. = fixedChain p k (x i))
    (hy : ∀ i, s i ≫ h ≫ pair.snd .. = fixedChain p k (y i))
    (a : Idxs u) (b : Idxs v) :
    ι (Corr.loc α b a) =
      ι (total (z ℚ) b) * ∑ i, if x i = a ∧ y i = b then c i else 0
  /-- Action on cohomology (from target to source). -/
  trace {u v : List (Step n E)} {α : Corr p k u v} {m : ℤ}
    (ha : α.HasDegree m) (a : Idxs u) (r : A (pair p k u v))
    (ρ : Idxs v → K)
    (hr : ∀ (b : Idxs v) (s : torus p k n E ⟶ pair p k u v),
      s ≫ pair.fst .. = fixedChain p k a → s ≫ pair.snd .. = fixedChain p k b →
      φ (A.pull s r) = ρ b) :
    φ (A.pull (fixedChain p k a)
      ((α.thenAs r (Category.id_comp _)).post _ (Category.comp_id _))) =
      ι (total (z ℚ) a) * ∑ b, ι (Corr.loc α b a) / ι (total (z ℚ) b) * ρ b

namespace LocFormula

variable {φ : A (torus p k n E) →+* K} {ι : Frac n E ℚ →+* K}
  (H : LocFormula φ ι)
include H

lemma pull_injective :
    Function.Injective (A.pull (input p k n E)) :=
  H.detect (.id _) (.id_vert _)

variable [PairProper p k n E]

lemma trace_one {α : Corr p k u v} {m : ℤ} (ha : α.HasDegree m) (a : Idxs u) :
    φ (A.pull (fixedChain p k a) (α.post _ (Category.comp_id _))) =
      ι (total (z ℚ) a) * ∑ b, ι (Corr.loc α b a) / ι (total (z ℚ) b) := by
  have h := H.trace ha a 1 (fun _ => 1) (by intros; simp)
  simpa only [A.one_def, Op.thenAs_unit _ (pair.fst_proper ..).rep, mul_one] using h

lemma loc_nil {α : Corr p k u []} {m : ℤ} (ha : α.HasDegree m) (a : Idxs u)
    (b : Idxs ([] : List (Step n E))) :
    ι (Corr.loc α b a) =
      φ (A.pull (fixedChain p k a) (α.post _ (Category.comp_id _))) /
        ι (total (z ℚ) a) := by
  rw [H.trace_one ha, Fintype.sum_eq_single b]
  · rw [total_nil, map_one, div_one, mul_comm (ι (total _ _)), mul_div_cancel_right₀]
    exact (map_ne_zero _).mpr (total_ne_zero (z_injective _) _)
  · exact fun _ h => (h (funext fun i => Fin.elim0 i)).elim

variable [ChainOrientationLaws p k n E] [ProperCancel (Space k)]

lemma loc_ofOp {X : Space k} {f : X ⟶ latSpace p k n E}
    {α : Op f} {m : ℤ} (ha : α.HasDegree m)
    {i : X ⟶ pair p k u v} (pi : BProper i)
    (hi : i ≫ pair.fst .. ≫ chain.src .. = f)
    {Y : Space k} {h : Y ⟶ X} {g : Y ⟶ torus p k n E}
    {P : IsPullback h g f (input p k n E)}
    {I : Type} [Fintype I] {s : I → (torus p k n E ⟶ Y)} {e : ∀ j, s j ≫ g = 𝟙 _} {c : I → K}
    (hex : Op.Expansion φ (α.base P) s e c)
    (x : I → Idxs u) (y : I → Idxs v)
    (hx : ∀ j, s j ≫ h ≫ i ≫ pair.fst .. = fixedChain p k (x j))
    (hy : ∀ j, s j ≫ h ≫ i ≫ pair.snd .. = fixedChain p k (y j))
    (a : Idxs u) (b : Idxs v) :
    ι (Corr.loc (Corr.ofOp i hi α) b a) =
      ι (total (z ℚ) b) * ∑ j, if x j = a ∧ y j = b then c j else 0 := by
  subst hi
  obtain ⟨W, w, t, Q⟩ := obtain_pb (pair.fst p k u v ≫ chain.src ..) (input p k n E)
  obtain ⟨j, R, ej⟩ := split_pb P Q
  have ee : ∀ r, (s r ≫ j) ≫ t = 𝟙 _ := by intro r; rw [Category.assoc, ej, e]
  refine H.by_expansion (Corr.ofOp_degree i rfl ha) (P := Q) (e := ee) ?_ x y ?_ ?_ _ _
  · have rf := (pair.fst_proper p k u v).rep.comp (chain.src_proper p k u).rep
    rw [Corr.rel_ofOp, Op.post_base _ pi rf Q R ej P]
    exact hex.post (pi.base R) (rf.base Q) ej
  · intro r
    rw [Category.assoc, ← Category.assoc j, ← R.w, Category.assoc, hx]
  · intro r
    rw [Category.assoc, ← Category.assoc j, ← R.w, Category.assoc, hy]

end LocFormula
end Fix
end OAI.NumberTheory.Langlands.LatticeModifications
