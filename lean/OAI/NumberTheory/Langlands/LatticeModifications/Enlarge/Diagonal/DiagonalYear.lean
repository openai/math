module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Extension.Boost
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Diagonal.DiagonalRaw
public import OAI.NumberTheory.Langlands.Active.Rote
import OAI.NumberTheory.Langlands.Stock.Step.RoteStep

/-!
# Enlargement by a step at a starlight

Here is the annual component for larger coefficients of one particular
kind: take a step and embed by the diagonal, on both passive and active
categories.

The Extension is `enlarge R`, resulting Boost `(enlarge R).boost`. We give
credentials for the Extension and specialize the entry dictionary for
that Boost directly on the starlight's Bench.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Diagonal
open Pair.Illum
open scoped Ac

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]

section
variable {N : Ac} [Tensor N] [Abel N] [Measured N]
  {M : Ac} [Tensor M] [Abel M] [Measured M] [TensorMeasured M]
  {S : Store} {W : Stock M S} [W.Sound] {h : W.F.Scales 1}
  (R : Stock.Step U (fun _ => W) (fun _ => h))
  (r : TFun N M)

local notation "Δ" => U.rankedDiagT M

theorem rote (hr : W.A.Rote r) : (enlarge R).V.A.Rote r := by
  intro X n g
  have eqn (q : Law.Fmt N (Fin n)) :
      (enlarge R).V.A.trial r g q =
      R.stock.A.trial (r.seq Δ) (x := Δ X) (y := Δ X) g q := by
    unfold Active.trial
    apply Finset.sum_congr rfl
    intro i _
    change _ = _ ≫ₐ R.stock.F.map (Δ X ◁ₐ
      (U.ranked _).map (Δ (r q.src)) (Δ (r q.tgt)) (fun _ => r.map (q.arr i)))
    rw [wr, ← (U.ranked _).map_whiskerLeft, R.map]
    rfl
  simp only [eqn]
  exact R.rote r (fun _ => hr) (x := Δ X) n g

end

variable {f : Starlight} (R : Stock.Step U (fun _ => f.W) (fun _ => f.scale))

/-- Consolidated annual credentials. -/
theorem annual :
    (enlarge R).V.Sound ∧
    (∀ r s, (enlarge R).Marked r s) ∧
    (f.T.Bank f.regionSeed → (enlarge R).T.Bank ((enlarge R).seed f.regionSeed)) ∧
    (∀ {N : Ac} [Tensor N] [Abel N] [Measured N] (r : TFun N f.H),
      f.W.A.Rote r → (enlarge R).V.A.Rote r) :=
  ⟨sound R, marked R, bank R, fun r => rote R r⟩

/-! ### Dictionary on the Bench -/

local notation "b" => Extension.boost (enlarge R)

variable {X Y : f.B.N}

/-- A family of integral arrows gives an enlarged arrow. -/
abbrev family (g : I → f.B.Arr X Y) :
    Mor ((b).eval X) ((b).eval Y) :=
  entry R (X := f.t.contract X) (Y := f.t.contract Y) g

theorem family_const (g : f.B.Arr X Y) :
    family R (fun _ => g) = (b).map g := rfl

theorem family_wr (g : I → f.B.Arr X Y) (Z : f.B.N) :
    (b).active.wr (family R g) Z = family R (fun i => f.B.A.wr (g i) Z) :=
  letI := f.t.qLinear_expansion
  letI := f.tight.sound_contract
  boost_wr R f.t.contract f.tight.prepared_contract g Z

theorem family_wl (Z : f.B.N) (g : I → f.B.Arr X Y) :
    (b).active.wl Z (family R g) = family R (fun i => f.B.A.wl Z (g i)) :=
  letI := f.t.qLinear_expansion
  letI := f.tight.sound_contract
  boost_wl R f.t.contract f.tight.prepared_contract Z g

theorem covers_iff_family {r s : f.T.Region} (hr : f.T.Bank r) (a : Mor ((b).eval X) ((b).eval Y)) :
    (b).covers r s a ↔
      ∃ g : I → f.B.Arr X Y, (∀ i, f.B.s.Supports r (g i)) ∧ family R g = a :=
  letI := f.t.qLinear_expansion
  letI := f.tight.sound_contract
  covers_iff R f.t.contract f.tight.prepared_contract hr a

/-- Bench wires still suffice to name representative auxiliaries:
every step wire is actively isomorphic to an old Bench wire,
even on a specified old bank (image in the step). -/
theorem auxiliaries {r : f.T.Region} (hr : f.T.Bank r) (Z : (U.ranked (fun _ => f.H)).cat) :
    ∃ X : f.B.N, f.B.rank X = len _ Z ∧
      ∃ e : IsoA (R.stock.F (U.rankedDiagT f.H (f.t.contract X))) (R.stock.F Z),
        R.stock.stored.Supports ((enlarge R).seed r) e.hom := by
  obtain ⟨X, h⟩ := f.B.has_rank _ ((len _).nonneg Z)
  have l :
      len _ (R.stock.F (U.rankedDiagT f.H (f.t.contract X))) = len _ (R.stock.F Z) := by
    rw [R.scales.len_eq Z, R.stock.len_eq]
    exact ((mount R).e.asSpec.rank_eq (f.t.contract X)).symm.trans h
  obtain ⟨e⟩ := Stock.Sound.rich (W := R.stock) l
  exact ⟨X, h, R.stock.stored.exists_iso (bank R hr) e⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Diagonal
