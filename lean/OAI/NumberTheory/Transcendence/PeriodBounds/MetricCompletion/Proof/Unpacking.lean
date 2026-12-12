module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.Proof.Refolding
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.TwoSwap
import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.PermutationIdentities

/-!
# Unpacking and filling

Rest of Fold for Records. For pack/run cf. also the stamp work
of Current.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput.Record

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Reel
open scoped Alphabet
open Topology

variable [OperatorBounds] [Stabilize.{1,1}] [Digit] (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)] [NegligiblePermutation]
variable [∀ A, WSpace (Dome F.C F.Bin A)] [PreservesInterpolation (Dome F.C F.Bin)]
variable {F} (r : F.Record)
variable {X Y : Type}

section
variable [Alphabet X] [Alphabet Y]

/-- Present a quadruple fully unzipped. -/
def quad {A B : Type} [Alphabet A] [Alphabet B] (x : r.A ((X × Y) × A × B)) :
    F.room ((F.old X ◇ F.old Y) ◇ F.old A ◇ F.old B) :=
  run (invG (F.oldZip X Y) ⨷ invG (F.oldZip A B)) (r.pair x)

lemma quad_cross {A B : Type} [Alphabet A] [Alphabet B] (x : r.A ((X × Y) × A × B)) :
    r.quad (run (Equiv.prodProdProdComm ..) x) = run weaveG (r.quad x) := by
  simp only [quad, pair, r.embed_run, ← run_seq]
  apply congrArg (fun g => run g (r.embed x))
  sea_gate (n, j)
  intros; rfl

lemma quad_pack {A B : Type} [Alphabet A] [Alphabet B] (x : r.A (X × Y)) (y : r.A (A × B)) :
    r.quad (x ⊠ y) = r.pair x ⊠ r.pair y := by
  rw [quad, r.pair_pack, run_par]
  rfl

lemma pair_fan (n : ℕ) (x : r.A ((X × Y) × (X × Y))) :
    r.pair (r.fan n x) = emit (Nat.zero_le n) (r.quad x) := by
  rw [pair, r.embed_fan, quad]
  symm
  apply emit_run
  exact fun i _ => (F.umber.strict_zip X Y i).inv

lemma pair_run_square (e : X ≃ Y) (x : r.A (X × X)) :
    r.pair (run (e.prodCongr e) x) =
      run (F.oldMap e ⨷ F.oldMap e) (r.pair x) := by
  simp only [pair, r.embed_run, ← run_seq]
  apply congrArg (fun g => run g (r.embed x))
  sea_gate (n, j)
  intros; rfl

end

lemma fan_fan {m n : ℕ} (h : m ≤ n) (x : r.A ((X × X) × X × X)) :
    r.fan m (r.fan n x) =
      r.fan (n+1) (r.fan m (run (Equiv.prodProdProdComm ..) x)) := by
  have := r.A.alphabet (r.fan m (r.fan n x))
  apply r.embed_injective
  rw [r.embed_fan, r.pair_fan, r.embed_fan, r.pair_fan, r.quad_cross]
  exact emit_emit (F.born X m) h _

variable (n : ℕ)

lemma fan_pack (x : r.A (X × X)) (y : r.A (Y × Y)) :
    r.fan n (run (Equiv.prodProdProdComm ..) (x ⊠ y)) = r.fan n x ⊠ r.fan n y := by
  have := (Arena.alphabets x).1
  have := (Arena.alphabets y).1
  apply r.isometry_pair.injective
  rw [r.pair_fan, r.quad_cross, r.quad_pack, r.pair_pack, r.embed_fan, r.embed_fan]
  exact emit_pack ..

lemma fan_run (e : X ≃ Y) (x : r.A (X × X)) :
    r.fan n (run (e.prodCongr e) x) = run e (r.fan n x) := by
  have := (Arena.alphabets x).1
  have := r.A.alphabet (run e (r.fan n x))
  apply r.embed_injective
  rw [r.embed_fan, r.pair_run_square, r.embed_run, r.embed_fan]
  exact emit_run _ _ _ (fun i _ => F.umber.strict_map e i) _

open Arena

-- Test both caps through shear with identity
lemma fan_fix [AddCommGroup X] (x y : r.A (X × X)) :
    run (shear id) (r.fan n x ⊠ r.fan n y) = r.fan n x ⊠ r.fan n y ↔
      run (shear id) (x ⊠ y) = x ⊠ y := by
  let e : ((X × X) × (X × X)) ⇝ ((X × X) × (X × X)) := Equiv.prodProdProdComm X X X X
  let g := shear (@id X)
  have h : e ⨟ g.prodCongr g = shear (@id (X × X)) ⨟ e := by apply Equiv.ext; intro; rfl
  rw [← r.fan_pack, ← r.fan_run, Equiv.apply_eq_iff_eq, ← run_seq, h, run_seq,
    (isometry_run e).injective.eq_iff]

variable [ControlLaw]

lemma lower_fan (x : r.A (X × X)) (l : ℝ) :
    Lower l (r.fan n x) ↔ Lower l x := by
  have := (Arena.alphabets x).1
  let := groupFor X
  rw [lower_iff, lower_iff, ← r.fan_anchor X n, r.fan_fix]

lemma upper_fan [AddCommGroup X] (x : r.A (X × X)) (u : ℝ) :
    Upper u (r.fan n x) ↔ Upper u x := by
  have := (Arena.alphabets x).1
  rw [upper_iff, upper_iff, ← r.fan_anchor X n, r.fan_fix]

variable [TwoSwap]

@[implicit_reducible]
def folding (h : Saturated r.A.S) : r.A.Fold where
  toSaturated := h
  refold := r.fan
  split_swap {X Y} x e he := by
    have ee : e = crossG (A := X) (B := Y) (C := X) (D := Y) := by
      apply Equiv.ext
      intro p
      exact he p.1.1 p.1.2 p.2.1 p.2.2
    rw [ee]
    obtain ⟨a,b⟩ := Arena.alphabets x
    exact TwoSwap.split (X := r.A.S) (A := X) (B := Y) x
  dist_refold := r.dist_fan
  wMap_refold := r.wMap_fan
  wMap_refold_symm := r.wMap_fan_symm
  refold_refold := r.fan_fan
  refold_run e n := r.fan_run n e
  refold_pack := r.fan_pack
  tendsto_refold := r.tendsto_fan
  refold_anchor X _ n := r.fan_anchor X n
  refold_read f j _ _ := r.fan_read j f _
  length_refold := r.length_fan
  lower_refold n x := r.lower_fan n x
  upper_refold n x := r.upper_fan n x

def completeRegistry (h : Saturated r.A.S) : F.Registry where
  toRecord := r
  flare := r.flare_ready
  fold := r.folding h
  embed_refold n x := r.embed_fan n x

end OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput.Record
