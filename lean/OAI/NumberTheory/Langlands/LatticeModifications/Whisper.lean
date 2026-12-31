module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.Return
public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Field
import OAI.NumberTheory.Langlands.LatticeModifications.Minimum
import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Zero
import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Pair.Gauge
import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Pair.Iterate
import OAI.NumberTheory.Langlands.LatticeModifications.TrajResidue

/-!
# Silence on a fixed bank

At sufficiently divisible iterate, compare a bank with
its residue-field version at small depth. This gives
a facsimile with twist return-matrix over the residue field,
integral (also inverse). Hence the Hasse pair has coincident
lattices, the signature is terminal, and this comparison gets
a receipt with no fee.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open ArithmeticGeometry.Langlands
open AG Hasse Shelf BankSpec _root_.OAI.NumberTheory.Langlands.Witt FieldSetup FieldSetup.Coil Filter _root_.Topology Matrix

private lemma margin {p : ℕ} [Fact p.Prime] {b D n} {A : Type}
    [CommRing A] [ZeroCast A p] [PerfectRing A p]
    {x : Pair p D n A} (h : x.N = x.M) (hb : 2 ≤ b) :
    x.Margin b := by
  constructor
  · omega
  · rw [h]; simpa using shrinkBy_anti x.M (show 1-(b:ℤ) ≤ 0 by omega)
  · rw [h]; exact shrinkBy_anti x.M (by omega)

variable {p : Nat.Primes}
local notation "K" => Tilt p (Cp p)
local notation "k" => resField K

local notation "R" => Frame.red p K
local notation "L" => Laurent.map (p := p.val) (CpUnram.resLift p.val)

private lemma nearResidue {ι : Type} [Fintype ι] [DecidableEq ι] {x y : Fr p ι}
    (h : GeneralLinearGroup.map R x = GeneralLinearGroup.map R y) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Fr.SubAt t x y := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => (eventually_isInt_iff _).mpr ?_
  change ((GeneralLinearGroup.map R (y⁻¹ * x)).val i j).Fil 0
  rw [map_mul,map_inv,h,inv_mul_cancel]
  simp [Matrix.one_apply]
  split <;> simp

variable {s : BankSpec}

private lemma receiveResidue [Finite s.Lane] [Finite s.Wire] (x : s.Bank (FrameC p)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      Matches t x (s.includeFrame (s.map L (s.map R x))) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  have h : GeneralLinearGroup.map R ((s.includeFrame (s.map L (s.map R x))) i j) =
      GeneralLinearGroup.map R (x i j) := by
    ext i' j'
    let z := ((s.map R x) i j).val i' j'
    change R (Frame.of (L z)) = z
    rw [Frame.red_of, ← RingHom.comp_apply, ← Laurent.map_comp,
      show (unitBall.residue K).comp (CpUnram.resLift p) = RingHom.id _ from
        RingHom.ext (CpUnram.residue_resLift p), Laurent.map_id]
    rfl
  exact eventually_and.mpr ⟨nearResidue h.symm, nearResidue h⟩


private lemma fax (x : s.Bank (FrameC p))
    (y : s.Bank (Laurent p k)) {t} (h : Matches t x (s.includeFrame (s.map L y))) (D : ℕ) :
    Facsimile D t x (s.includeFrame (s.map L (y⁻¹ * s.spool 1 D y))) := by
  refine ⟨_,h,fun i j => ?_⟩
  change Fr.Twin _ ((s.includeFrame (s.map L y) *
    s.includeFrame (s.map L (y⁻¹ * s.spool 1 D y))) i j) _
  rw [← map_mul, ← map_mul,mul_inv_cancel_left, s.map_spool, ← twistDown_include,
    twistDown_apply,one_pow]
  exact .refl _


private lemma freePair {b D n} (hb : 2 ≤ b)
    (r : s.shelf (Fin n)) (Z : s.Bank (Laurent p k))
    (h : ∀ i, (Z i).Bounded 0) :
    ∃ sig : Sig b n, sig.Terminal ∧
      let w := r.pair D (s.map L Z)
      w.Margin b ∧ ∃ z : w.Price sig (fun x => -Real.log ‖x‖), z.budget.normal = 0 := by
  have hN := r.N_pair D h
  have m := margin hN hb
  refine ⟨_,m.actualHasSig.terminal hN,?_⟩
  have e : r.pair D (s.map L Z) = (r.pair D Z).map (CpUnram.resLift _) := (r.map_pair ..).symm
  rw [e]
  refine ⟨m.map _, Pair.HasSig.free ?_ (by simp)⟩
  obtain ⟨g,hg⟩ := m.actualHasSig
  exact ⟨g.map _,hg.mapped _⟩

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

set_option backward.isDefEq.respectTransparency.types false in
lemma FieldSetup.silence {v} (x : S.Bank v (FrameC p)) :
    ∀ᶠ D in atMultiple, ∀ b, 2 ≤ b → ∃ sig : S.Call b v, sig.Terminal ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), S.Receipt D t x sig 0 := by
  let s := S.spec v
  have : Finite s.Lane := by infer_instance
  have : Finite s.Wire := by infer_instance
  let y := s.map R x
  filter_upwards [eventually_all.mpr fun i => Gauge.eventually_rel (σ := 1)
    (CpUnram.periodic _) (y i)] with D h
  intro b hb
  obtain ⟨sig,term,c⟩ := freePair (D := D) hb (S.rack v).numbered
    (y⁻¹ * s.spool 1 D y) h
  refine ⟨sig,term,?_⟩
  filter_upwards [receiveResidue (s := s) x] with t h
  exact ⟨_,fax x y h D,c⟩

end OAI.NumberTheory.Langlands.LatticeModifications

