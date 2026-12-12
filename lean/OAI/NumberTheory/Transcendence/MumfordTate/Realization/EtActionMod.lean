module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.AdicTrans
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtAction
public import OAI.NumberTheory.Transcendence.Lefschetz.HBAdelicOp

/-!
# Existence and reduction of the integral adelic representation
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry Matrix Module

namespace OAI.NumberTheory.Transcendence.Cell
open MumfordTate Deep Arith.Local

variable [ArtinKit] {k : Type} [Field k] (X : Cell (SchFT k))
variable {s t : k →+* ℂ} {K : IntermediateField ℚ ℂ}
  (hs : LandsIn s qbar) (ht : LandsIn t qbar) (hK : LandsIn s K)
  {σ : GQ} (h : ∀ a, σ (hs.lift a) = ht.lift a) (i : ℤ)

include h in
/-- The compatible mod and adic operators induced by Galois transport. -/
def adelicOpTrans : AdelicOp X (Sp.pt s) i X (Sp.pt t) i where
  mod m _ := X.modTrans s t σ m i
  zp p := X.zpTrans s t σ p i
  qp p := X.qpTrans s t σ p i
  coeff_mod _ _ := (X.modTrans_coeffB hs ht h ..).symm
  coeff_zp p n x := (X.modTrans_castB hs ht h p i n x).symm
  cast_zp p x := (X.qpTrans_castB hs ht h p i x).symm

include h in
lemma exists_modTrans_lift (m : ℕ) [NeZero m] (x : X.HB (Sp.pt s) ℤ i) :
    ∃ y, X.castB (Sp.pt t) i ℤ (ZMod m) y =
      X.modTrans s t σ m i (X.castB (Sp.pt s) i ℤ (ZMod m) x) :=
  (X.adelicOpTrans hs ht h i).exists_lift m x

omit [ArtinKit] in
include hK in
private lemma fixed_lift (σ : GK K) (a : k) : σ.val (hs.lift a) = hs.lift a :=
  DFunLike.congr_fun (hs.gal σ hK) _

variable {i} {n : Type} [DecidableEq n] [Fintype n]
  {b : Basis n ℚ (X.HB (Sp.pt s) ℚ i)}

include hs hK

private lemma mul_et (p : ℕ) [Fact p.Prime] (σ τ : GK K) :
    X.etTrans p (σ * τ).val b b =
      X.etTrans p σ.val b b * X.etTrans p τ.val b b :=
  X.etTrans_mul p hs hs hs (fixed_lift hs hK τ) (fixed_lift hs hK σ) b b b

section
variable [EtCellContinuous.{0}]

private lemma exists_realizesEt (hb : X.IntegralBasis (Sp.pt s) i b) :
    ∃ ρ, X.RealizesEt K b ρ := by
  let G := fun σ : GK K => X.adelicOpTrans hs hs (fixed_lift hs hK σ) i
  choose A ha using fun σ => (G σ).exists_mat hb hb
  refine exists_realize_of_matrix
    (fun z : Nat.Primes × GK K =>
      GeneralLinearGroup.map (stdEmb z.1) (X.etTrans z.1 z.2.val b b))
    (fun p σ τ => by rw [X.mul_et hs hK, map_mul]) A
    (AdelicOp.continuous_mat hb hb G (fun m _ => X.isLocallyConstant_modTrans hs m i hK) A ha)
    (fun p σ => ?_)
  exact congrArg (Matrix.map · (stdEmb p)) ((ha σ p).trans
    (X.etTrans_eq_toMatrix hs hs (fixed_lift hs hK σ) p i b b).symm)

private lemma continuous_et (p : ℕ) [hp : Fact p.Prime] :
    Continuous (fun σ : GK K => X.etTrans p σ.val b b) := by
  let ρ : GK K →* GL n ℚ_[p] :=
    { toFun := fun σ => X.etTrans p σ.val b b
      map_mul' := X.mul_et hs hK p
      map_one' := X.etTrans_one p hs b }
  let G := fun σ : GK K => X.adelicOpTrans hs hs (fixed_lift hs hK σ) i
  let bp := X.castBasis _ i ℚ ℚ_[p] b
  have hc : Continuous (fun σ => (ρ σ).val) :=
    (AdelicOp.continuous_qp G (fun m _ => X.isLocallyConstant_modTrans hs m i hK)
      ⟨p,hp.out⟩ bp bp).congr
      (fun σ => (X.etTrans_eq_toMatrix hs hs (fixed_lift hs hK σ) p i b b).symm)
  exact Units.continuous_iff.mpr ⟨hc,
    (hc.comp continuous_inv).congr fun σ => congrArg Units.val (map_inv ρ σ)⟩

omit hs hK in
theorem EtActionFacts.assemblyStep : EtActionFacts where
  continuous_etTrans := by
    intros; apply continuous_et <;> assumption
  exists_realizesEt := by
    intro _ _ X _ _ hs hK _ _ _ _ _ hb
    exact X.exists_realizesEt hs hK hb

end

variable [EtActionFacts]

lemma etAction_mod_entry (hb : X.IntegralBasis (Sp.pt s) i b)
    (σ : GK K) (m : ℕ) [NeZero m] {x y}
    (he : X.castB (Sp.pt s) i ℤ (ZMod m) y =
      X.modTrans s s σ.val m i (X.castB (Sp.pt s) i ℤ (ZMod m) x))
    {j : n} (hx : hb.coords x = Pi.single j 1) (l : n) :
    ZHat.mod m ((X.etAction K b σ).val l j) = (hb.coords y l : ZMod m) :=
  (X.adelicOpTrans hs hs (fixed_lift hs hK σ) i).mod_entry hb hb
    (fun p => (congrArg Units.val (X.proj_etAction hs hK hb p σ)).trans
      (X.etTrans_eq_toMatrix hs hs (fixed_lift hs hK σ) p i b b))
    he hx l

end OAI.NumberTheory.Transcendence.Cell
