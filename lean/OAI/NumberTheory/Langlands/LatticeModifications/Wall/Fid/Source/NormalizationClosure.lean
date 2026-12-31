module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Source.Spec
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.PeakPayload
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Pier
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sprit.Log
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Source.DeckPass

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Source.Wet
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FirmProof
import OAI.NumberTheory.Langlands.Runway
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosurePlateau
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.Meadow
import OAI.NumberTheory.Langlands.AG.Concrete.MiniEtaleClosure
import OAI.NumberTheory.Langlands.AG.WP.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Dial
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.GaleClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Source.Rows
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureAngle
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.PolishPayload
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ConcreteClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.HeightBaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PierClosure

/-!
# Via an ordinary ambient

Calibration supplement for bare and peak payloads.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Source

open AG Space _root_.CategoryTheory
open scoped AG.Concrete LatticeModifications.Concrete

variable {R : Roster} {S : Shape R} {O : Layer S} {M : Farm O}
  {C : Cadastre S} {D : Setting R} {r : Reading D O} {ν : D.Trace} {z : M.Crop}

theorem ratio {P : Payload R.k} {W : M.Skiff P}
    (h : Calibrated C r ν W z) : OrderRatio z := by
  exact ratios h

private theorem matrixFactor (S : Shape R) :
    MatrixFactor S := by
  intro l hl
  have := R.basisTheorem
  obtain ⟨u,h,f,c⟩ := (compass (S := S)).dial l
  have : u = entryChart S l := by
    apply hom_ext
    intro A x
    funext d
    obtain ⟨⟨b,e,i,j⟩,n⟩ := d
    exact (powMulEquiv (R.Coord A) (R.p ^ (n:ℕ))).injective
      ((f x b e i j n).trans (digits _ _ x b e i j n).symm)
  subst u
  rw [c]
  exact meadow h

private theorem fanFactor (f : Fan S) :
    f.payload.Valid ∧ Factor R.p (𝟙 _) f.γ f.payload.dim f.payload.op := by
  have : S.PeakPayloadAPI := Shape.peakPayloadAPI
  have h := Shape.PeakPayloadAPI.valid f
  have m := f.payload_mold
  exact ⟨h, presented h.pqp m.perfect m.flat (fun _ => m.op_eq)⟩

theorem via_point {W : M.Skiff (Payload.bare R.k)}
    (h : Calibrated C r ν W z) : Via W (𝟙 _) := by
  have := R.basisTheorem
  exact apply (matrixFactor S) bare h

theorem via_peak {f : Fan S} {W : M.Skiff f.payload}
    (h : Calibrated C r ν W z) : Via W f.γ := by
  have := R.basisTheorem
  exact apply (matrixFactor S) (fanFactor f).2 h

theorem components {P : Payload R.k} {W : M.Skiff P} {Q : Space R.k} {g : P.space ⟶ Q}
    (h : Calibrated C r ν W z) (v : Via W g) : Components z := by
  exact row_index h v

variable {l : ℕ} [NeZero l]

theorem pier_point {Y : (Payload.bare R.k).Pier S l} (h : Y.Valid) :
    ViaPier Y (𝟙 _) := by
  exact apply_horizontal (matrixFactor S) bare (PierAPI.bare_valid (R := R)) h

theorem pier_peak {f : Fan S} {Y : f.payload.Pier S l} (h : Y.Valid) :
    ViaPier Y f.γ := by
  exact apply_horizontal (matrixFactor S) (fanFactor f).2 (fanFactor f).1 h

theorem pier_cargo (v : Sprit.Voyage S) {Y : (Sprit.cargo S).Pier S l} (h : Y.Valid) :
    ViaPier Y S.sailProj := by
  have m : (Sprit.cargo S).Mold R.p S.sailProj := Payload.polished_mold R.p v.flat
  exact apply_horizontal (matrixFactor S)
    (presented v.valid.pqp m.perfect m.flat (fun _ => m.op_eq)) v.valid h

theorem via_atlas (S : Shape R) (l : ℕ) [NeZero l] : ViaAtlas S l := by
  exact atlas (matrixFactor S) l

variable [NeZero O.level]

theorem deck_pass {σ : Type} [Fintype σ] {Y : Deck O σ} (hy : Y.Valid)
    {d : ℕ} (hd : d = S.dim + Nat.card σ) : Pass Y d := by
  have := R.basisTheorem
  have := landAPI S
  have : MeadowQP R.toGround := ⟨R.meadow_perfectQP⟩
  have f : Y.Firm d := hy.firm (by rw [Nat.card_eq_fintype_card, Shape.card_rung, hd])
  refine pass f (apply_deck Y (matrixFactor S) (fun u hu => f.raw _ hu.etale) ?_)
  rw [hd, Nat.card_eq_fintype_card, Layer.fdim, dim]
  have := S.overhead_dim O.level
  omega

theorem deck_effective {σ : Type} [Fintype σ] {Y : Deck O σ} (hy : Y.Valid)
    {d : ℕ} (hd : d = S.dim + Nat.card σ) (s : Y.special.gd.Pixel)
    {z : ECy s.space (O.fdim d)} (h : Y.Wet s z) : z.Effective := by
  exact (deck_pass hy hd).wet_effective s h

variable {T : Trait S} {X : Model O T}

theorem model_pass (h : X.Valid) : Pass X.deck S.dim := by
  have := plateauAPI R
  exact deck_pass (PlateauAPI.deck h) (by simp)

theorem constant (h : X.Valid) [IsIso X.map] : Horizontal X := by
  have := R.basisTheorem
  have : Slick R.k := ⟨PerfectQP.bsmooth,etPull_flat⟩
  have : MeadowQP R.toGround := ⟨R.meadow_perfectQP⟩
  have p := model_pass h
  apply horizontal (via_atlas ..) h
  · intro _ u hu; exact hu.comp (ChartedAPI.etale_isIso _)
  intro _ _ e hz
  exact p.flow.unique e (hz.deck_rain p.firm.toValid)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Source
