module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reach.Front
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Depot.API
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.BankAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Factory
public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.API
public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridgeSplit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.SpindleAPI.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI

import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.LinearAmber
import OAI.NumberTheory.Langlands.ULPlan.Complete
import OAI.NumberTheory.Langlands.SeparationScale
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.FlatLinear

/-!
# Alignment attainment engine

From variation stage to attainment via spindle, mirror, vistas, frame.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reach

open ArithmeticIntersections Arith ED Var Spindle Mirror Down
open scoped Ac
set_option autoImplicit false

open ModeAlg
open scoped Analysis.Langlands.Frobenius

section
variable {G : Type} [Group G] [TopologicalSpace G] (p : TimeMode G)
    {a : ℝ} (ha : 1 ≤ a)

private lemma unit (z : TimeGroup G) : piOfTimeMode p ha z ∈ unitary _ :=
  ⟨Mat.ext (p.urep.unitary z).1, unit_piOfTimeMode ..⟩

private lemma projection :
    ∃ π : p.Mat →ₗ[ℝ] (ofTimeMode p ha).Mat, π 1 = 1 ∧
      (∀ z, π (p.ρ z) ∈ unitary _) ∧
      (π ∘ p.S) = gain (piOfTimeMode p ha) := by
  let M := ofTimeMode p ha
  let f : M.Mat →ₗ[ℝ] p.Mat := (Mat.valHom M).toAlgHom.toLinearMap
  have hi : Function.Injective f := Mat.val_injective
  obtain ⟨π,hπ⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have eqn (x) : π (f x) = x := LinearMap.congr_fun hπ x
  have hρ (z) : π (p.ρ z) = piOfTimeMode p ha z := eqn (piOfTimeMode p ha z)
  refine ⟨π,eqn 1,fun z => ?_,?_⟩
  · rw [hρ]
    exact unit ..
  · funext z
    rw [Function.comp_apply, p.S_apply, map_smul, hρ]
    rfl

end

variable [Serre.Available.{0}] [Division]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {R : Arith} [R.Full] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R} {p : TimeMode G}
  {d : ℕ} {a : ℝ} {ha : 1 ≤ a}
variable {I : Type} {U : UFrame I} [U.CI]

variable [BoostAPI] [ClearSplitAPI] [Spec.FrameAPI] [Vistas.PacketAPI] [FrameBridge.API] [NeZero d]

/-- Apply the frame bridge after Depot has issued its packet. -/
private theorem Start.finish (h : Start l m s p d ha)
    {T W : Arith} [Full T] [Trimmed T] {j : Map T W} (w : ALim U (fun _ => R) j)
    {sT : Scalar T} (across : ∀ x, w.pass.unit.mor w.pass.unit (fun _ => s x) = sT x)
    (law : Law U m.D) {v} (out : Issue w sT m v p d) :
    (m.heightRep s false).Attains p d := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,pkt⟩ := out
  obtain ⟨_, inp⟩ := Vistas.PacketAPI.input law
    (FrameBridge.splitsLater h.scope h.setup h.valid w across) pkt
  rw [← Fintype.card_fin d]
  refine FrameBridge.API.attains_ec w h.ec h.many ?_ h.setup h.valid across inp
  intro c hc
  obtain ⟨X,hX⟩ := h.sizes.exists_len c hc.le
  exact ⟨_, R.neutral_ofN X, hX⟩

variable [LimitsAPI] [TorsionData] [Code.Phases] [Depot] [PortAPI]

variable [Space R.G] [SpaceTensor R.G]
variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N] [TensorMeasured N]
  [LengthComplete N] [Space N] [SpaceTensor N]

/-- Apply Depot to a stamped diorama and compatible cabinet. -/
private theorem Start.output (h : Start l m s p d ha) (minted : Mint s)
    {X : Spindle.Clear U R}
    {Λ : Type} [Fintype Λ] [MeasurableSpace Λ] [MeasurableSingletonClass Λ]
    {τ : BaseToll Λ}
    {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [TensorMeasured C]
    [LengthComplete C] [Space C] [SpaceTensor C]
    {J : Type} {V : UFrame J} [V.CI] {x : J → C}
    {D : Diorama (ofTimeMode p ha) Λ x (amber U R X)} (valid : D.Valid V τ)
    (stamped : (D.show τ).Stamped N)
    {k : Cabinet m.D (ofTimeMode p ha) X}
    (cabinet : k.Valid D.s (gain (piOfTimeMode p ha))) :
    (m.heightRep s false).Attains p d := by
  obtain ⟨T,W,j,w,_,_,_,_,_⟩ := LimitsAPI.trim U (fun _ => R)
  let sT : Scalar T := fun x => w.pass.unit.mor w.pass.unit (fun _ => s x)
  have across : ∀ x, w.pass.unit.mor w.pass.unit (fun _ => s x) = sT x := fun _ => rfl
  obtain ⟨_,_,_,_,_,_,_,⟨runner⟩⟩ := BoostAPI.exists_boost h.setup h.valid w across
  let v := h.many.choose 0
  obtain ⟨law,idle,_,house,ok⟩ := PortAPI.realize w h.window v
  apply h.finish w across law (v := v)
  obtain ⟨π,hπ,u,g⟩ := projection p ha
  rw [← g] at cabinet
  exact Depot.issue w minted runner.valid across law idle ok valid stamped π hπ u cabinet h.rate

/-- Combine illustrated stage and spindle outputs. -/
private theorem Start.marks (h : Start l m s p d ha) (minted : Mint s)
    {S : Stage (ofTimeMode p ha) N (Raw U R)}
    (pos : Illustrated S)
    (printer : Printing m.D (gain (piOfTimeMode p ha)) S) :
    (m.heightRep s false).Attains p d := by
  obtain ⟨Λ,_,τ,J,V,_,x,r,cloud,marks⟩ := pos
  let : MeasurableSpace Λ := ⊤
  have : MeasurableSingletonClass Λ := ⟨fun _ => trivial⟩
  obtain ⟨I',U',_,X,f,D,k,linear,ready,valid,cabinet,cf,lf⟩ := printer.make τ V r cloud
  exact h.output minted valid (marks f _ linear ready cf.symm lf.symm rfl) cabinet

variable [BankAPI] [Factory] [SpindleAPI]

public theorem engine : Engine := by
  constructor
  intro G _ _ _ _ _ R _ P L t l m s p d _ a ha h
  obtain ⟨_,_,_,_,minted,lin⟩ := mint h.valid
  obtain ⟨I,U,_,J,V,_,b,r,H,bench,⟨pr,hpr⟩,valid,ready⟩ := h.stage
  obtain ⟨T,W,j,w,_,_,_,_,_⟩ := LimitsAPI.trim V (fun _ => R)
  have prog : Program j m.D r H (piOfTimeMode p ha) :=
    ⟨⟨h.many.choose 0⟩, ⟨w⟩, h.window, unit p ha, continuous_piOfTimeMode .., bench, ready⟩
  have printer := SpindleAPI.print prog valid (fun U _ => flatHub_linear U V R.G)

  have sep : Separating (Spindle.Clear U R) := by
    obtain ⟨_,ok⟩ := h.sep
    have := ok.complete
    exact ok.separating.map (U.rankedDiag_scales R.N)
  have := h.sizes
  obtain ⟨_,deep⟩ := BankAPI.exists U R.N
  have amp : Linear b.amp.toAF := by
    rw [hpr]
    exact linear_ranked pr _
  have outer : Linear r.stage.amp.toAF := amp.seq (linear_amber V lin)
  exact h.marks minted (Factory.illustrate sep outer deep valid printer.bloom) printer

end OAI.NumberTheory.Langlands.FundamentalCurve.Reach
