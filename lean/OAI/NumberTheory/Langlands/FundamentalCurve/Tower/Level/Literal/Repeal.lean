module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Recorded
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Tempo
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Tuned
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Echo
import OAI.NumberTheory.Langlands.HeckeLFunctions.Orders.Law

/-!
# Repeating to bound transverse cost
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal

open ArithmeticIntersections ED Pairing HeckeLFunctions Arith Spool
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [Division] [Algebra K0 B.k]
variable {L : T.Level} {X : L.Spool}
variable {d : Type} [Fintype d]

attribute [local instance low] InnerProductSpace.complexToReal

variable [SecondCountableTopology T.K]
variable {P : Permission L.ground.Z} {s : ListOn P} {w : B.pool.Word}
variable {a : Instrument P.n d X} (R : Roll a w) (f : Script (d → ℚ))
variable {r : Framed.Route d a.C} {z : a.C} {D : Dial}
variable {x y : sheet L P.n w} {b : ℝ}

abbrev Spots (s : ListOn P) := {p : Poses L P.n // Permission.Safe s p}

variable [L.CoreScores] [L.Running] [L.TransversePrices] [(meter L).Regular]

lemma chamber (h : Quiet s (R.sound f r) x y b) :
    Chamber X.meter (X.fee L.transverse) (fun i : Spots s => ratio i.val)
      (fun i => R.read i.val) (Trop.map R.ink (f.song a.frame r)) x y b := by
  have e := echo_placed R.tag
  have := L.carries_transverseFee
  apply chamber_of_post e.embeds e.perp
  intro σ
  let p (n) := (σ n).val
  have eq : (sequence (fun i => ratio i.val) (fun i => R.read i.val) σ).post (echoMap R.tag)
      = (sequence ratio view p).comp (sheet L P.n w).val := by
    refine Reading.ext rfl ?_
    funext n
    exact AlgHom.ext fun t => (echoMap_eq _ _).trans (R.view_eq _ _).symm
  rw [eq]
  apply Hushed.comp
  rw [← Trop.map_comp]
  exact h p (fun n => (σ n).property)

omit [L.CoreScores] [L.Running] [L.TransversePrices] [(meter L).Regular] in
lemma low_of {p : Poses L P.n} {C : Type} [CommRing C] [Algebra B.k C]
    (e : a.C →ₐ[B.k] C) (ρ : C →ₐ[B.k] X.End) (hρ : ∀ x, ρ (e x) = a.act p x)
    {u : Cˣ}
    (h : Under (X := X.h) L.transverse (mapRoute e r) f u ρ
      (a.atPose p).gauge.lat b (ratio p)) :
    Low a r p f (Units.map ρ.toMonoidHom u) b := by
  intro m _
  specialize h m
  rw [Script.jump_mapRoute, Units.val_mul, map_mul, Units.coe_map] at h
  rw [applied, ← hρ, ← map_pow]
  exact h

variable [Division.Laws] [HaveDiffuse] [Uncountable B.k] {ℓ : L.H.TorsionLength}
variable (g : ℓ.FullTariff) (tiles : L.hScalar.TileLaw L.scalarHom)
include g tiles

lemma lowEither (h : Quiet s (R.sound f r) x y b)
    (good : a.Good) (pivot : D.rel a.frame z r) :
    ∃ m : ℕ, 0 < m ∧ LowEither a r R s (f.repeats m) (x ^ m) (y ^ m) (m * b) := by
  obtain ⟨C,_,_,e,ρ,u,v,hρ,hu,hv,ok,bound⟩ := chamber R f h
  let j := e.comp R.ink
  have ev (i : Spots s) (x) : ρ i (j x) = a.act i.val x :=
    (hρ i _).trans (R.ink_eq _ _)
  have ht (i : Spots s) :
      (a.frame.map j).Tile X.h (ρ i) (a.atPose i.val).gauge.lat := by
    refine tiles (good.horizontal i.val) (good.based i.val) ?_
      ((ok (fun _ => i)).rat 0)
    intro _ _ q
    dsimp only
    rw [Framed.eval_map, ev]
    exact good.reads i.val q
  obtain ⟨M,hM⟩ := good.bounded
  obtain ⟨m,hm,lo⟩ := there_back L.transverse_tariff g f (u/v)
    (fun i : Spots s => ratio i.val) ρ (pivot.map j) good.pos ht
    ⟨M,fun i => hM i.val⟩ ok
    (ε := b) (fun σ => by
      rw [Script.song_map, show j = e.comp R.ink from rfl, Trop.map_comp]
      exact bound σ)
  refine ⟨m,hm,fun p hp => ?_⟩
  let i : Spots s := ⟨p,hp⟩
  let a' := Units.map (ρ i).toMonoidHom
  obtain ⟨lo₁,lo₂⟩ := lo i
  rw [div_pow] at lo₁ lo₂
  rw [inv_div] at lo₂
  refine ⟨a' (u ^ m),a' (v ^ m),?_,?_,?_,?_⟩
  · change ρ i _ = _
    rw [Units.val_pow_eq_pow_val, hu, ← map_pow, hρ]
  · change ρ i _ = _
    rw [Units.val_pow_eq_pow_val, hv, ← map_pow, hρ]
  · rw [← div_eq_mul_inv, ← map_div]
    exact low_of _ j _ (ev i) lo₁
  · rw [← div_eq_mul_inv, ← map_div]
    exact low_of _ j _ (ev i) lo₂

public theorem repeal [(orders P).Law] : Repeal P := by
  rintro s t h ρ D ε ⟨N,d,_,f,w,X,a,R,A,α,z,r,x,y,hN,tuned,pivot,close,test,quiet⟩
  obtain ⟨m,hm,lo⟩ := lowEither R f g tiles quiet tuned.good pivot
  obtain ⟨r',pivot'⟩ := (tuned.pivots D).2
  refine ⟨m*N,d,_,f.repeats m,w,X,a,R,A,α,z,r,r',x^m,y^m,
    Nat.mul_pos hm hN, tuned, pivot, pivot', ?_,?_,?_⟩
  · rw [Nat.cast_mul, mul_inv_rev, Script.tensor_repeats, mul_smul,
      ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (by positivity : (m : ℝ) ≠ 0)]
    exact close
  · obtain ⟨u,v,huv,hu,hv⟩ := test
    refine ⟨u^m,v^m,?_,?_,?_⟩
    · rw [← div_pow, Nat.cast_mul]
      exact huv.pow m
    · rw [Units.val_pow_eq_pow_val, hu, ← map_pow]; rfl
    · rw [Units.val_pow_eq_pow_val, hv, ← map_pow]; rfl
  · rw [Nat.cast_mul,mul_assoc]
    exact lo

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
