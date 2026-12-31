module

import OAI.NumberTheory.Langlands.Rat

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.ReefDFT.ReefWall
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Horizontal
public import OAI.NumberTheory.Langlands.WeightSum

/-!
# Building arc walls
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open Langlands

open Langlands.OC _root_.NumberField ReefDFT Filter
open Langlands.ArithmeticIntersections.Toric (DyadRoot)

variable {s : Scale} {B : Base} [B.Valid] [B.R.Coherent] (r : Realization s B)

lemma eventuallyComplex :
    ∀ᶠ F : LField in atTop, ∀ v : InfinitePlace F, v.IsComplex := by
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgClosure ℚ) (by decide : 0 < 2)
  filter_upwards [eventually_ge_atTop (LField.gen i)] with F h v
  obtain ⟨x,hx⟩ := LField.gen_le.mp h
  have x2 : x^2 = -1 := F.emb.injective (by rw [map_pow, hx, hi, map_neg, map_one])
  refine v.isReal_or_isComplex.resolve_left (fun hreal => ?_)
  have e := congrArg (InfinitePlace.embedding_of_isReal hreal) x2
  rw [map_pow,map_neg,map_one] at e
  nlinarith

theorem reefProof [PathAPI] [WinAPI] [AdeleBoxBound] [RawAPI] :
    ArcWalls (axes r) := by
  intro k
  have u : ∀ᶠ F : LField in atTop, ∀ z : DyadRoot.grid k, DyadRoot.Over z.1 F :=
    eventually_all.mpr fun _ => root_event _
  obtain ⟨F,hc,h⟩ := (eventuallyComplex.and u).exists
  let pos (v : InfinitePlace F) : DyadRoot.grid k →* ℂ :=
    { toFun := fun z => v.embedding (unitAt F z.1)
      map_one' := by simp [unitAt_one]
      map_mul' := fun x y => by rw [← map_mul, ← unit_mul (h x) (h y) (h (x*y))]; rfl }
  refine ⟨⟨_, fun v => B.place F v.toPlace, ?_, ?_, pos, ?_⟩, ?_⟩
  · simp_rw [Base.Regular.weight]
    exact Place.sum_weight_infinite _
  · intro i j ne
    apply Base.Regular.coprime
    exact fun e => ne (Place.infinite.inj e)
  · intro v x y e
    have t : unitAt F x.1 = unitAt F y.1 := v.embedding.injective e
    exact Subtype.ext (DyadRoot.eval_injective
      ((h x).emb_eval'.symm.trans ((congrArg F.emb t).trans (h y).emb_eval')))
  intro A m hm ha
  refine ⟨fun v => curtain r (hc v) ha, fun _ q => phase m (@Fin.val m q),
    fun v => (curtain_mass (hc v) r ha hm).ge, ?_⟩
  intro z t b ht hta hb hsmall
  rw [← rise_range r (h z) ht hta]
  have paid := rise_paid s (ht.trans hta) ht hb (z := unitAt F z.1)
    (fun v => (h z).abv_eval' v.abv)
  have dg : (cheque s (archFee (F := F) (spray A t b))).deg = spray A t b := by
    rw [← (r.good F).twistLaw.deg, cheque_arch, r.full.pull, (r.good _).twistLaw.deg,
      Divisor.deg_single, bot_weight, one_mul]
  obtain ⟨w⟩ := inhabitedFinPlace F
  rw [← dg]
  refine loadsMatrix r (bin s t) (bin s A) (fun v : InfinitePlace F => v.toPlace)
    _ _ (neutral_shelf r _) paid.budget ?_ w.toPlace (by intros; nofun) ?_
  · have h0 := ht.trans hta
    rw [dg, spray]; positivity
  · intro v q hf
    rw [coeff_cheque _ paid.fin]
    refine curtain_off (hc v) r ha ht hb hsmall _ ?_ q (lt_of_not_ge hf)
    exact (v.norm_embedding_eq _).trans ((h z).abv_eval' v.toPlace.abv)

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
