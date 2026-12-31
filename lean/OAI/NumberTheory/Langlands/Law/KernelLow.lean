module

public import OAI.NumberTheory.Langlands.Law.Binder.PP
public import OAI.NumberTheory.Langlands.LawKernel
public import OAI.NumberTheory.Langlands.Law.Descends
import OAI.NumberTheory.Langlands.Law.Lift

/-!
# Propagate an internal kernel bound to all external PP conditions
in a descended realization step
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law

open CategoryTheory.Langlands
open scoped Ac Topology
open Filter

variable [Serre.Available.{0}] {C A : Ac.{0}}
  [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
  {I : Type} {U : UFrame I}

local notation "B" => Step U A
local notation "P" => U.ranked (fun _ => A)
local notation "D" => bx C (ULPlan.Seq P)

variable {S : ActionA C A} {L M : TLaw C A} {F G : AF C (Step U A)}

private abbrev outdoor (F : AF C B) : AF D B :=
  (freight C (P).q).seq (spin F)

private abbrev indoor (S : ActionA C A) (i : I) : AF D C :=
  BoxAc.lift (S.pre (.id C) ((P).eval i))

private theorem indoor_rank (h : Descends L F) (b : IsBalanced S L)
    {x y : D} (f : Mor x y) :
    Tendsto (fun i => (len B).rk (((indoor S i).seq F).map f)) U.f
      (𝓝 ((len B).rk ((outdoor F).map f))) := by
  obtain ⟨t,ht⟩ := BoxAc.exists_test f
  let z : Raw P (Fin t.n) := ⟨(P).q t.right.src, (P).q t.right.tgt,
    fun i j => ((P).eval i).map (t.right.arr j)⟩
  rw [ht.rk]
  apply (h t.left z).congr'
  exact Eventually.of_forall fun i => by
    dsimp only
    rw [b,← h.observe]
    change (observe F (U.rankedDiagT A).toAF).rk _ = _
    rw [observe_rk,Test.pair,Fmt.map_pair,ht.rk]
    rfl

private theorem indoor_mass (h : Descends L F) (b : IsBalanced S L)
    {x : D} (V : Binder x) :
    Tendsto (fun i => (len B).sb ((V.map (indoor S i)).cut F)) U.f
      (𝓝 ((len B).sb (V.cut (outdoor F)))) := by
  simp only [Binder.map_cut,Binder.len_cut]
  exact ((indoor_rank h b _).add (indoor_rank h b _)).sub (indoor_rank h b _)

abbrev Pivot.center {A : Ac.{0}} (F G : AF C A) (x : C) : Pivot F G :=
  ⟨x,_,_,aid _,aid _⟩

theorem KernelBound.center_low (b : IsBalanced S L) (h : Descends L F)
    (c : IsBalanced S M) (k : Descends M G)
    {x : C} {r} (w : KernelBound S L M x r) :
    (Pivot.center F G x).Low (L.mass x - r) := by
  apply Pivot.low_of_raw P
  intro a V
  by_cases p : len B ((P).q a) = 0
  · rw [p,mul_zero]
    exact add_nonneg ((len B).nonneg _) ((len B).nonneg _)
  have ta : Tendsto (fun i => len A ((P).eval i a)) U.f (𝓝 (len B ((P).q a))) :=
    U.ranked_transfers (fun _ => A) _
  have ht : (len B).sb (V.cut (outdoor F)) ≤
      (len B).sb (V.cut (outdoor G)) + r * len B ((P).q a) := by
    apply le_of_tendsto_of_tendsto (indoor_mass h b V)
      ((indoor_mass k c V).add (ta.const_mul r))
    filter_upwards [ta.eventually (lt_mem_nhds
      (lt_of_le_of_ne ((len B).nonneg _) (Ne.symm p)))] with i hi
    let W : Binder (S x ((P).eval i a)) := V.map (indoor S i)
    have t := w _ hi W.leg W.var
    have f : observe F (U.rankedDiagT A).toAF = L := h.observe
    have g : observe G (U.rankedDiagT A).toAF = M := k.observe
    rw [← f,← g,observe_ppLen,observe_ppLen] at t
    exact t
  have f : observe F (U.rankedDiagT A).toAF = L := h.observe
  simp only [Pivot.expense,Pivot.center,tMap_aid,Mor.aid_pull,Mor.aid_push]
  rw [sub_mul,← f, observe_mass,← len_tObj,
    ← (len B).sb_add_quot ((V.ferry (P).q).on F)]
  change (len B).sb ((V.ferry (P).q).on F) ≤ (len B).sb ((V.ferry (P).q).on G) + _ at ht
  linarith only [ht]

end OAI.NumberTheory.Langlands.Law

