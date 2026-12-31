module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Etching
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Box
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Bloom

/-!
# Reading rides from rounded cards
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]

open Filter Topology
variable [Abel N] [Measured N]

lemma born {a : Album S} {b : Calorimeter S}
    (L : S.Laws) (ha : a.Valid) (hb : b.Valid) (h : Result (store a b) M.a) :
    ∃ (Λ : Type) (_ : Fintype Λ) (τ : BaseToll Λ) (I : Type) (U : UFrame I), U.CI ∧
      ∃ (x : I → C) (r : Negative S x Λ), Cloud U r τ ∧ Ride a U r τ := by
  obtain ⟨Λ,fin,τ,I,U,ci,c,hc,tag,he⟩ := etch h
  have realize (i) : ∃ (X : C) (l : Sleeve S X), ∃ p tok f, Draw a b l p tok (c i) f := by
    obtain ⟨_, ⟨_,_,_,_,_,_,rfl⟩, n,F,f,d⟩ := hc i
    exact ⟨_,_,_,_,_,d⟩
  choose x l p tok f d using realize
  let r : Negative S x Λ := ⟨l,fun i => tag i ∘ f i⟩
  let g i := (c i).g ∘ f i
  refine ⟨Λ,fin,τ,I,U,ci,x,r, ⟨p,g,?_⟩,
    fun i => (c i).t ∘ f i, fun i => (c i).w,
    fun i => ⟨tok i,(d i).rides⟩, he.w, fun ε hε =>
      (he.close ε hε).mono (fun _ hi _ => hi _)⟩
  have leg i := (d i).legal L ha
  refine {
    valid := fun i => (d i).valid
    symm := he.symm
    mean := ?_
    dt := ?_
    labels := fun i => (d i).labels
    e := ?_
    v := ?_
    fourth := ?_
    cross := ?_ }
  · intro j
    have hy : Tendsto (fun i => (c i).avg (fun k => (c i).t k j)) U.f (𝓝 0) :=
      tendsto_const_nhds.congr fun i => ((leg i).t j).symm
    exact (he.replace leg (fun z => z j) (continuous_apply _) hy).congr fun i => (d i).avg _
  · exact (he.replace leg det (by unfold det; fun_prop) he.dt).congr fun i => (d i).avg _
  · intro x y
    refine (he.e x y).congr fun i => ?_
    rw [← (d i).error]
  · intro y
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (he.v y)
      (fun i => (l i).cool_nn (slotSq M (p i) y))
      (fun i => (d i).quota.lower hb (d i).valid _)
  · obtain ⟨B,hB⟩ := he.fourth
    refine ⟨B, Eventually.of_forall fun i j => ?_⟩
    exact le_trans ((d i).avg (fun k => ((c i).g k j)^4)).symm.le (hB i j)
  · intro x y
    exact (he.covariance leg x y).congr fun i => (d i).avg _

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
