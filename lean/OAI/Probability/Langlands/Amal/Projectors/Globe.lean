module

public import OAI.Probability.Langlands.Amal.Projectors.Prism
import OAI.NumberTheory.Langlands.Meter.Finite
import OAI.NumberTheory.Langlands.Meter.Joint
import OAI.NumberTheory.Langlands.AcProjectors
import OAI.NumberTheory.Langlands.RankPP.RankComplete

/-!
# Grids of bits: constructing a label from projectors
-/

noncomputable section

namespace OAI.Probability.Langlands.Amal.Projectors

open NumberTheory.Langlands
open Meter MeasurableSpace
open scoped Ac

variable {I J : Type}

public abbrev Bulbs (I J : Type) := I → J → Bool

@[expose] public def lit (t : I × J) : Set (Bulbs I J) :=
  {s | s t.1 t.2 = true}

public theorem lit_meas (t : I × J) : MeasurableSet (lit t) :=
  (show Measurable (fun s : Bulbs I J => s t.1 t.2) by fun_prop)
    (measurableSet_singleton true)

private theorem bool_cases (S : Set Bool) :
    S = ∅ ∨ S = Set.univ ∨ S = {true} ∨ S = {true}ᶜ := by
  by_cases a : true ∈ S <;> by_cases b : false ∈ S
  · right; left; ext (_|_) <;> simp [a,b]
  · right; right; left; ext (_|_) <;> simp [a,b]
  · right; right; right; ext (_|_) <;> simp [a,b]
  · left; ext (_|_) <;> simp [a,b]

private theorem bool_meas {S : Type} [MeasurableSpace S] {f : S → Bool}
    (h : MeasurableSet (f ⁻¹' {true})) : Measurable f := by
  intro E _
  rcases bool_cases E with rfl|rfl|rfl|rfl
  · exact .empty
  · exact .univ
  · exact h
  · exact h.compl

public theorem lit_gen :
    generateFrom (Set.range lit) = (inferInstance : MeasurableSpace (Bulbs I J)) := by
  apply le_antisymm
  · apply generateFrom_le
    rintro _ ⟨t,rfl⟩
    exact lit_meas t
  · have h : @Measurable _ _ (generateFrom (Set.range lit)) _ (id : Bulbs I J → Bulbs I J) := by
      let : MeasurableSpace (Bulbs I J) := generateFrom (Set.range lit)
      refine Measurable.of_eval fun i => Measurable.of_eval fun j => bool_meas ?_
      exact measurableSet_generateFrom (Set.mem_range_self (f := lit) (i,j))
    exact h

variable {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A] {X : A}

public abbrev glow (m : Stamp X (Bulbs I J)) (t : I × J) :=
  prism m (lit t)

public theorem ext_glow {m n : Stamp X (Bulbs I J)} (h : ∀ t, glow m t = glow n t) :
    m = n := by
  apply Meter.ext_of_generateFrom lit_gen
  rintro _ ⟨t,rfl⟩
  exact ⟨(m.proj_range _).symm.trans ((congrArg Mor.range (h t)).trans (n.proj_range _)),
    (m.proj_ker (lit_meas t)).symm.trans ((congrArg Mor.ker (h t)).trans
      (n.proj_ker (lit_meas t)))⟩

public theorem commute_of_prism {G H : Type} [MeasurableSpace G] [MeasurableSpace H]
    {m : Stamp X G} {n : Stamp X H}
    (h : ∀ D E, prism m D ≫ₐ prism n E = prism n E ≫ₐ prism m D) :
    m.Commute n := by
  intro E _
  refine (m.splits_iff_proj_sends _).mpr ?_
  intro D x hx
  rw [← n.proj_eq_self] at hx ⊢
  rw [← Mor.seq_apply, h, Mor.seq_apply,hx]

private theorem comm_bool (m : Stamp X Bool) (p : Mor X X)
    (h : prism m {true} ≫ₐ p = p ≫ₐ prism m {true}) (D) :
    prism m D ≫ₐ p = p ≫ₐ prism m D := by
  unfold prism
  rcases bool_cases D with rfl|rfl|rfl|rfl
  · simp
  · rw [proj_univ,Mor.aid_seq,Mor.seq_aid]
  · exact h
  · rw [proj_compl _ (measurableSet_singleton _), Mor.seq_sub,Mor.sub_seq,
      Mor.aid_seq, Mor.seq_aid]
    exact congrArg _ h

private theorem signal (p : Mor X X) (h : p.Idem) :
    ∃ m : Stamp X Bool, prism m {true} = p := by
  refine ⟨Meter.bit _ _ h.isCompl.symm, ?_⟩
  apply proj_eq_of_range _ (measurableSet_singleton _)
  · rw [cell_bit_true]
  · rw [h.range_compl, show ({true} : Set Bool)ᶜ = {false} by ext (_|_) <;> simp,
      cell_bit_false]

public theorem exists_glow [LengthComplete A] (p : I × J → Mor X X)
    (hid : ∀ t, p t ≫ₐ p t = p t)
    (hc : ∀ s t, p s ≫ₐ p t = p t ≫ₐ p s) :
    ∃ m : Stamp X (Bulbs I J), ∀ t, glow m t = p t := by
  choose b hb using fun t => signal (p t) (hid t)
  have h : ∀ s t, (b s).Commute (b t) := fun s t =>
    commute_of_prism fun D E =>
      comm_bool _ _ (comm_bool _ _ (by rw [hb,hb,hc]) E).symm D
  let f : (I × J → Bool) → Bulbs I J := fun z i j => z (i,j)
  refine ⟨(Meter.pi b h).map f (by unfold f; fun_prop), fun t => ?_⟩
  rw [glow, prism, proj_map _ _ (lit_meas t), ← hb]
  conv_rhs => rw [← Meter.marginal_pi b h t]
  rw [prism, marginal, proj_map _ _ (measurableSet_singleton _)]
  rfl

end OAI.Probability.Langlands.Amal.Projectors
