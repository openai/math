module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term.Terms
public import OAI.NumberTheory.Langlands.UnipPeriodAPI
public import OAI.NumberTheory.Langlands.MGL.MirabolicAPI
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term.TermSplit
import OAI.NumberTheory.Langlands.Decompose
import OAI.NumberTheory.Langlands.ParabolicMap
import OAI.NumberTheory.Langlands.MGL.BasicMap
import OAI.MeasureTheory.Langlands.IsPeriod.PeriodChain

/-!
# Vanishing further constant terms

Taking a constant term within one Levi block of a distribution gives a
distribution invariant along the refined lower parabolic unipotent and on
rational points of its Levi. So, at maximum number of blocks, this gives zero.

Constant term taken after inverse transpose to use the upper convention.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term

open MeasureTheory.Langlands

open Filter _root_.MeasureTheory MGL Topology

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
  {π : HilbRep (MGL n (Adele F))} {L : π.ASmooth →ₗ[ℂ] ℂ}
  {ι : Type} [Fintype ι] [LinearOrder ι] {s : Blocks n ι}

local notation "G" => MGL n (Adele F)

variable [HaveUnipotentDHaar F]

section

local notation "U" => s.unipotent (Adele F)

lemma period_conj (γ : MGL n F) (hg : γ ∈ s.parabolic F) (f : G → ℂ)
    (hc : Continuous f)
    (hp : LeftPeriodic (s.unipotentRat F).range (fun x : U => f x.val)) :
    ∫ x : U, f (rat γ * x.val * (rat γ)⁻¹) ∂s.unipotentDHaar F =
      ∫ x : U, f x.val ∂s.unipotentDHaar F := by
  let g := rat γ
  have h : g ∈ s.parabolic (Adele F) := s.map_mem_parabolic _ hg
  let j : U →* U := ((MulAut.conj g).toMonoidHom.comp (s.unipotent _).subtype).codRestrict
    _ (fun x => s.conj_mem_unipotent h x.property)
  have : SecondCountableTopology U :=
    IsInducing.subtypeVal.secondCountableTopology
  symm
  have hμ := s.isPeriod_unipotent F
  refine hμ.of_surjective hμ j ?_ ?_ ?_ (hc.comp continuous_subtype_val) hp
  · exact Continuous.subtype_mk
      ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
  · intro x
    refine ⟨⟨_, s.conj_mem_unipotent ((s.parabolic _).inv_mem h) x.property⟩, Subtype.ext ?_⟩
    change g * (g⁻¹ * x.val * _) * _ = _
    simp [mul_assoc]
  · rintro _ ⟨y, rfl⟩
    refine ⟨⟨_, s.conj_mem_unipotent hg y.property⟩, Subtype.ext ?_⟩
    change rat (γ * y.val * γ⁻¹) = rat γ * rat y.val * _
    rw [map_mul, map_mul, map_inv]

end

omit [HaveUnipotentDHaar F] in
lemma contra_rat (γ : MGL n F) :
    contragredient (rat γ) = rat (contragredient γ) :=
  (map_contragredient _ γ).symm

variable [NeZero n] [HaveAutoGrowth]

lemma term_zero (hs : ∀ j, 0 < s.size j)
    (hm : ∀ r, Feasible π r → r ≤ Fintype.card ι) (hu : π.Unitary)
    (h : Invariant π s L) (i : ι) {κ : Type} [Fintype κ] [LinearOrder κ]
    (b : Blocks (s.size i) κ) (hb : ∀ k, 0 < b.size k) (hcard : 1 < Fintype.card κ) (v) :
    ∫ x : b.unipotent (Adele F),
      L (π.aρ (insertBlock s i (contragredient x.val)) v) ∂b.unipotentDHaar F = 0 := by
  let j : MGL (s.size i) (Adele F) →* G :=
    (insertBlock s i).comp contragredient.toMonoidHom
  let f v x := L (π.aρ (j x) v)
  have cj : Continuous j := (continuous_insert s i).comp continuous_contragredient
  have cf v : Continuous (f v) := (h.continuous v).comp cj
  have hp v : LeftPeriodic (b.unipotentRat F).range (fun x => f v x.val) := by
    rintro _ ⟨γ, rfl⟩ x
    change L (π.aρ (j (rat γ.val * x.val)) v) = _
    rw [map_mul, π.aρ_mul]
    change L (π.aρ (insertBlock s i (contragredient (rat γ.val))) _) = _
    rw [contra_rat, h.ins]
  have hμ := b.isPeriod_unipotent F
  obtain ⟨d, hd⟩ := h.bounded
  obtain ⟨T, hT, e⟩ := hd.average hu hμ (continuous_const (y := 1))
    (cj.comp continuous_subtype_val) (fun v => by simp only [one_mul]; exact hp v)
  simp only [one_mul, Function.comp_apply] at e
  suffices hpar : Partial π s i b T by
    rw [hpar.zero hs hm hb hcard] at e
    exact (e v).symm
  refine ⟨⟨d, hT⟩, ?_, ?_, ?_⟩
  · intro u hU v
    rw [e, e]
    refine integral_congr_ae (.of_forall fun x => ?_)
    exact h.unip_after (Pi.mulSingle i (contragredient x.val)) hU v
  · intro u hU v
    rw [e, e]
    refine Eq.trans ?_ (hμ.invariant ((cf v).comp continuous_subtype_val) (hp v) ⟨u, hU⟩)
    refine integral_congr_ae (.of_forall fun x => ?_)
    change _ = L (π.aρ (j (x.val * u)) v)
    rw [map_mul, π.aρ_mul]
    rfl
  · intro γ hg v
    rw [e, e]
    rw [Blocks.mem_lower_iff_contragredient] at hg
    refine Eq.trans ?_ (period_conj _ ((b.parabolic F).inv_mem hg) (f v) (cf v) (hp v))
    refine integral_congr_ae (.of_forall fun x => ?_)
    change L (π.aρ (insertBlock s i (contragredient x.val)) _) =
      L (π.aρ (insertBlock s i (contragredient (_ * x.val * _))) _)
    rw [← π.aρ_mul, swap_insert, π.aρ_mul, h.block]
    simp only [map_mul, map_inv, contra_rat, contragredient_contragredient, inv_inv]

public theorem haveRefine [HaveMirabolic F] (σ : HilbDual G) : Refine σ := by
  intro ι _ _ s hs hm L h v i
  let f (g : MGL (s.size i) (Adele F)) :=
    L (σ.rep.aρ (insertBlock s i (contragredient g)) v)
  have cf : Continuous f := (h.continuous v).comp
    ((continuous_insert s i).comp continuous_contragredient)
  have rf γ g : f (rat γ * g) = f g := by
    unfold f
    rw [map_mul, map_mul, σ.rep.aρ_mul, contra_rat, h.ins]
  have cusp : IsCuspidal f := by
    intro a b e ha hb g
    have hp : ∀ k, 0 < (Blocks.bin a b e).size k := by
      rintro (_|_)
      · exact ha
      · exact hb
    simp only [f, map_mul]
    exact term_zero hs hm σ.unitary h i (Blocks.bin a b e) hp (by simp) _
  have hc := HaveMirabolic.cusp_contra cf rf cusp
  simp only [f, contragredient_contragredient] at hc
  exact hc

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term
