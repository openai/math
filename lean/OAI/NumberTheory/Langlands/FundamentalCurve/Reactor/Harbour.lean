module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Contact
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyTheory.EnergyAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Jet
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.GradedHull

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Entangle MeasureTheory Filter Set Topology
open scoped ENNReal Matrix.Norms.Elementwise


def linked (σ : Bool) (β : ℝ) : Set (State Test₂) :=
  {s | ∃ S, Graded ST.K S ∧ (∀ t ∈ S, Guard σ β t) ∧ s ∈ S}

def harbour (σ : Bool) (β : ℝ) := closure (linked σ β)

lemma harbour_basin (σ) {β : ℝ} (hb : 0 ≤ β) :
    Basin σ β (harbour σ β) where
  closed := isClosed_closure
  nonneg := hb
  graded := by
    apply Graded.close _ ST.cone
    apply Graded.cover
    rintro s ⟨S,g,h,u⟩
    exact ⟨S,u,fun _ t => ⟨S,g,h,t⟩,g⟩
  guard s h := by
    have c : IsClosed {t | Guard σ β t} :=
      isClosed_eq ((Form.cont _ _).comp State.h_cont)
        (continuous_const.mul ((Form.cont _ _).comp State.g_cont))
    exact closure_minimal (by rintro _ ⟨_,_,g,u⟩; exact g _ u) c h

private lemma scale {S : Set (State Test₂)} (g : Graded ST.K S)
    {r : ℝ} (hr : 0 < r) : Graded ST.K ((r • ·) '' S) where
  legal := by rintro _ ⟨_,h,rfl⟩; exact (g.legal h).smul hr.le
  refine := by
    rintro _ X ε ⟨s,h,rfl⟩ x e
    obtain ⟨t,ht,a,b,c⟩ := g.refine h x (div_pos e hr)
    rw [← sub_le_iff_le_add',le_div_iff₀' hr,mul_sub] at b
    rw [le_div_iff₀' hr] at c
    exact ⟨_,⟨t,ht,rfl⟩,a.smul hr.le,
      by rw [State.w_scale,State.w_scale]; linarith,
      by rwa [State.r_scale]⟩

lemma harbour_mem [EnergyTheory.{0}] {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    {c : Chart L (Fin 2)} {κ e} (h : AX c κ e) (cl : c.Closed)
    {n} {G : FlagChain L n} (g : c.Good G) {r : ℝ} (hr : 0 < r) (σ) :
    r • c.state κ e G ∈ harbour σ (κ 0) := by
  apply subset_closure
  refine ⟨_,scale (EnergyTheory.graded h cl) hr,?_,⟨_,⟨_,G,g,rfl⟩,rfl⟩⟩
  rintro _ ⟨_,⟨_,F,_,rfl⟩,rfl⟩
  unfold Guard
  rw [State.h_scale,State.g_scale,Form.smul_app,Form.smul_app]
  change r * cross κ (c.g F) _ _ = κ 0 * (r * c.g F _ _)
  rw [x,y,cross_probe,ite_eq_left rfl,z]
  ring

end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
