module

public import OAI.NumberTheory.Langlands.Jensen.DebtGap
public import OAI.NumberTheory.Langlands.Jensen.Tests
import OAI.NumberTheory.Langlands.JointJensenOnCurves
import OAI.NumberTheory.Langlands.BLine.HarmBasic

/-! # Debt transfer: primitive sample tests -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Jensen

open Filter BLine Rack
open scoped Topology

namespace Flue

universe u v
variable {K : Type v} [NontriviallyNormedField K] [IsUltrametricDist K]
  {I J : Type*} {D : I → Ac.{u}} [∀ i, Tensor (D i)] [∀ i, Rows (D i)]
  {C : Ac} [Tensor C] [Rows C]
  {F : Filter J} {σ : J → I} {S : ∀ j, LMS (D (σ j))} {T : LMS C} {r : Flue F σ S T}
  {U : Set (BLine K)} {g : ∀ j, Gens (S j) K} {g' : Gens T K}

theorem Legal.finances_word (hr : r.Legal)
    (h : ∀ ⦃A x⦄, x ∈ g' A → r.Finances U g x)
    {A} {x : K → T A} (hx : Jensen.Word T g' x) :
    r.Finances U g x := by
  induction hx with
  | var hx => exact h hx
  | mul _ _ ix iy =>
    obtain ⟨_,k,_,fx,tx⟩ := ix
    obtain ⟨_,l,_,fy,ty⟩ := iy
    obtain ⟨m,t⟩ := hr.mul k l
    exact ⟨_,m,_,fx.mul fy,fun z hz => t (tx z hz) (ty z hz)⟩

theorem Legal.finances_sample [IsAlgClosed K] [CompleteSpace K] [DebtAPI.{u,v}] [F.NeBot]
    (hr : r.Legal) (ho : IsOpen U)
    (hg : ∀ᶠ j in F, (S j).Pure ∧ On (S j) U (g j))
    (h : ∀ ⦃A x⦄, x ∈ g' A → r.Finances U g x) :
    SampleTestOn T U g' .neg := by
  intro A x hx y hy p hp f hf
  obtain ⟨B,k,w,hw,t⟩ := hr.finances_word h hx
  obtain ⟨v,hv⟩ : ∃ v, r.Rel k v y := by
    induction hy with
    | sample hz a => exact ⟨_,hr.sh (t _ hz) a⟩
    | bound _ _ iy iz =>
      obtain ⟨_,iy⟩ := iy
      obtain ⟨_,iz⟩ := iz
      exact ⟨_,hr.inf iy iz⟩
  obtain ⟨V,hV,oV,pV⟩ := mem_nhds_iff.mp (inter_mem (ho.mem_nhds hp) hf.eventually)
  have vu := hV.trans Set.inter_subset_left
  have hf' : HarmOn V f := fun _ hz => (hV hz).2
  exact ((hw.mono vu).shift hf').gap_wpsh oV (hg.mono fun _ hj => ⟨hj.1,hj.2.mono vu⟩) v
    (fun z hz => hr.tends hv (hr.sh (t z (vu hz)) (f z))) p pV

end Flue

end OAI.NumberTheory.Langlands.Jensen
