module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Apron
import OAI.NumberTheory.Langlands.LatticeModifications.Hem.Hem
import OAI.NumberTheory.Langlands.Plaque.GeoPi
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoTransversal

/-!
# Cutting the paired stripe
-/

noncomputable section

open Filter MeasureTheory Set Topology MulOpposite

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Hem

open Topology.Langlands
open Plaque
set_option linter.unusedSectionVars false

variable {J D H : Type} [Group J] [MulAction Jᵐᵒᵖ D] [Group H]
  [TopologicalSpace J] [TopologicalSpace D] [TopologicalSpace H]
  [IsTopologicalGroup J] [T2Space J] [LocallyCompactSpace J] [SecondCountableTopology J]
  [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
  [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D] [Nonempty D]
  [MeasurableSpace J] [MeasurableSpace D] [MeasurableSpace H]
  [BorelSpace J] [BorelSpace D] [BorelSpace H]
  {G : Geo J D H} (ok : G.OK)

variable {K N : Subgroup J}

lemma sub_tube (b : G.Foot) (le : N ≤ K) :
    b.tube N ⊆ b.tube K := by
  rintro _ ⟨f,hf,rfl⟩
  exact ⟨f, ⟨hf.1,le hf.2.1,hf.2.2⟩,rfl⟩

include ok

lemma move (b : G.Foot) {x} (hx : x ∈ b.tube K) (N : Subgroup J) :
    ∃ j ∈ K, op j • x ∈ b.tube N := by
  obtain ⟨h,hh,j,hj,v,rfl⟩ := b.mem_tube.mp hx
  exact ⟨_, K.inv_mem hj, b.mem_tube.mpr
    ⟨_,hh,_,N.one_mem,v,by rw [←ok.as_smul,ok.act]; simp⟩⟩

lemma detect (b : G.Foot) (le : N ≤ K) (read : b.Reads K)
    {x j} (hj : j ∈ K) (hx : x ∈ b.tube N) (hy : op j • x ∈ b.tube N) :
    j ∈ N := by
  obtain ⟨h,hh,k,hk,v,rfl⟩ := b.mem_tube.mp hx
  rw [← ok.as_smul,ok.act] at hy
  obtain ⟨g,hg,l,hl,w,e⟩ := b.mem_tube.mp hy
  simp at e
  have eq : (g,l,w) = (h,k*j,v) := by
    apply read
    · exact ⟨subset_closure hg, le hl,trivial⟩
    · exact ⟨subset_closure hh,K.mul_mem (le hk) hj,trivial⟩
    · exact e
  simp only [Prod.mk.injEq] at eq
  rw [eq.2.1] at hl
  simpa using N.mul_mem (N.inv_mem hk) hl

local notation "P" => G.plaques

lemma stripe {n : ℕ} (b : Fin n → G.Foot) (le : N ≤ K) (hK : IsCO K) (hN : IsCO N)
    (rb : ∀ i, (b i).Reads K)
    (d : Pairwise (fun i j => Disjoint ((b i).tube K) ((b j).tube K))) :
    ∃ A Mask : Set (P).Stone, IsClopen A ∧ IsClopen Mask ∧
      ((P).diagram ⁻¹' A = ⋃ i, (b i).tube N) ∧
      (∀ y, y ∈ Mask ↔ ∃ j ∈ K, op j • y ∈ A) ∧
      ((⋃ i, (b i).tube K) ⊆ (P).diagram ⁻¹' Mask) ∧
      (∀ j ∈ K, ∀ y ∈ A, op j • y ∈ A → j ∈ N) := by
  have hs : (⋃ i, (b i).tube N) ∈ (P).large := by
    suffices (⋃ i ∈ Finset.univ, (b i).tube N) ∈ (P).large by simpa
    exact (P).alg.biUnion_mem _ fun i _ => ((ok.matches.large _).mpr (ok.small_tube hN _).1)
  obtain ⟨A,hA,e⟩ := (P).exists_lift hs
  let M := { y | ∃ j ∈ K, op j • y ∈ A }
  refine ⟨A,M,hA,⟨?_,?_⟩,e,fun _ => Iff.rfl, ?_,?_⟩
  · let f : J × (P).Stone → (P).Stone := fun x => op x.1 • x.2
    have eq : M = Prod.snd '' (((K:Set J) ×ˢ univ) ∩ f ⁻¹' A) := by
      ext; simp [M,f]
    rw [eq]
    exact (((hK.isCompact.prod isCompact_univ).inter_right
      (hA.isClosed.preimage (by unfold f; fun_prop))).image continuous_snd).isClosed
  · apply isOpen_iff_forall_mem_open.mpr
    rintro y ⟨j,hj,h⟩
    exact ⟨_,fun _ h => ⟨_,hj,h⟩,hA.isOpen.preimage
      (continuous_id.const_smul (op j)),h⟩
  · apply iUnion_subset
    intro i x hx
    obtain ⟨j,hj,h⟩ := move ok _ hx N
    refine ⟨j,hj,?_⟩
    rw [← (P).diagram_smul]
    exact e.symm.subset (mem_iUnion.mpr ⟨i,h⟩)
  intro j hj y hy ho
  obtain ⟨x,hx,hox⟩ := (P).denseRange_diagram.exists_mem_open
    (hA.isOpen.inter (hA.isOpen.preimage (continuous_id.const_smul (op j)))) ⟨y,hy,ho⟩
  change op j • (P).diagram x ∈ A at hox
  rw [← (P).diagram_smul] at hox
  obtain ⟨i,hi⟩ := mem_iUnion.mp (e.subset hx)
  obtain ⟨z,hz⟩ := mem_iUnion.mp (e.subset hox)
  have eq : i = z := by
    by_contra ne
    apply disjoint_left.mp (d ne) _ (sub_tube _ le hz)
    exact (ok.fixed_tube (b i) K _ hj).symm.subset (sub_tube _ le hi)
  subst z
  exact detect ok _ le (rb _) hj hi hz

end Hem

namespace FieldSetup.Scope

open Hem MGL

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} (l : S.Scope p) [HaveLocale]
local notation "I" => Bool × Unit
local notation "G" => l.geometry.pi (I)

public lemma apronWide : l.ApronWide := by
  intro K hK r hr T hT
  let := l.action
  let := Plaque.piAction l.J (AutoSpace S.n F) (I)
  have ok := l.geometry_OK.pi (I)
  obtain ⟨D,hD,w⟩ := family l.geometry_OK hK hr hT
  refine ⟨D,hD,fun g hg => ?_⟩
  obtain ⟨V,hV,w⟩ := w g hg
  refine ⟨_,hV,fun Ω hΩ N hN le => ?_⟩
  obtain ⟨n,b,rb,d,sub,adjust,vol⟩ := w Ω hΩ
  have le' : twin N ≤ twin K := fun _ h i _ => le (h i trivial)
  obtain ⟨A,M,hA,hM,e,hit,inc,sep⟩ := stripe ok b le' (twin_co hK) (twin_co hN) rb d
  let f : LocallyConstant (l.setting (I)).Stone ℝ := LocallyConstant.indicator 1 hM
  refine ⟨⟨A,hA,fun j hj y hy ho i => sep j (fun i _ => hj i) y hy ho i trivial,
    ?_,f,?_,?_,?_⟩⟩
  · intro x
    dsimp only
    intro hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp (e.subset hx)
    have hk' := sub_tube _ le' hk
    obtain ⟨j,hj,g,hg,w⟩ := adjust k N le x hk
    exact ⟨sub k _ hk',j,fun i => hj i trivial,g,hg, sub k _
      ((ok.fixed_tube (b k) _ _ (le' hj)).symm.subset hk'),w⟩
  · intro d
    change M.indicator (fun _ => (1:ℝ)) d = 0 ∨ M.indicator (fun _ => (1:ℝ)) d = 1
    unfold Set.indicator; split <;> simp
  · intro d
    change M.indicator (fun _ => (1:ℝ)) d = 1 ↔ _
    refine Iff.trans (b := d ∈ M) ?_ ?_
    · by_cases hd : d ∈ M <;> simp [hd]
    · exact (hit d).trans <| exists_congr fun j => and_congr_left' <|
        show j ∈ twin K ↔ ∀ i, j i ∈ K from
          ⟨fun hj i => hj i trivial, fun hj i _ => hj i⟩
  · apply vol.trans
    have := ok.prob
    have hm := ((ok.matches.large _).mp
      ((G).plaques.diagram_preimage_mem hM)).measurableSet
    apply (measureReal_mono inc).trans
    rw [trace_apply]
    have e' : (fun d => f (l.ballot (I) d)) =
        ((G).plaques.diagram ⁻¹' M).indicator (fun _ => (1:ℝ)) := by
      funext d
      change M.indicator _ ((G).plaques.diagram d) = _
      rfl
    rw [e',integral_indicator hm,setIntegral_const]
    simp

public lemma apronLaw : l.ApronLaw := by
  intro K hK r hr
  obtain ⟨D,hD,w⟩ := l.apronWide K hK r hr {1} isCompact_singleton
  exact ⟨D,hD,w 1 rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
