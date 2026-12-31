module

public import OAI.NumberTheory.Langlands.Plaque.Geo
public import OAI.Topology.Langlands.CompactOpen
import OAI.NumberTheory.Langlands.Plaque.GeoPi
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoTransversal
import Mathlib.MeasureTheory.Group.Prod

/-!
# Paired feet

Use offsets as one coordinate of a (generally nonrectangular)
product mask. Applying this to disjoint unary tubes gives disjoint
product tubes, whose total mass is controlled.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hem

open Topology.Langlands

open Filter _root_.MeasureTheory Set _root_.Topology MulOpposite Plaque

local notation "I" => (Bool × Unit)
local notation "L" => ((false, ()) : I)
local notation "R" => ((true, ()) : I)

section

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  (μ : Measure H) [SigmaFinite μ] [μ.IsMulLeftInvariant]

def adjust : (I → H) ≃ₜ (H × H) where
  toFun f := (f L, (f L)⁻¹ * f R)
  invFun z i := if i.1 then z.1 * z.2 else z.1
  left_inv f := funext (by rintro ⟨(_|_),_⟩ <;> simp)
  right_inv z := by simp
  continuous_invFun := continuous_pi fun i => by split <;> fun_prop


def two : I ≃ Fin 2 where
  toFun i := if i.1 then 1 else 0
  invFun i := (decide (i = 1),())
  left_inv := by rintro ⟨(_|_),_⟩ <;> rfl
  right_inv := by decide

lemma mp : MeasurePreserving adjust (Measure.pi (fun _ => μ)) (μ.prod μ) :=
  (measurePreserving_prod_inv_mul μ μ).comp ((measurePreserving_finTwoArrow μ).comp
    (measurePreserving_arrowCongr' (fun _ => μ) (fun _ => μ)
      two (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id μ)))

lemma joint (s t : Jordan μ) :
    ∃ a : Jordan (Measure.pi (fun _ : I => μ)),
      (a : Set _) = adjust ⁻¹' ((s : Set H) ×ˢ (t : Set H)) ∧
      (Measure.pi (fun _ : I => μ)).real a = μ.real s * μ.real t := by
  have h := s.measurableSet.prod t.measurableSet
  refine ⟨⟨_,⟨⟨h.preimage adjust.measurable, ?_⟩, ?_⟩⟩,rfl,?_⟩
  · rw [← adjust.preimage_frontier, (mp μ).measure_preimage, frontier_prod_eq]
    · exact measure_union_null (by rw [Measure.prod_prod,t.isJordan.null,mul_zero])
        (by rw [Measure.prod_prod,s.isJordan.null,zero_mul])
    · exact isClosed_frontier.measurableSet.nullMeasurableSet
  · rw [← adjust.preimage_closure, closure_prod_eq,adjust.isCompact_preimage]
    exact s.isJordan.compact.prod t.isJordan.compact
  · exact ((mp μ).measureReal_preimage h.nullMeasurableSet).trans
      (by simp [Measure.real,Measure.prod_prod])

end

variable {J D H : Type} [Group J] [MulAction Jᵐᵒᵖ D] [Group H]
  [TopologicalSpace J] [TopologicalSpace D] [TopologicalSpace H]
  [IsTopologicalGroup J] [T2Space J] [LocallyCompactSpace J] [SecondCountableTopology J]
  [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
  [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D]
  [MeasurableSpace J] [MeasurableSpace D] [MeasurableSpace H]
  [BorelSpace J] [BorelSpace D] [BorelSpace H]
  {G : Geo J D H} (ok : G.OK)

public abbrev twin (K : Subgroup J) : Subgroup (I → J) :=
  Subgroup.pi univ (fun _ => K)

variable {K : Subgroup J}

omit [IsTopologicalGroup J] [T2Space J] [LocallyCompactSpace J] [SecondCountableTopology J]
  [MeasurableSpace J] [BorelSpace J] in
public lemma twin_co (h : IsCO K) : IsCO (twin K) := by
  exact ⟨isCompact_univ_pi (fun _ => h.isCompact),
    isOpen_set_pi finite_univ (fun _ _ => h.isOpen)⟩

variable [Nonempty D]
include ok

lemma finite_feet (hK : IsCO K) {r : ℝ} (hr : r < 1) :
    ∃ (n : ℕ) (a : Fin n → G.Foot),
      (∀ i, (a i).Reads K) ∧
      Pairwise (fun i j => Disjoint ((a i).tube K) ((a j).tube K)) ∧
      r / G.vol.real K ≤ ∑ i, (a i).area := by
  have := ok.prob
  obtain ⟨a,ra,-,d,-,e⟩ := ok.countable_tubes hK .univ (fun _ _ => rfl)
    _ (fun _ => univ_mem)

  let t n := ⋃ i : Fin n, (a i).tube K
  have mono : Monotone t := fun n m le => iUnion_subset fun i =>
    subset_iUnion (fun j : Fin m => (a j).tube K) (i.castLE le)
  have tt : ⋃ n, t n = univ := eq_univ_of_forall fun x => by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (e.symm.subset (mem_univ x))
    exact mem_iUnion.mpr ⟨i+1,mem_iUnion.mpr ⟨Fin.last i,hi⟩⟩
  have tend := tendsto_measure_iUnion_atTop (μ := G.μ) mono
  rw [tt,measure_univ] at tend
  have tendr : Tendsto (fun n => G.μ.real (t n)) atTop (𝓝 1) := by
    simpa [Measure.real,Function.comp_def] using (ENNReal.tendsto_toReal (by simp)).comp tend
  obtain ⟨n,hn⟩ := (tendr.eventually (lt_mem_nhds hr)).exists
  have r' (i : Fin n) := ra i
  have d' := fun (i j : Fin n) (h : i ≠ j) => d (Fin.val_injective.ne h)
  refine ⟨n, fun i => a i, r', fun i j => d' i j, ?_⟩
  rw [ok.union_area hK _ r' (fun i j => d' i j)]
  exact div_le_div_of_nonneg_right hn.le (ok.vol_pos hK).le


local instance : MulAction (I → J)ᵐᵒᵖ (I → D) := Plaque.piAction ..

omit [Nonempty D] in
lemma pair (hK : IsCO K) (a : G.Foot) (ha : a.Reads K) {T : Set H} (hT : IsCompact T) :
    ∃ C : Set D, IsCompact C ∧ ∀ g ∈ T, ∀ᶠ V in (𝓝 g).smallSets,
      ∀ Ω : Jordan G.ν, (Ω : Set H) ⊆ V → ∃ b : (G.pi I).Foot,
        b.Reads (twin K) ∧
        b.area = a.area * G.ν.real Ω ∧
        (∀ x ∈ b.tube (twin K), x L ∈ a.tube K ∧ ∀ i, x i ∈ C) ∧
        (∀ N ≤ K, ∀ x ∈ b.tube (twin N), ∃ j ∈ twin N, ∃ g ∈ Ω,
          G.Blur (G.shift ((op j • x) L) g) ((op j • x) R)) := by
  have := ok.isHaarMeasure
  obtain ⟨m,om,sub,read⟩ := ok.widen_reads hK ha
  let c : G.Foot := ⟨a.base,m⟩
  refine ⟨_,(((ok.small_tube hK c).compact).prod (hT.insert 1)).image ok.continuous_shift,
    fun g hg => ?_⟩

  obtain ⟨U,V,-,opV,subU,subV,safe⟩ := generalized_tube_lemma
    a.mask.isJordan.compact (isCompact_singleton (x := g))
    (om.preimage (continuous_mul.mul (continuous_const (y := g⁻¹))))
    (by rintro ⟨x,y⟩ ⟨hx,rfl : y = g⟩; simpa using sub hx)
  filter_upwards [eventually_smallSets_subset.mpr (opV.mem_nhds (subV rfl))] with W hW Ω hΩ
  obtain ⟨t,e,eq⟩ := joint G.ν a.mask Ω
  let b : (G.pi I).Foot := ⟨fun _ => a.base,t⟩
  have fst {h} (hh : h ∈ t) : h L ∈ a.mask := (e.subset hh).1
  have snd {h} (hh : h ∈ t) : (h L)⁻¹ * h R ∈ Ω := (e.subset hh).2
  let f (i : I) := if i.1 then g else 1
  have mem (i) {h} (hh : h ∈ t) : h i * (f i)⁻¹ ∈ m := by
    rcases i with ⟨(_|_),_⟩
    · simpa [f] using sub (subset_closure (fst hh))
    · have z : h L * ((h L)⁻¹ * h R) * g⁻¹ ∈ m :=
        safe (a := (_, _)) ⟨subU (subset_closure (fst hh)), hW (hΩ (snd hh))⟩
      simpa [f] using z
  have cm (i) : closure (t : Set _) ⊆ (fun h : I → H => h i * (f i)⁻¹) ⁻¹' closure (m : Set H) :=
    closure_minimal (fun _ hh => subset_closure (mem i hh))
      (isClosed_closure.preimage ((continuous_apply _).mul continuous_const))
  refine ⟨b,?_,eq,?_,?_⟩
  · rintro ⟨h,j,v⟩ ⟨hh,hj,-⟩ ⟨h',j',v'⟩ ⟨hh',hj',-⟩ e'
    have ee (i) : (h i * (f i)⁻¹,j i,v i) = (h' i * (f i)⁻¹,j' i,v' i) :=
      by
        apply read
        · exact ⟨cm i hh,hj i trivial,trivial⟩
        · exact ⟨cm i hh',hj' i trivial,trivial⟩
        · have hi : G.view a.base (h i,j i,v i) = G.view a.base (h' i,j' i,v' i) :=
            congrFun e' i
          simpa [ok.act] using congrArg (G.view · ((f i)⁻¹,1,1)) hi
    simp only [Prod.mk.injEq, mul_left_inj] at ee ⊢
    exact ⟨funext fun i => (ee i).1, funext fun i => (ee i).2.1, funext fun i => (ee i).2.2⟩
  · intro x hx
    obtain ⟨h,hh,j,hj,v,rfl⟩ := b.mem_tube.mp hx
    refine ⟨a.mem_tube.mpr ⟨_,fst hh,_,hj L trivial,v L,rfl⟩,fun i => ?_⟩
    refine ⟨(G.view a.base (h i * (f i)⁻¹,j i,v i), f i),
      ⟨subset_closure (c.mem_tube.mpr ⟨_,mem i hh,_,hj i trivial,v i,rfl⟩), ?_⟩,?_⟩
    · unfold f
      split
      · exact mem_insert_of_mem _ hg
      · exact mem_insert ..
    · change G.shift _ _ = G.view a.base (h i,j i,v i)
      simp [← ok.as_shift, ok.act]
  intro N _ x hx
  obtain ⟨h,hh,j,hj,v,rfl⟩ := b.mem_tube.mp hx
  refine ⟨j⁻¹, (twin N).inv_mem hj, _, snd hh, (v L)⁻¹ * v R, ?_⟩
  change G.blur (G.shift (op (j L)⁻¹ • G.view a.base (h L,j L,v L)) _) _ =
    op (j R)⁻¹ • G.view a.base (h R,j R,v R)
  simp [←ok.as_blur, ←ok.as_smul, ←ok.as_shift, ok.act,-MulOpposite.op_inv]

public lemma family (hK : IsCO K) {r : ℝ} (hr : r < 1) {T : Set H} (hT : IsCompact T) :
    letI := Plaque.piAction J D I
    ∃ C : Set D, IsCompact C ∧ ∀ g ∈ T, ∃ V ∈ 𝓝 g,
      ∀ Ω : Jordan G.ν, (Ω : Set H) ⊆ V →
      ∃ n, ∃ b : Fin n → (G.pi I).Foot,
        (∀ k, (b k).Reads (twin K)) ∧
        Pairwise (fun k l => Disjoint ((b k).tube (twin K)) ((b l).tube (twin K))) ∧
        (∀ k, ∀ x ∈ (b k).tube (twin K), ∀ i, x i ∈ C) ∧
        (∀ k, ∀ N ≤ K, ∀ x ∈ (b k).tube (twin N), ∃ j ∈ twin N, ∃ g ∈ Ω,
          G.Blur (G.shift ((op j • x) L) g) ((op j • x) R)) ∧
        r * G.ν.real Ω * G.vol.real K ≤
          (G.pi I).μ.real (⋃ k, (b k).tube (twin K)) := by
  obtain ⟨n,a,read,d,rle⟩ := finite_feet ok hK hr
  choose C cC ev using fun k => pair ok hK (a k) (read k) hT
  refine ⟨⋃ k, C k, isCompact_iUnion cC, fun g hg => ?_⟩
  obtain ⟨V,nV,w⟩ := eventually_smallSets.mp (eventually_all.mpr (fun k => ev k g hg))
  refine ⟨V,nV,fun Ω hΩ => ?_⟩
  choose b rb area sub adjust' using fun k => w V Subset.rfl k Ω hΩ

  have dj := fun k l (ne : k ≠ l) =>
    disjoint_left.mpr fun x hk hl => disjoint_left.mp (d ne) (sub k x hk).1 (sub l x hl).1
  refine ⟨n,b,rb,fun k l => dj k l,fun k x hx i =>
    mem_iUnion.mpr ⟨k,(sub k x hx).2 i⟩, adjust', ?_⟩
  have v := twin_co hK
  have := ok.vol_isHaarMeasure
  have vol : (G.pi I).vol.real (twin K : Set (I → J)) = (G.vol.real K)^2 := by
    change (Measure.pi (fun _ : I => G.vol)).real (Set.pi Set.univ (fun _ => (K : Set J))) = _
    simp [Measure.real,Measure.pi_pi]
  have eq := (ok.pi I).union_area v b rb (fun k l => dj k l)
  rw [eq_div_iff ((ok.pi I).vol_pos v).ne',vol] at eq
  rw [←eq]
  simp_rw [area]
  rw [← Finset.sum_mul]
  calc
    _ = r / G.vol.real K * G.ν.real Ω * (G.vol.real K)^2 := by
      have := ok.vol_pos hK
      field_simp
    _ ≤ _ := by gcongr

end OAI.NumberTheory.Langlands.LatticeModifications.Hem
