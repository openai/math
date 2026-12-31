module

public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.TapeScale

/-!
# Local Lipschitz continuity of the matrix volume

Each Hermitian parameter has a realization at bounded cost per unit norm:
sum realizations in a finite basis of directions, both signs.
Adding a parameter D can then increase volume only in proportion to allowed
width increases bounded by the same constant times ‖D‖.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.VTape

open ArithmeticIntersections Filter Topology TimeGroup
open scoped Ac

variable {R : Arith} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [Arith.Ambient R]

open Ctx
open Arith hiding width
open scoped Analysis.Langlands.Frobenius

open MatrixVolume
open scoped BlockNorm
variable {ι : Type} {S : Finset ι} {P Q : ι → ι → LProfile G}
  {k w : ι → ℝ}
variable {κ : Type}

open Finset
open scoped NNReal

private lemma cone_bound {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (cheap : X → ℝ → Prop) (hex : ∀ x, ∃ b, cheap x b)
    (mono : ∀ {x b b'}, cheap x b → b ≤ b' → cheap x b')
    (add : ∀ {x y b b'}, cheap x b → cheap y b' → cheap (x + y) (b + b'))
    (scale : ∀ {x b}, cheap x b → ∀ s : ℝ, 0 ≤ s → cheap (s • x) (s*b)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x, cheap x (c * ‖x‖) := by
  have hz : cheap 0 0 := by
    obtain ⟨b,hb⟩ := hex 0
    simpa using scale hb 0 le_rfl
  have both (x) : ∃ b, 0 ≤ b ∧ cheap x b ∧ cheap (-x) b := by
    obtain ⟨b,hb⟩ := hex x
    obtain ⟨c,hc⟩ := hex (-x)
    exact ⟨max 0 (max b c),le_max_left ..,mono hb (le_max_of_le_right (le_max_left ..)),
      mono hc (le_max_of_le_right (le_max_right ..))⟩

  let v := Module.finBasis ℝ X
  choose b hn bp bm using fun i => both (v i)
  let L := fun i => (v.coord i).toContinuousLinearMap
  let C := fun i => ‖L i‖ * b i
  refine ⟨∑ i, C i, sum_nonneg (fun i _ => mul_nonneg (norm_nonneg _) (hn i)), fun x => ?_⟩
  have gen (i) : cheap (v.repr x i • v i) (C i * ‖x‖) := by
    let s := v.repr x i
    have : cheap (s • v i) (|s| * b i) := by
      rcases le_total 0 s with hs|hs
      · rw [abs_of_nonneg hs]
        exact scale (bp i) s hs
      · rw [abs_of_nonpos hs]
        simpa using scale (bm i) (-s) (neg_nonneg.mpr hs)
    refine mono this ?_
    dsimp only [C]
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right ((L i).le_opNorm x) (hn i)
  have iter (T) : cheap (∑ i ∈ T, v.repr x i • v i) (∑ i ∈ T, C i * ‖x‖) := by
    induction T using Finset.induction with
    | empty => simpa using hz
    | insert i T hi ih =>
      rw [sum_insert hi,sum_insert hi]
      exact add (gen i) ih
  simpa [v.sum_repr, sum_mul] using iter univ

section
omit [T2Space G] [SecondCountableTopology G]

private lemma cost_add (i : ι) : cost S (P+Q) i = cost S P i + cost S Q i := by
  simp [cost,LProfile.moment_add,sum_add_distrib]

lemma cost_smul (c : ℝ≥0) (i : ι) : cost S (c • P) i = c * cost S P i := by
  simp [cost,mul_sum]

lemma width_add {n : ℕ} (a : ℝ) (D E : Sq n ι) (i : ι) :
    width a (D + E) i = width a D i + width a E i := by simp [width,mul_add]

lemma width_smul {n : ℕ} (a c : ℝ) (D : Sq n ι) (i : ι) :
    width a (c • D) i = c * width a D i := by simp [width]; ring

namespace Presents
variable {p : TimeMode G} {W : LProfile G → Prop} {D E : Sq p.dim ι}
  (hp : Presents p W S P D)
include hp

lemma add (hq : Presents p W S Q E) (hw : ExactWaves p W) :
    Presents p W S (P+Q) (D+E) where
  toSymEdges := hp.toSymEdges.add hq.toSymEdges
  wave i hi j hj := hw.add (hp.wave i hi j hj) (hq.wave i hi j hj)
  coord i hi j hj hn := by simp [LProfile.coord_add,hp.coord i hi j hj hn,hq.coord i hi j hj hn]

lemma smul (hw : ExactWaves p W) (c : ℝ≥0) :
    Presents p W S (c • P) ((c : ℝ) • D) where
  toSymEdges := hp.toSymEdges.smul c
  wave i hi j hj := hw.smul _ (hp.wave i hi j hj)
  coord i hi j hj hn := by simp [LProfile.coord_smul,hp.coord i hi j hj hn]

end Presents
end

namespace Model

variable {t : VTape R G} {p : TimeMode G} {W : LProfile G → Prop} {a : ℝ}
  (h : Model t p W a)
include h

variable [Fintype ι]

lemma present_bound :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ D : Sq p.dim ι, Herm p.alg D →
      ∃ P, Presents p W univ P D ∧ ∀ i, width a D i + cost univ P i ≤ c * ‖D‖ := by
  let f := fun (x : MatrixVolume.space p.alg ι) (b : ℝ) =>
    ∃ P, Presents p W univ P x ∧ ∀ i, width a x.val i + cost univ P i ≤ b
  have main : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, f x (c * ‖x‖) := by
    refine cone_bound f ?_ ?_ ?_ ?_
    · intro x
      obtain ⟨P,hp⟩ := h.present (S := univ) (herm x)
      obtain ⟨b,hb⟩ := (Set.finite_range (fun i => width a x.val i + cost univ P i)).bddAbove
      exact ⟨b,P,hp,fun i => hb ⟨i,rfl⟩⟩
    · rintro _ _ _ ⟨_,hp,bp⟩ le
      exact ⟨_,hp,fun i => (bp i).trans le⟩
    · rintro _ _ _ _ ⟨_,hp,bp⟩ ⟨_,hq,bq⟩
      refine ⟨_,hp.add hq h.toExactWaves, fun i => ?_⟩
      rw [Submodule.coe_add,width_add,cost_add,add_add_add_comm]
      exact add_le_add (bp i) (bq i)
    · rintro _ _ ⟨_,hp,bp⟩ s hs
      refine ⟨_,hp.smul h.toExactWaves ⟨s,hs⟩,fun i => ?_⟩

      erw [Submodule.coe_smul_of_tower,width_smul,cost_smul]
      simpa only [mul_add] using! mul_le_mul_of_nonneg_left (bp i) hs
  obtain ⟨c,hc,hb⟩ := main
  exact ⟨c,hc,fun D hD => hb hD.vec⟩

variable [ChargeTensorAPI] {D E : Sq p.dim ι}

lemma add_bound (hp : Presents p W univ P D) (hq : Presents p W univ Q E)
    {b : ℝ} (hb : ∀ i, width a E i + cost univ Q i ≤ b) :
    h.V.v (D + E) ≤ t.vol univ (fun i => width a D i + b) P := by
  rw [h.V_eq (hp.add hq h.toExactWaves)]
  unfold vol
  refine (h.rank_antitone (Q := P) ?_).trans (h.rank_mono hp.toSymEdges ?_)
  · intro i _ j _ z
    exact le_add_of_nonneg_right ((Q i j).nonneg z)
  · intro i _
    simp only [Pi.add_apply,width_add,cost_add]
    linarith [hb i]

lemma lipschitz : LocallyLipschitzOn {D | Herm p.alg D} (h.V.v : Sq p.dim ι → ℝ) := by
  classical
  obtain ⟨c,hc,rep⟩ := h.present_bound (ι := ι)
  intro x _
  let r := ‖x‖ + 1
  let S := {D : Sq p.dim ι | Herm p.alg D} ∩ {D | ‖D‖ < r}
  let b (_ : ι) := c*r + c*(r+r)
  let L i := ∏ j ∈ univ.erase i, max (b j) 0
  let K : ℝ≥0 := ⟨∑ i, c * L i, sum_nonneg fun _ _ =>
    mul_nonneg hc (prod_nonneg fun _ _ => le_max_right ..)⟩
  have est (D) (hD : D ∈ S) (E) (hE : E ∈ S) :
      h.V.v E - h.V.v D ≤ K * ‖E - D‖ := by
    obtain ⟨P,hp,cost⟩ := rep D hD.1
    obtain ⟨Q,hq,bq⟩ := rep (E-D) (Herm.sub hE.1 hD.1)
    have hb i : width a D i + c * ‖E-D‖ ≤ b i :=
      add_le_add ((le_add_of_nonneg_right cost_nonneg).trans ((cost i).trans
        (mul_le_mul_of_nonneg_left (le_of_lt hD.2) hc)))
        (mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans
          (add_le_add (le_of_lt hE.2) (le_of_lt hD.2))) hc)
    have ha := h.add_bound hp hq bq
    rw [add_sub_cancel] at ha
    rw [h.V_eq hp]

    have hn : 0 ≤ c * ‖E-D‖ := by positivity
    refine (sub_le_sub ha le_rfl).trans
      ((h.vol_sub_bound hp.toSymEdges (fun i _ => hb i)
        (fun i _ => (le_add_of_nonneg_right hn).trans (hb i))).trans ?_)
    change _ ≤ (∑ i, c * L i) * _
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [add_sub_cancel_left,max_eq_left hn,mul_right_comm]
  refine ⟨K,S,inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds ?_),
    LipschitzOnWith.of_dist_le_mul ?_⟩
  · exact (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp [r])
  · intro D hd E he
    rw [Real.dist_eq,dist_eq_norm]
    exact abs_sub_le_iff.mpr ⟨est _ he _ hd,by rw [norm_sub_rev]; exact est _ hd _ he⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Model
