module

public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Guard
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoTransversal
import OAI.NumberTheory.Langlands.Jordan.Subdivision

/-!
# Guarding the cusp

One can guard larger compacts by adding stalls at small cost,
the cost proxy here being product area.

At a level subgroup quiet for the sketch, tile all labels by
a locally finite family of footprints with finite total area.
For each footprint needed in the cusp, use that first mask and a
large common second mask (so that the ports need not be inside).
Subdivide to ensure the chart property needed at the daylight level;
total product area is small.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type}

namespace Anchor
open Filter
variable {a : S.QuakeShape}

open MGL FieldSetup Tags.String _root_.Topology

variable {b : Banner l a} {n : Bower l a} {Ω : Plaque S}
  {v : I → Venue l (fun _ => a)} {ι : Type}
variable {m : Mode n}

open Set _root_.MeasureTheory

def Portico.bill (p : Portico S) : ℝ := area p.U * area p.V

variable [HaveLocale]

namespace Banner

open Topology.Langlands

variable (b)

/-- All cells of a sufficiently fine partition read. -/
lemma eventually_reads (d : AutoSpace S.n F) (P : Plaque S) :
    ∀ᶠ w : Finpartition P in atBot, ∀ q ∈ w.parts, Blot.Reads ⟨b.w,q,d⟩ b.root := by
  choose V hd r using b.local_reads (isCompact_singleton (x := d))
  filter_upwards [Jordan.eventually_small P V (fun x _ => hd x)] with w hw
  intro q hq
  obtain ⟨x,-,s⟩ := hw q hq
  exact r x d rfl q s


open scoped Pointwise

omit [HaveLocale] in
private lemma bill_eq (x : l.geometry.Foot) {Q : Plaque S} (w : Finpartition Q) :
    (∑ j : w.parts, (Portico.bill (S := S) ⟨x.base,x.mask,j⟩)) = x.area * area Q := by
  have eq : (∑ j : w.parts, area j.val) = area Q :=
    (Finset.sum_attach _ area).trans ((Jordan.maskAdd_real _).sum_parts w)
  simp only [Portico.bill, ← Finset.mul_sum, eq]
  have : area (S := S) x.mask = x.area := rfl
  rw [this]

private lemma cheap_ports {K : Subgroup l.J} (hK : IsCO K)
    {W : Set (Offset S.n F)} (hW : IsCompact W) {ε : ℝ} (he : 0 < ε) :
    ∃ C : Set (AutoSpace S.n F), IsCompact C ∧ ∀ C', IsCompact C' →
      ∃ (β : Type) (_ : Fintype β) (P : β → Portico S),
      (∀ i, b.Reads (P i)) ∧
      ∑ i, (P i).bill ≤ ε ∧
      ∀ e ∈ C' \ C, ∀ g ∈ W, ∃ i, ∃ u ∈ (P i).U, u*g ∈ (P i).V ∧
        ∃ j ∈ K, ∃ h, e = l.view (P i).d (u,j,h) := by
  classical
  obtain ⟨J,cJ,hJ⟩ := exists_compact_mem_nhds (1 : Offset S.n F)
  obtain ⟨Q,-,inQ,-⟩ := Jordan.exists_between (Offset.Haar S.n F S.b)
    (cJ.mul hW) isOpen_univ (subset_univ _)
  have nn : 0 ≤ area Q := measureReal_nonneg
  choose U hU loc using fun d =>
    b.local_reads (isCompact_singleton (x := d)) 1
  let := l.action
  have ok := l.geometry_OK
  obtain ⟨z,reads,inU,dj,lf,cover⟩ := ok.countable_tubes hK .univ
    (fun _ _ => rfl) (fun d => U d ∩ J) (fun d => inter_mem (hU d) hJ)
  let fee (s : Finset ℕ) := (∑ i ∈ s, (z i).area) * area Q
  have bd : BddAbove (range fee) := by
    refine ⟨(l.geometry.μ.real univ / l.geometry.vol.real K) * area Q, ?_⟩
    rintro _ ⟨s,rfl⟩
    have := ok.prob
    apply mul_le_mul_of_nonneg_right _ nn
    rw [← Finset.sum_attach, Finset.attach_eq_univ,
      ok.union_area hK (fun i : s => z i) (fun _ => reads _)
        (fun _ _ ne => dj (Subtype.coe_injective.ne ne))]
    exact div_le_div_of_nonneg_right (measureReal_mono (subset_univ _)) measureReal_nonneg
  obtain ⟨S₀,h₀⟩ := exists_lt_of_lt_ciSup (f := fee) (sub_lt_self _ he)
  have tail (s) (ds : Disjoint S₀ s) : fee s ≤ ε := by
    have h := le_ciSup bd (S₀ ∪ s)
    rw [show fee (S₀ ∪ s) = fee S₀ + fee s by
      unfold fee; rw [Finset.sum_union ds, add_mul]] at h
    linarith
  refine ⟨⋃ i ∈ S₀, closure ((z i).tube K),
    S₀.finite_toSet.isCompact_biUnion (fun i _ => (ok.small_tube hK (z i)).compact), ?_⟩
  intro C hC
  have fint := lf.finite_nonempty_inter_compact hC
  let s := fint.toFinset \ S₀
  choose w hw using fun d => (b.eventually_reads d Q).exists
  let β := Σ i : s, (w (z i).base).parts
  refine ⟨β, inferInstance,
    fun ij => ⟨(z ij.1).base,(z ij.1).mask,ij.2⟩,
    fun ij => ⟨loc _ _ rfl _ (fun _ hu => (inU _ hu).1), hw _ _ ij.2.2⟩, ?_, ?_⟩
  · apply le_trans _ (tail s Finset.disjoint_sdiff)
    unfold β at *
    rw [Fintype.sum_sigma]
    unfold fee
    rw [← Finset.sum_attach s, Finset.attach_eq_univ, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    exact (bill_eq (l := l) (z i) (w (z i).base)).le
  · intro e he g hg
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cover.symm ▸ mem_univ e)
    have si : i ∈ s := Finset.mem_sdiff.mpr
      ⟨fint.mem_toFinset.mpr ⟨e,hi,he.1⟩,
       fun h => he.2 (mem_iUnion₂.mpr ⟨i,h,subset_closure hi⟩)⟩
    obtain ⟨u,hu,j,hj,h,eq⟩ := (z i).mem_tube.mp hi
    have v : u*g ∈ Q := inQ (mul_mem_mul (inU i (subset_closure hu)).2 hg)
    obtain ⟨q,⟨wq,mq⟩,-⟩ := Jordan.mem_part (w (z i).base) v
    exact ⟨⟨⟨i,si⟩,q,wq⟩,u,hu,mq,j,hj,h,eq.symm⟩

end Banner

namespace Sketch

variable (r : Sketch m) (b)

/-- There is a compact C outside which we can guard larger compacts cheaply. -/
lemma cheap (eq : b.root = n.ref)
    {W : Set (Offset S.n F)} (hW : IsCompact W) {ε : ℝ} (he : 0 < ε) :
    ∃ C : Set (AutoSpace S.n F), IsCompact C ∧ ∀ C', IsCompact C' →
    ∀ {I} {U : UFrame I} {v : I → Venue l (fun _ => a)}, b.Timed m r.H U v →
      ∃ (β : Type) (_ : Fintype β) (s : β → b.Stall v),
        (∀ i, (s i).Valid U) ∧ ∑ i, (s i).port.bill ≤ ε ∧ r.Guard U (C' \ C) W s := by
  classical
  obtain ⟨K,hK,quiet⟩ := r.exists_quiet
  have d : 0 < ε / (Fintype.card r.list + 1 : ℝ) := by positivity
  obtain ⟨C,c,cheap⟩ := b.cheap_ports hK hW d
  refine ⟨C,c,?_⟩
  intro C' c' I U v tim
  obtain ⟨β,_,P,reads,fee,lights⟩ := cheap C' c'
  let s : r.list × β → b.Stall v :=
    fun (t,i) => ⟨P i, fun _ => some (t.val _)⟩
  refine ⟨_,inferInstance,s,?_,?_,?_⟩
  · rintro ⟨t,i⟩
    exact ⟨reads i,(r.good _ t.2).nears r.pos r.margin eq tim (s := s (t,i))
      (Eventually.of_forall fun _ => ⟨_,rfl,Synch.refl _⟩)⟩
  · rw [Fintype.sum_prod_type]
    change ∑ _t : r.list, (∑ i, (P i).bill) ≤ _
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    apply (mul_le_mul_of_nonneg_left fee (by positivity)).trans
    apply (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) d.le).trans
    rw [mul_div_cancel₀ _ (by positivity)]
  · filter_upwards [tim] with i hi
    intro t ht e h g hg
    obtain ⟨k,u,hu,hg',j,hj,x,e₀⟩ := lights e h g hg
    exact ⟨(⟨t,ht⟩,k),_,rfl,u,hu,hg',j,x,e₀,quiet j hj t ht _ hi _ (Synch.refl _)⟩

end Sketch
end Anchor
end OAI.NumberTheory.Langlands.LatticeModifications
