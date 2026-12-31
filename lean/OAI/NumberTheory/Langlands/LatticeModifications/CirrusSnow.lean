module
public import OAI.NumberTheory.Langlands.Plaques.Overcast
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Tail
import OAI.NumberTheory.Langlands.Plaques.Curtain

/-!
# Snow: patching up with a curtain

The curtain theorem lets us convert each of countably many root purchases
on the Q side to (countably many) root purchases on the P side. Here we
run them through the canvas. Since we only need Q sales at countably
many precisions, we can even use one shadow for *all* of them.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Set Filter Topology MulOpposite Sampling

variable {J D X : Type} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]
variable {P Q : Plaques J D}

/-- Mass of the plaque divided by its level volume. -/
def PlaqueRoot.fee (v : Subgroup J → ℝ) (r : PlaqueRoot P) :=
  P.μ r.S / v r.K

namespace Campaign.Cirrus

/-- Every occurrence of `r` at the chosen shadow is ferried to one
of our purchased roots. -/
def Ferry (v : Subgroup J → ℝ) (y : P.Stone → Q.Stone) (r : PlaqueRoot Q) (t : ℝ) :=
  ∃ ride : ℕ → PlaqueRoot P,
    (∀ i, (ride i).K = r.K) ∧
    Budget (fun i => (ride i).fee v) (r.fee v + t) ∧
    ∀ a g, g ∈ r.occ (y a) → ∃ i, g ∈ (ride i).occ a

/-- Booth attempt: exact same challenge class at each chosen shadow. -/
def mist (Y : Booth Q X) (y : P.Stone → Q.Stone) : Booth P X where
  ball := Y.ball
  safe _ _ _ := True
  tape a := Y.tape (y a)

theorem ferries [IsTopologicalGroup J] [TopologicalSpace.SeparableSpace J]
    (h : P.Overcast Q) (T : P.Probes) (v : Subgroup J → ℝ) (hv : ∀ K, 0 ≤ v K)
    {R : Type} [Countable R] (r : R → PlaqueRoot Q) (t : R → ℝ) (ht : ∀ i, 0 < t i) :
    ∃ y : P.Stone → Q.Stone, (∀ a, Plaques.Shadows T a (y a)) ∧
      ∀ i, Ferry v y (r i) (t i) := by
  have can (i) : ∃ e > 0,
      (Q.μ (r i).S + e) / v (r i).K ≤ (r i).fee v + t i := by
    have c : Continuous (fun x => (Q.μ (r i).S + x) / v (r i).K) :=
      (continuous_const.add continuous_id).div_const _
    refine Eventually.exists (f := 𝓝[>] (0 : ℝ)) (Eventually.and self_mem_nhdsWithin
      (c.continuousWithinAt.eventually (ge_mem_nhds ?_)))
    simpa [PlaqueRoot.fee] using ht i
  choose ε ep ee using can
  obtain ⟨c⟩ := h.curtain T r ε ep
  choose y sh pay using c.covers
  refine ⟨y,sh, fun i => ?_⟩
  let b (n) : PlaqueRoot P := {
    K := (r i).K
    compactK := (r i).compactK
    openK := (r i).openK
    S := c.bill i n
    large := c.large i n
    fixed := c.fixed i n
  }
  refine ⟨b,fun _ => rfl,fun s => ?_, fun a g => pay a i g⟩
  change ∑ n ∈ s, P.μ (c.bill i n) / v (r i).K ≤ _
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv]
  exact (div_le_div_of_nonneg_right (c.budget i s) (hv _)).trans (ee i)

set_option backward.isDefEq.respectTransparency.types false in
private lemma cells {σ : ℕ → Type} {f : Sigma σ → ℝ} {c : ℝ}
    (g : ℕ → ℝ) (sum : ∀ n, ∑ i ∈ Finset.range n, g i ≤ c)
    (h : ∀ i, Budget (fun x => f ⟨i,x⟩) (g i)) : Budget f c := by
  classical
  intro s
  let t (i : ℕ) := s.preimage (Sigma.mk i) (by intro x hx y hy e; simpa using e)
  let n := s.sup Sigma.fst + 1
  have he : s = (Finset.range n).sigma t := by
    ext ⟨i,x⟩
    simp only [t,Finset.mem_sigma,Finset.mem_preimage,Finset.mem_range]
    exact ⟨fun hx => ⟨Nat.lt_succ_of_le (Finset.le_sup (f := Sigma.fst) hx),hx⟩, And.right⟩
  rw [he, Finset.sum_sigma]
  exact (Finset.sum_le_sum fun i _ => h i _).trans (sum n)

variable {v : Subgroup J → ℝ} {y : P.Stone → Q.Stone} {Y : Booth Q X}
  {F : Type} {bounded : Set D → Prop} {area : F → ℝ}
  {ok good : Bill X D F → Prop} {c : ℝ}

open Plaques.Cirrus in
private lemma buy
    (canvas : Canvas (mist Y y) bounded (PlaqueRoot.fee v) area ok good c)
    {t : ℝ} (ht : 0 < t)
    {r : PlaqueRoot Q} (ride : Ferry v y r (t/2)) (s : Finset X) :
    ∃ L : Manifest (Packet D F),
      (∀ b, (L b).sel.Nonempty) ∧
      (∀ b, ∀ x ∈ s, ok ⟨L b, x⟩) ∧
      Budget (fun b => area (L b).foot) (r.fee v + t) ∧
      ∀ a g, g ∈ r.occ (y a) →
        ∃ z : PlaqueRoot P, z.K = r.K ∧ g ∈ z.occ a ∧ Charts bounded z L := by
  classical
  obtain ⟨z,k,sum,cover⟩ := ride
  choose l sel valid chart spent _ using fun i =>
    canvas (z i) s (fun _ _ _ _ => trivial) (postage (t/2) i)
      (by unfold postage; positivity)
  let L : Manifest (Packet D F) := {
    Id := Σ i, (l i).Id
    atId := fun ⟨i,b⟩ => l i b
  }
  refine ⟨L,fun ⟨i,b⟩ => (sel i b).2,fun ⟨i,b⟩ => valid i b,?_, ?_⟩
  · refine cells (fun i => (z i).fee v + postage (t/2) i) (fun n => ?_) spent
    rw [Finset.sum_add_distrib]
    linarith [sum (Finset.range n), postage_le (half_pos ht) n]
  intro a g active
  obtain ⟨i,hg⟩ := cover a g active
  refine ⟨_,k i,hg, fun u hu => ?_⟩
  obtain ⟨p,cp⟩ := chart i u hu
  refine ⟨p.image (Sigma.mk i), fun x hx => ?_⟩
  obtain ⟨k,hk,b,hb,h⟩ := cp x hx
  exact ⟨k,hk,⟨i,b⟩,Finset.mem_image_of_mem _ hb,h⟩

/-- A manifest through countably many canvas purchases. Take in one
patrol; substitute each root using a ferry; buy patches for each
substitute root; thus exhibit a dispatch. -/
theorem snow [SMul J X]
    (canvas : Canvas (mist Y y) bounded (PlaqueRoot.fee v) area ok good c)
    {ξ d j : ℝ} {L : Patrol Q X} (sv : Y.Served ξ c d j L)
    {t : ℝ} (ht : 0 < t) (ride : ∀ i, Ferry v y (L.plaque i) (t/2)) :
    ∃ M : DispatchList X D F,
      Dispatch (mist Y y) bounded ξ c d j M ∧
      (∀ i, (M i).sel.Nonempty) ∧ (∀ i, ok (M i)) ∧
      Budget (fun i => area (M i).foot) (L.total fun r => r.fee v + t) := by
  choose l sel valid cost chart using fun i => buy canvas ht (ride i) (L.trial i)
  let M : DispatchList X D F := {
    Id := Σ i, Σ _ : L.trial i, (l i).Id
    atId := fun ⟨i,x,b⟩ => ⟨l i b,x⟩
  }
  refine ⟨M, ?_, fun ⟨i,_,b⟩ => sel i b, fun ⟨i,x,b⟩ => valid i b x x.2, ?_⟩
  · constructor
    intro a high tape eligible lo low
    have hits := sv.finds (y a) high tape eligible low
    unfold Patrol.Finds at hits
    obtain ⟨i,g,hg,coset⟩ := hits.coset
    obtain ⟨z,kz,hz,charts⟩ := chart i a g hg
    refine ⟨z,L.trial i,l i,charts,fun b x hx => ⟨⟨i,⟨x,hx⟩,b⟩,rfl⟩,g,hz, ?_⟩
    rw [kz]
    intro k hk
    obtain ⟨-,x,hx,nice⟩ := coset k hk
    exact ⟨x,hx,trivial,nice.1.trans_le lo,nice.2⟩
  · unfold Patrol.total
    apply Budget.sigma _ le_rfl
    intro i
    exact Budget.sigma (fun _ => (L.plaque i).fee v + t) (by simp [mul_add]) (fun _ => cost i)

end Campaign.Cirrus

namespace Campaign.Cirrus
variable [SMul J X] {Y : Booth Q X} {V : ℝ → Prop}
  {v : Subgroup J → ℝ} {n : ℕ} {ω : ℝ}

private lemma coupon (sell : Y.Sellable V (PlaqueRoot.fee v) n ω)
    (μ : ℝ) (pos : 0 < μ) :
    ∃ (c d j : ℝ) (L : Patrol Q X) (t : ℝ),
      μ⁻¹ ≤ c ∧ c < d ∧ V c ∧ V d ∧ 0 < j ∧ 0 < t ∧
      Y.Served μ c d j L ∧
      L.total (fun r => r.fee v + t) ≤ (ω + μ) / j^n := by
  obtain ⟨ε,e,s⟩ := Port.slack (lt_add_of_pos_right ω pos)
  obtain ⟨c,d,low,cd,cv,dv,sold⟩ := sell μ pos ε e μ⁻¹
  obtain ⟨j,jp,L,cost,sv⟩ := (eventually_mem_nhdsWithin.and sold).exists
  have jp : 0 < j := jp
  have cont : Continuous fun t => L.total (fun r => r.fee v + t) := by
    unfold Patrol.total; fun_prop
  refine ⟨c,d,j,L, ?_⟩
  have less : L.total (fun r => r.fee v + 0) < (ω + μ) / j^n := by
    simpa [lt_div_iff₀' (pow_pos jp n)] using cost.trans_lt s
  obtain ⟨t,pt,pass⟩ := (eventually_mem_nhdsWithin.and
    ((cont.continuousWithinAt (s := Ioi 0)).eventually (ge_mem_nhds less))).exists
  exact ⟨t,low.le,cd,cv,dv,jp,pt,sv,pass⟩

/-- For the given observations, choose shadows so that mist (using those
same shadows) sells dispatches within budget, under any crew and canvas. -/
theorem hail [IsTopologicalGroup J] [TopologicalSpace.SeparableSpace J]
    (h : P.Overcast Q) (T : P.Probes)
    (hv : ∀ K, 0 ≤ v K)
    (sell : Y.Sellable V (PlaqueRoot.fee v) n ω) :
    ∃ y : P.Stone → Q.Stone, (∀ a, Plaques.Shadows T a (y a)) ∧
      ∀ {F : Type} (p : Port P X F) {area ok good},
        p.booth = mist Y y → p.depth = V →
        (∀ b, ok b → p.honest b) →
        (∀ c, Canvas p.booth p.bounded (PlaqueRoot.fee v) area ok good c) →
        p.Sells area n ω := by
  choose c d j L t low lt vc vd jp tp sv cost using
    fun q : {q : ℚ // 0 < (q : ℝ)} => coupon sell q.val q.property
  obtain ⟨y,sh,ride⟩ := ferries h T v hv
    (fun b : Σ q, (L q).Root => (L b.1).plaque b.2)
    (fun b => t b.1 / 2) (fun _ => half_pos (tp _))
  refine ⟨y,sh, ?_⟩
  intro F p area ok good eq dep honest canvas μ pos cap gap
  rw [eq] at canvas
  obtain ⟨r,rp,small⟩ := exists_rat_btwn (lt_min pos (sub_pos.mpr gap))
  let q : {q : ℚ // 0 < (q : ℝ)} := ⟨r,rp⟩
  obtain ⟨M,dis,sel,valid,budget⟩ :=
    snow (canvas _) (sv q) (tp q) (fun i => ride ⟨q,i⟩)
  have safe i : Safe p.booth (c q) (M i).sel (M i).x := by
    rw [eq]; intro _ _; trivial
  have cleared : p.Cleared r r (c q) (d q) (j q) M := {
    ξ_pos := rp
    ξ_le := le_rfl
    low := low q
    lt := lt q
    c_depth := dep ▸ vc q
    d_depth := dep ▸ vd q
    j_pos := jp q
    dispatch := eq ▸ dis
    safe := safe
    sel := sel
    honest := fun i => honest _ (valid i)
  }
  obtain ⟨rm,rc⟩ := lt_min_iff.mp small
  refine ⟨_,_,_,_,M,cleared.weaken rm.le, fun s => (budget s).trans ((cost q).trans ?_)⟩
  apply div_le_div_of_nonneg_right _ (pow_pos (jp q) n).le
  exact (lt_sub_iff_add_lt'.mp rc).le

end Campaign.Cirrus
end OAI.NumberTheory.Langlands.LatticeModifications
