module

public import OAI.NumberTheory.Langlands.LatticeModifications.PointLease
import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Title

/-!
# The raw price of a point box

For a single depth (sequence), sparse lists give exactly the lease
revenue. Reformulate as an upper bound uniform in all lists of any
fixed cost, and approximation from below by one list at fixed cost.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open Filter
open scoped Ac Topology

variable {I : Type} [GenericKit.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]

namespace PointJob

variable {V : ∀ i, FB (C i)} (P : PointJob C V)

/-- Revenue at `j` for requests of depth `D`. Normalize by depth. -/
structure RawQuote (U : UFrame I) (D : I → ℝ) (j R : ℝ) : Prop where
  positive : P.Positive U
  depth_pos : ∀ᶠ i in U.f, 0 < D i
  bounded : ∃ k, ∀ᶠ i in U.f, P.mass i ≤ k * P.unit i
  upper (K) {ε : ℝ} : 0 < ε → ∀ᶠ i in U.f, ∀ s, P.Offers i (D i) K s →
    rk (bid (j * D i) s) ≤ (R + ε) * P.unit i * D i
  lower {ε : ℝ} : 0 < ε → ∃ K > 0, ∀ᶠ i in U.f, ∃ s,
    P.Offers i (D i) K s ∧ (R - ε) * P.unit i * D i ≤ rk (bid (j * D i) s)

end PointJob

namespace Lease

variable {sites : I → Type} {U : UFrame I} {c : Capsule C sites}
    {hc : c.Valid U} {L : Lease c} {v : Viewport U} {d j : ℝ}

open Classical in
private lemma pull_offer (i) {K s} (h : L.job.Offers i d K s) :
    ∃ f : Finset (sites i), f.card * c.mass i ≤ K * c.unit i ∧
      (∀ x ∈ f, x ∈ L.area i d) ∧ f.image (c.cut i) = s := by
  have ex (a : s) : ∃ x ∈ L.area i d, c.cut i x = a.1 := h.1 a.2
  choose g hg cut using ex
  refine ⟨s.attach.image g, ?_, ?_, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (Finset.card_image_le.trans Finset.card_attach.le)) (c.mass_pos i).le) h.2
  · intro x hx
    obtain ⟨a,-,rfl⟩ := Finset.mem_image.mp hx
    exact hg a
  · simp only [Finset.image_image, Function.comp_def, cut]
    ext
    simp

variable [Serre.Available.{0}]

private lemma quote_parcel (hc : c.Valid U) (v : Viewport U) {f : LotList sites}
    (hf : c.Affordable U f) (d j : ℝ) :
    Tendsto (fun i => rk (PointJob.bid (j*(v.width i*d)) (pool c f i)) /
      (v.width i*d) / c.unit i) U.f (𝓝 (rk (c.parcel v f (j*d)) / d)) := by
  refine (((hf.shows hc v (j*d)).tendsto).div_const d).congr' ?_
  filter_upwards [v.wide (j*d)] with i w
  have eq : v.width i * (j*d) = j*(v.width i*d) := by ring
  rw [eq] at w
  rw [parcelRaw_eq _ _ _ _ _ _ eq w, Sb.rk_eq, (len _).sb_push_monic (monic_up ..)]
  change _ / (v.width i * c.unit i) / d = _
  rw [Sb.rk_eq]
  ring

lemma HasBox.rawQuote [U.CI] (h : L.HasBox hc v d j) (hd : 0 < d) :
    L.job.RawQuote U (fun i => v.width i * d) j (rk (L.box hc v d j) / d) where
  positive := L.positive _
  depth_pos := .of_forall fun i => mul_pos (v.width_pos i) hd
  bounded := hc.mass_le
  upper K ε he := by
    classical
    let X := rk (L.box hc v d j) / d + ε
    by_contra bad
    have fail := Ultrafilter.eventually_not.mpr bad
    push Not at fail
    let Test (i) (f : Finset (sites i)) : Prop :=
      f.card * c.mass i ≤ K * c.unit i ∧
      (∀ x ∈ f, x ∈ L.area i (v.width i*d)) ∧
      X * c.unit i * (v.width i*d) <
        rk (PointJob.bid (j*(v.width i*d)) (f.image (c.cut i)))
    have ex : ∀ᶠ i in U.f, ∃ f, Test i f := by
      filter_upwards [fail] with i hi
      obtain ⟨s,hs,high⟩ := hi
      obtain ⟨f,hf,mem,rfl⟩ := pull_offer i hs
      exact ⟨_,hf,mem,high⟩
    let f : LotList sites := fun i => Classical.epsilon (Test i)
    have good : ∀ᶠ i in U.f, Test i (f i) := ex.mono fun _ => Classical.epsilon_spec
    have hf : c.Affordable U f :=
      ⟨max K 1,lt_max_of_lt_right one_pos,good.mono fun i hi =>
        hi.1.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (c.unit_pos i).le)⟩
    have cheap := Capsule.covers_parcel_iff.mp (Surface.Forms.covers h) f hf
      (good.mono fun _ hi => hi.2.1)
    have lt : rk (c.parcel v f (j*d)) / d < X :=
      (div_le_div_of_nonneg_right (rk_mono cheap) hd.le).trans_lt (lt_add_of_pos_right _ he)
    obtain ⟨i,g,b⟩ := (good.and ((quote_parcel hc v hf d j).eventually (gt_mem_nhds lt))).exists
    rw [div_lt_iff₀ (c.unit_pos i), div_lt_iff₀ (mul_pos (v.width_pos i) hd)] at b
    exact g.2.2.not_gt b
  lower {ε} he := by
    obtain ⟨f,hf,area,near⟩ := Capsule.approx_parcel h _ (mul_pos he hd)
    obtain ⟨K,hK,s⟩ := offers_pool hf area
    have lt : rk (L.box hc v d j) / d - ε < rk (c.parcel v f (j*d)) / d := by
      rw [sub_lt_comm, ← sub_div, div_lt_iff₀ hd]
      exact lt_of_le_of_lt (sub_le_sub_left (rk_mono inf_le_right) _) near
    refine ⟨K,hK,?_⟩
    filter_upwards [s, (quote_parcel hc v hf d j).eventually (le_mem_nhds lt)] with i hi b
    rw [le_div_iff₀ (c.unit_pos i), le_div_iff₀ (mul_pos (v.width_pos i) hd)] at b
    exact ⟨_,hi,b⟩

end Lease

namespace PointJob

variable {V : ∀ i, FB (C i)} {P : PointJob C V} {U : UFrame I} {D : I → ℝ} {j R : ℝ}

/-- Fill the aperture up to tolerance ε on each individual lot, using
a list of uniformly bounded cost. -/
lemma RawQuote.fill (q : P.RawQuote U D j R) {ε : ℝ} (hε : 0 < ε) :
    ∃ K > 0, ∀ᶠ i in U.f, ∃ s, P.Offers i (D i) K s ∧
      ∀ x ∈ P.box i (D i), gap (genRed (j*D i) x) (bid (j*D i) s) ≤
        ε * P.mass i * D i := by
  classical
  obtain ⟨k,hk⟩ := q.bounded
  obtain ⟨K,hK,hR⟩ : ∃ K > 0, R+1 ≤ ε * (K-k) :=
    ⟨max 1 (k + (R+1)/ε), lt_max_of_lt_left one_pos,
      (div_le_iff₀' hε).mp (le_sub_iff_add_le'.mpr (le_max_right ..))⟩
  refine ⟨K,hK,?_⟩
  filter_upwards [q.positive,q.depth_pos,hk,q.upper K one_pos] with i pos hd hmass upper
  by_contra! bad
  have grow (n : ℕ) : ∃ s, P.Offers i (D i) K s ∧ s.card ≤ n ∧
      ε * (n * P.mass i) * D i ≤ rk (bid (j*D i) s) := by
    induction n with
    | zero =>
      exact ⟨∅, ⟨by simp,by simpa using (mul_pos hK pos.2).le⟩,
        by simp,by simp [bid]⟩
    | succ n ih =>
      obtain ⟨s,h,c,m⟩ := ih
      have mc : n * P.mass i ≤ (K-k)*P.unit i := by
        apply le_of_mul_le_mul_left _ hε
        rw [← mul_assoc ε (K-k)]
        exact ((mul_le_mul_iff_left₀ hd).mp (m.trans (upper s h))).trans
          (mul_le_mul_of_nonneg_right hR pos.2.le)
      obtain ⟨x,hx,g⟩ := bad s h
      have c' : (insert x s).card ≤ n+1 :=
        Finset.card_insert_le _ _ |>.trans (Nat.succ_le_succ c)
      refine ⟨_, ⟨?_,?_⟩, c', ?_⟩
      · simpa using Set.insert_subset hx h.1
      · refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr c') pos.1.le).trans ?_
        push_cast
        linarith only [mc,hmass]
      · rw [gap_eq] at g
        rw [bid,Finset.sup_insert, ← bid, Nat.cast_succ]
        linarith only [g,m]
  obtain ⟨n,hn⟩ := exists_nat_gt ((R + 1) * P.unit i / ε / P.mass i)
  obtain ⟨s,h,-,m⟩ := grow n
  have := (mul_le_mul_iff_left₀ hd).mp (m.trans (upper _ h))
  exact hn.not_ge ((le_div_iff₀ pos.1).mpr ((le_div_iff₀' hε).mpr this))

end PointJob
end OAI.NumberTheory.Langlands.LatticeModifications
