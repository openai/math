module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller.Cinder
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.FeeSample
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# Sampling words

Twinkle gives the uniform width convergence, actual-width control
and test-word property along any selection through a packet.
Spark additionally gives an actual fleck.

Also basic alignment and budget results.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller

open PIT FullTest Supply Filter

open scoped Topology

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}
variable {x : Qty} {y : Col → ℝ} {m : I → Marker} {a : Batch M.N}

theorem align (h : Twinkle s y m a) : ∀ᶠ i in s.U.f, a.Aligned i :=
  h.terms.mono fun _ t j => (t j).1

theorem budget (h : Twinkle s y m a) :
    LoadBound s (fun i _ => m i) a.termAux := by
  obtain ⟨k, e⟩ := h.mass
  refine ⟨k, e.mono fun i z => ?_⟩
  rwa [weight, Finset.sum_mul] at z

structure Flash (s : Station I) (y : Col → ℝ) (m : I → Marker) (A : I → Tokens) : Prop where
  allowed : Allowed s.U s.K s.F A
  good : ∀ᶠ i in s.U.f, s.F.supports (A i).width ∧ 0 ≤ (A i).width
  marked : ∀ᶠ i in s.U.f, (s.K i).Marked (A i) (m i) ∧ (m i).slots = s.F.slots
  limit : Tendsto (fun i => (A i).widthR) s.U.f (𝓝 y)
  positive (r) : r ∈ s.F.slots → ∃ k, (r, k) ∈ s.F ∧ 0 < y (r, k)

variable {A D : I → Tokens}

theorem traced {U} (k : Picks U a.words A) : ∀ᶠ i in U.f, A i ⊆ a.use i := by
  filter_upwards [k] with i ⟨j, e⟩
  rw [← e]
  exact a.subset_use i j

theorem flash (h : Twinkle s y m a) (k : Picks s.U a.words A) : Flash s y m A := by
  refine ⟨h.allowed.mono (traced k), ?_, ?_, ?_, h.positive⟩
  · filter_upwards [k, h.terms] with i ⟨j, e⟩ t
    rw [← e]
    exact ⟨(t j).2.1, (t j).2.2.1⟩
  · filter_upwards [k, h.terms, h.slots] with i ⟨j, e⟩ t u
    rw [← e]
    exact ⟨(t j).2.2.2, u⟩
  · refine tendsto_pi_nhds.mpr fun c => Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [k, h.widths c ε he] with i ⟨j, e⟩ t
    rw [← e, Real.dist_eq]
    exact t j

theorem Spark.select (h : Spark s x y m a) (g : s.Adjusted) (k : Picks s.U a.words A) :
    Fleck s x y m A := by
  have v := flash h.toTwinkle k
  have sp := h.spare.mono (traced k)
  refine ⟨⟨h.white, ⟨h.white.supports, v.good.mono fun _ z => z.1, ?_, ?_⟩,
    v.allowed, v.marked, h.gate, g.trim _ sp⟩, sp, v.limit⟩
  · filter_upwards [k, h.le] with i ⟨j, e⟩ t
    rw [← e]
    exact t j
  intro c ε he
  have L : y c < ↑(x c + s.pad + ε) := lt_of_le_of_lt (h.upper c)
    (Rat.cast_lt.mpr (lt_add_of_pos_right _ he))
  exact ((tendsto_pi_nhds.mp v.limit c).eventually (ge_mem_nhds L)).mono fun i z => Rat.cast_le.mp z

theorem Flash.test (h : Flash s y m A) :
    ∃ R δ : ℝ, 0 < δ ∧ ∀ᶠ i in s.U.f,
      TestWord s.F (s.K i) R (A i) (m i) ∧ Margin s.F δ (A i) := by
  obtain ⟨u, hu⟩ := (s.F.finite_toSet.image y).bddAbove
  have bound : ∀ᶠ i in s.U.f, ∀ c ∈ s.F, (A i).widthR c ≤ max 0 u + 1 :=
    (eventually_all_finset _).mpr fun c hc =>
      (tendsto_pi_nhds.mp h.limit c).eventually (ge_mem_nhds (lt_of_le_of_lt
        (le_max_of_le_right (hu ⟨c, hc, rfl⟩)) (lt_add_of_pos_right _ zero_lt_one)))
  let S := s.F.filter (fun c => 0 < y c)
  obtain ⟨δ, hd, d⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ c ∈ S, δ < y c := by
    by_cases n : S.Nonempty
    · obtain ⟨c, hc, e⟩ := S.exists_min_image y n
      obtain ⟨δ, hδ, g⟩ := exists_between (Finset.mem_filter.mp hc).2
      exact ⟨δ, hδ, fun j hj => g.trans_le (e j hj)⟩
    exact ⟨1, zero_lt_one, fun j hj => (n ⟨j, hj⟩).elim⟩
  have lower : ∀ᶠ i in s.U.f, ∀ c ∈ S, δ ≤ (A i).widthR c :=
    (eventually_all_finset _).mpr fun c hc =>
      (tendsto_pi_nhds.mp h.limit c).eventually (le_mem_nhds (d c hc))
  refine ⟨max 0 u + 1, δ, hd, ?_⟩
  filter_upwards [h.allowed.valid, h.allowed.fits, h.good, h.marked, bound, lower]
    with i v f ⟨supp, nn⟩ ⟨mr, slots⟩ b l
  refine ⟨⟨⟨v, f, supp, nn, ?_⟩, mr, slots⟩, ?_⟩
  · intro c
    by_cases hc : c ∈ s.F
    · exact b c hc
    rw [Tokens.widthR, supp c hc, Rat.cast_zero]
    exact add_nonneg (le_max_left ..) zero_le_one
  · intro r hr
    obtain ⟨k, ek⟩ := h.positive _ hr
    exact ⟨k, ek.1, l _ (Finset.mem_filter.mpr ek)⟩

theorem Flash.increment (h : Flash s y m A) (k : Flash s y m (fun i => A i ∪ D i))
    (d : ∀ᶠ i in s.U.f, Disjoint (A i) (D i)) (n : ∀ᶠ i in s.U.f, 0 ≤ (D i).width) :
    Fits s A m D ∧ Allowed s.U s.K s.F D ∧
    Approaches s.U s.F (fun i => (D i).width) 0 := by
  refine ⟨⟨d, ?_⟩, k.allowed.mono (.of_forall fun _ => Finset.subset_union_right),
    ⟨s.F.supports_zero, ?_, n, ?_⟩⟩
  · filter_upwards [d, h.marked, k.marked] with i e ⟨a, _⟩ ⟨b, _⟩
    refine b.before.mono (fun _ hx => Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hx, ?_⟩)
      (Finset.Subset.refl _)
    exact fun r => Finset.disjoint_left.mp e (a.subset r) hx
  · filter_upwards [d, h.good, k.good] with i e ⟨a, _⟩ ⟨b, _⟩
    simpa [Tokens.width_union e] using b.sub a
  · have tend := k.limit.sub h.limit
    rw [sub_self] at tend
    refine tendsto_pi_nhds.mpr fun c => Rat.isEmbedding_coe_real.tendsto_nhds_iff.mpr ?_
    rw [Pi.zero_apply, Rat.cast_zero]
    refine (tendsto_pi_nhds.mp tend c).congr' ?_
    filter_upwards [d] with i e
    simp [Pi.sub_apply, Tokens.widthR, Tokens.width_union e]

theorem forms (h : Twinkle s y m a) (g : Wealth M) :
    Receipts.Valid s.U (Office.forms M a) :=
  g.forms (h.terms.mono fun _ t j => (t j).2.2.1)

theorem Spark.roll (h : Spark s x y m a) (g : s.Adjusted) :
    Roll s x a.words (fun i _ => m i) := by
  intro B k e
  have f := h.select g (A := B) (e.mono fun _ ⟨j, t⟩ => ⟨j, (Prod.mk.inj t).1⟩)
  refine ⟨⟨f.white, f.width, f.allowed, ?_, ?_, f.trim⟩, f.spare⟩
  · filter_upwards [e, f.marked] with i ⟨j, t⟩ u
    rw [← (Prod.mk.inj t).2]
    exact u
  · filter_upwards [e, f.gate] with i ⟨j, t⟩ u
    rw [← (Prod.mk.inj t).2]
    exact u

variable {r : Receipts M a} {z : ∀ i, FeeSample M i}

abbrev falls (m : I → Marker) (r : Receipts M a) (i) (j : (a i).idx) : FeeSample M i :=
  ⟨a.words i j, m i, r i j⟩

theorem Spark.sift (h : Spark s x y m a) (g : s.Adjusted) (k : Picks s.U (falls m r) z) :
    Fleck s x y m (fun i => (z i).A) :=
  h.select g (k.mono fun _ ⟨j, t⟩ => ⟨j, congrArg FeeSample.A t⟩)

theorem lightSelect {J X : I → Type} [∀ i, Nonempty (X i)]
    (row : ∀ i, J i → X i) (probe : ∀ i, X i → (p i).C)
    (t : ∀ z, Picks s.U row z → Small s p m (fun i => probe i (z i))) :
    Lightly s p (fun i _ => m i) (fun i j => probe i (row i j)) :=
  Minute.select row (fun i z => (p i).ν (probe i z) / s.unit m i) t

variable {P Q : Plate p}

abbrev quoted (P : Plate p) (i) (z : FeeSample M i) := P.signed i z.A z.r

/-- Pass a comparison of quotes along all branches up to the aggregate claims. -/
theorem cmp (h : Twinkle s y m a) (hp : ∀ i, (p i).Full)
    (t : ∀ z, Picks s.U (falls m r) z →
      Ble s p m (fun i => quoted P i (z i)) (fun i => quoted Q i (z i))) :
    Subtle s p (P.claim r) (Q.claim r) := by
  refine (budget h).thin hp _ _ ?_
    (lightSelect (falls m r) (fun i z => (quoted P i z).defect (quoted Q i z)) t)
  filter_upwards [align h] with i e
  have cut := (Dial.basic e).seam_cut (powerLine hp i) (hp i).bright
  exact (cut P (r i)).defect_iso (cut Q (r i))

theorem through (g : s.Adjusted) (hp : ∀ i, (p i).Full) (u : Gleam s x y m P Q)
    (h : Spark s x y m a) (v : Receipts.Valid s.U r) :
    Subtle s p (P.claim r) (Q.claim r) ∧ Subtle s p (Q.claim r) (P.claim r) := by
  have k (z) (k : Picks s.U (falls m r) z) :=
    u _ (h.sift g k) _ ((h.roll g).feePoll v k).auth
  exact ⟨cmp h.toTwinkle hp fun z a => (k z a).1, cmp h.toTwinkle hp fun z a => (k z a).2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller
