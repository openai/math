module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.JLCounts
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmTrace

/-!
# Rules for distribution values at cosets

Formal normalized additivity. No analytic properties.
For the trace uniqueness argument in JL, we will vary a
single place in a product test.
-/

@[expose] public section
noncomputable section

open Function

namespace OAI.NumberTheory.Transcendence.Modularity.JL

variable {G P : Type} [Group G] [Group P] {K J : Subgroup G}

/-- Representatives indexing a subdivision into cosets. -/
def Reps {ι : Type} (J : Subgroup G) (r : ι → K) : Prop :=
  Bijective fun i => (r i : K ⧸ J.subgroupOf K)

lemma reps_iff {ι : Type} {r : ι → K} :
    Reps J r ↔
    (∀ i j, (r i:G)⁻¹ * r j ∈ J → i = j) ∧
    (∀ x ∈ K, ∃ i, (r i:G)⁻¹ * x ∈ J) := by
  constructor
  · intro h
    refine ⟨fun _ _ e => h.1 (QuotientGroup.eq.mpr e), fun x hx => ?_⟩
    obtain ⟨i, he⟩ := h.2 ↑(⟨x, hx⟩ : K)
    exact ⟨i, (QuotientGroup.eq (s := J.subgroupOf K)).mp he⟩
  · rintro ⟨h, h'⟩
    refine ⟨fun _ _ e => h _ _ ((QuotientGroup.eq (s := J.subgroupOf K)).mp e), fun c => ?_⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨i, he⟩ := h' x x.2
    exact ⟨i, QuotientGroup.eq.mpr he⟩

lemma Reps.lift {ι : Type} {r : ι → K} (h : Reps J r)
    {K' J' : Subgroup P} (p : P →* G)
    (maps : ∀ x ∈ K', p x ∈ K)
    (iff : ∀ x ∈ K', x ∈ J' ↔ p x ∈ J)
    (s : ι → K') (ps : ∀ i, p (s i) = r i) :
    Reps J' s := by
  rw [reps_iff] at *
  constructor
  · intro i j e
    rw [iff _ (by exact K'.mul_mem (K'.inv_mem (s i).property) (s j).property),
      map_mul, map_inv, ps, ps] at e
    exact h.1 i j e
  · intro x hx
    obtain ⟨i, hi⟩ := h.2 _ (maps _ hx)
    refine ⟨i, (iff _ (K'.mul_mem (K'.inv_mem (s i).property) hx)).mpr ?_⟩
    rwa [map_mul, map_inv, ps]

lemma reps_out : Reps J (fun c : K ⧸ J.subgroupOf K => c.out) := by
  unfold Reps
  simp

  exact bijective_id

/-- Restriction setup for varying one place in a product. -/
structure Slice
    (s : G → P) (p : P →* G)
    (M : Subgroup G → Subgroup P) : Prop where
  mono : Monotone M
  ps : ∀ x, p (s x) = x
  lift : ∀ {K : Subgroup G}, ∀ x ∈ K, s x ∈ M K
  project : ∀ {K : Subgroup G}, ∀ x ∈ M K, p x ∈ K
  iff : ∀ {J K : Subgroup G}, ∀ x ∈ M K, x ∈ M J ↔ p x ∈ J

namespace Slice

variable {s : G → P} {p : P →* G} {M : Subgroup G → Subgroup P}

lemma reps (h : Slice s p M) {ι : Type} (r : ι → K) (hr : Reps J r) :
    Reps (M J) (fun i => (⟨_, h.lift _ (r i).property⟩ : M K)) :=
  hr.lift p h.project h.iff _ (fun _ => h.ps _)

lemma relIndex (h : Slice s p M) (J K : Subgroup G) :
    (M J).relIndex (M K) = J.relIndex K :=
  (Nat.card_congr <| Equiv.ofBijective _ (h.reps _ reps_out)).symm

end Slice

lemma slice_prod (L : Subgroup P) :
    Slice (fun x : G => (x, 1)) (MonoidHom.fst ..) (fun K => K.prod L) where
  mono _ _ e _ hx := ⟨e hx.1, hx.2⟩
  ps _ := rfl
  lift _ hx := ⟨hx, L.one_mem⟩
  project _ hx := hx.1
  iff _ hx := ⟨fun h => h.1, fun h => ⟨h, hx.2⟩⟩

lemma slice_prod_right (L : Subgroup P) :
    Slice (fun x : G => (1, x)) (MonoidHom.snd ..) (L.prod) where
  mono _ _ e _ hx := ⟨hx.1, e hx.2⟩
  ps _ := rfl
  lift _ hx := ⟨L.one_mem, hx⟩
  project _ hx := hx.2
  iff _ hx := ⟨fun h => h.2, fun h => ⟨hx.1, h⟩⟩

section

variable {ι : Type} {A : ι → Type} [∀ i, Group (A i)]

abbrev box (L : ∀ i, Subgroup (A i)) := Subgroup.pi Set.univ L

lemma mem_box {L : ∀ i, Subgroup (A i)} {x} :
    x ∈ box L ↔ ∀ i, x i ∈ L i := by
  simp [box, Subgroup.mem_pi]

lemma box_mono {L M : ∀ i, Subgroup (A i)} (e : ∀ i, L i ≤ M i) :
    box L ≤ box M :=
  fun _ hx => mem_box.mpr fun i => e i (mem_box.mp hx i)

variable [DecidableEq ι]

lemma mem_box_update (L : ∀ i, Subgroup (A i)) (i) (J : Subgroup (A i)) (x) :
    x ∈ box (update L i J) ↔ x i ∈ J ∧ ∀ j, j ≠ i → x j ∈ L j := by
  rw [mem_box]
  constructor
  · intro h
    refine ⟨by simpa using h i, fun j e => by simpa [e] using h j⟩
  · rintro ⟨h, h'⟩ j
    by_cases e : j = i
    · subst j; simpa
    · simpa [e] using h' j e

lemma slice_box (L : ∀ i, Subgroup (A i)) (i : ι) :
    Slice (Pi.mulSingle i) (Pi.evalMonoidHom A i)
      (fun K => box (update L i K)) where
  mono j k e x hx := by
    obtain ⟨h, h'⟩ := (mem_box_update ..).mp hx
    exact (mem_box_update ..).mpr ⟨e h, h'⟩
  ps _ := Pi.mulSingle_eq_same ..
  lift x hx := (mem_box_update ..).mpr ⟨by simpa, fun j e => by simp [e]⟩
  project _ hx := ((mem_box_update ..).mp hx).1
  iff _ hx := (mem_box_update ..).trans (and_iff_left (((mem_box_update ..).mp hx).2))

omit [DecidableEq ι] in
lemma co_box [∀ i, TopologicalSpace (A i)] [Finite ι] {L : ∀ i, Subgroup (A i)}
    (h : ∀ i, (L i).IsCO) : (box L).IsCO where
  isCompact := isCompact_univ_pi (fun i => (h i).isCompact)
  isOpen := isOpen_set_pi (Set.finite_univ) (fun i _ => (h i).isOpen)

end

variable [TopologicalSpace G]

/-- The subdivision rule for normalized coset averages,
needed only for compact open subgroups. -/
structure DistRule (f : G → Subgroup G → ℂ) : Prop where
  coset {K : Subgroup G} : K.IsCO → ∀ g, ∀ k ∈ K, f (g * k) K = f g K
  partition {J K : Subgroup G} : K.IsCO → J.IsCO → J ≤ K →
    ∀ {ι : Type} [Fintype ι] (r : ι → K), Reps J r →
    ∀ g, ∑ i, f (g * r i) J = Fintype.card ι * f g K

variable {f f' : G → Subgroup G → ℂ}

namespace DistRule

lemma zero : DistRule (fun _ (_ : Subgroup G) => 0) where
  coset _ _ _ _ := rfl
  partition := by simp

lemma add (h : DistRule f) (h' : DistRule f') : DistRule (fun x K => f x K + f' x K) where
  coset hk g k e := congrArg₂ _ (h.coset hk g k e) (h'.coset hk g k e)
  partition hk hj e _ _ r hr g := by
    rw [Finset.sum_add_distrib, h.partition hk hj e r hr, h'.partition hk hj e r hr, mul_add]

lemma mul (h : DistRule f) (a : ℂ) : DistRule (fun x K => f x K * a) where
  coset hk g k e := congrArg (· * a) (h.coset hk g k e)
  partition hk hj e _ _ r hr g := by
    rw [← Finset.sum_mul, h.partition hk hj e r hr, mul_assoc]

lemma sub (h : DistRule f) (h' : DistRule f') : DistRule (fun x K => f x K - f' x K) := by
  simpa [sub_eq_add_neg] using h.add (h'.mul (-1))

lemma translate (h : DistRule f) (a : G) : DistRule (fun x K => f (a * x) K) where
  coset hk g k e := by rw [←mul_assoc, h.coset hk _ _ e]
  partition hk hj e _ _ r hr g := by
    simp_rw [← mul_assoc]
    exact h.partition hk hj e r hr _

lemma trace [IsTopologicalGroup G] {π : Rep ℂ G} (h : π.IsAdm) :
    DistRule π.cosetTrace where
  coset _ g _ hk := π.cosetTrace_mul_right g hk
  partition hk hj e _ _ r hr g := h.cosetTrace_partition hk hj e r hr g

variable [TopologicalSpace P]

lemma slice {f : P → Subgroup P → ℂ} (h : DistRule f)
    {s t : G → P} {p : P →* G} {M : Subgroup G → Subgroup P}
    (hs : Slice s p M) (co : ∀ K, K.IsCO → (M K).IsCO)
    (ht : ∀ x y, t (x * y) = t x * s y) :
    DistRule (fun x K => f (t x) (M K)) where
  coset hk g k he := by rw [ht, h.coset (co _ hk) _ _ (hs.lift _ he)]
  partition hk hj e _ _ r hr g := by
    simp_rw [ht]
    exact h.partition (co _ hk) (co _ hj) (hs.mono e) _ (hs.reps r hr) _

lemma away {f : G × P → Subgroup (G × P) → ℂ} (h : DistRule f)
    (d : P) {H : Subgroup P} (hh : H.IsCO) :
    DistRule (fun x K => f (x, d) (K.prod H)) :=
  h.slice (slice_prod _) (fun _ hk => hk.prod hh)
    (fun _ _ => Prod.ext rfl (mul_one _).symm)

lemma localFactor {ι : Type} [DecidableEq ι] [Finite ι]
    {A : ι → Type} [∀ i, Group (A i)] [∀ i, TopologicalSpace (A i)]
    {f : (∀ i, A i) → Subgroup (∀ i, A i) → ℂ} (h : DistRule f)
    (d : ∀ i, A i) {H : ∀ i, Subgroup (A i)} (hh : ∀ i, (H i).IsCO)
    (i : ι) :
    DistRule (fun x K => f (update d i x) (box (update H i K))) := by
  refine h.slice (slice_box ..) (fun K hk => co_box fun j => ?_) ?_
  · by_cases e : j = i
    · subst j; simpa
    · simpa [e] using hh j
  · intro x y
    ext j
    by_cases e : j = i
    · subst j; simp
    · simp [e]

lemma shrink [Fintype (K ⧸ J.subgroupOf K)] (h : DistRule f)
    (hk : K.IsCO) (hj : J.IsCO) (e : J ≤ K) (x : G) :
    (∑ c : K ⧸ J.subgroupOf K, f (x * c.out) J) = J.relIndex K * f x K := by
  rw [h.partition hk hj e _ reps_out]
  rw [show J.relIndex K = Fintype.card _ from Nat.card_eq_fintype_card]

variable [IsTopologicalGroup G]

lemma compare (h : DistRule f) (h' : DistRule f')
    (hk : K.IsCO) (hj : J.IsCO) (e : J ≤ K)
    (x : G) (hx : ∀ k ∈ K, f (x * k) J = f' (x * k) J) :
    f x K = f' x K := by
  have := finite_rcosets K hk hj
  let := Fintype.ofFinite (K ⧸ J.subgroupOf K)
  apply mul_left_cancel₀ (ridx_ne hj hk)
  rw [← h.shrink hk hj e, ← h'.shrink hk hj e]
  exact Finset.sum_congr rfl fun _ _ => hx _ (Subtype.property _)

lemma nonzero_shrink (h : DistRule f)
    (hk : K.IsCO) (hj : J.IsCO) (e : J ≤ K)
    {x : G} (hne : f x K ≠ 0) : ∃ k ∈ K, f (x * k) J ≠ 0 := by
  by_contra! hz
  exact hne (h.compare zero hk hj e x hz)

lemma isolated (h : DistRule f)
    (hk : K.IsCO) (hj : J.IsCO) (e : J ≤ K)
    (x : G) (hx : ∀ k ∈ K, k ∉ J → f (x * k) J = 0) :
    (J.relIndex K : ℂ) * f x K = f x J := by
  have := finite_rcosets K hk hj
  let := Fintype.ofFinite (K ⧸ J.subgroupOf K)
  let c₀ : K ⧸ J.subgroupOf K := ↑(1:K)
  have crit (c : K ⧸ J.subgroupOf K) : c₀ = c ↔ (c.out:G) ∈ J := by
    conv_lhs => rw [← c.out_eq]
    rw [QuotientGroup.eq, inv_one, one_mul]; rfl

  rw [← h.shrink hk hj e, Finset.sum_eq_single_of_mem c₀ (Finset.mem_univ _)]
  · exact h.coset hj x _ ((crit _).mp rfl)
  · exact fun c _ hne => hx _ c.out.property (mt (crit _).mpr hne.symm)

/-- Given nonzero average, pick a descending path of nonzero
averages, hence a point. The chain can be prescribed. -/
lemma branch (h : DistRule f)
    (hk : K.IsCO) (L : ℕ → Subgroup G) (hl : ∀ n, (L n).IsCO)
    (he : L 0 ≤ K) (step : ∀ n, L (n+1) ≤ L n)
    {x : G} (hx : f x K ≠ 0) :
    ∃ k ∈ K, ∀ n, f (x * k) (L n) ≠ 0 := by
  let V n := {y : G // f y (L n) ≠ 0}
  have next (n) (y : V n) : ∃ z : V (n+1), y.1⁻¹ * z.1 ∈ L n := by
    obtain ⟨u, hu, hz⟩ := h.nonzero_shrink (hl n) (hl _) (step n) y.2
    exact ⟨⟨_, hz⟩, by simpa⟩
  choose r hr using next
  obtain ⟨u, hu, hz⟩ := h.nonzero_shrink hk (hl 0) he hx
  let b (n : ℕ) := (Nat.rec (motive := V) ⟨_, hz⟩ r n).1
  have z (n) : (b n)⁻¹ * b (n+1) ∈ L n := hr _ _
  let t n := (Homeomorph.mulLeft ((b n)⁻¹)) ⁻¹' (L n : Set G)
  have ts (n) : t (n+1) ⊆ t n := by
    intro a ha
    change (b (n+1))⁻¹ * a ∈ L (n+1) at ha
    change (b n)⁻¹ * a ∈ L n
    simpa [mul_assoc] using (L n).mul_mem (z n) (step n ha)
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t
    ts
    (fun n => ⟨b n, by simp [t]⟩)
    ((Homeomorph.isCompact_preimage _).mpr (hl 0).isCompact)
    (fun i => (hl i).isClosed.preimage (Homeomorph.continuous _))

  have hm (n) : (b n)⁻¹ * y ∈ L n := Set.mem_iInter.mp hy n
  refine ⟨x⁻¹ * y, ?_, fun n => ?_⟩
  · have := K.mul_mem hu (he (hm 0))
    rwa [show b 0 = x * u from rfl, mul_inv_rev, mul_assoc, mul_inv_cancel_left] at this
  · rw [mul_inv_cancel_left, ← mul_inv_cancel_left (b n) y, h.coset (hl n) _ _ (hm n)]
    exact (Nat.rec (motive := V) ⟨_, hz⟩ r n).2

end DistRule

end OAI.NumberTheory.Transcendence.Modularity.JL
