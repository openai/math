module

public import OAI.NumberTheory.Transcendence.MixedTate.Interpolation.Tile
public import OAI.NumberTheory.Transcendence.MixedTate.Interpolation.SlotGen

/-!
# Pruning and energy combinatorics

A key device in the minor-arc analysis: we'll do a Loomis–Whitney-like
argument for significant sums; if we take the relevant cluster of terms,
the pairs of cluster members will exhibit approximately rational differences with tags
typically (if that cluster were too spread-out) marked by a prime dividing one of the pin coefficients.

Here we arrange, for the slot laws, the additional property that **pair**
energy on such markings is negligible. Since there aren't too many
markings per pair, there can't be too many "hot" primes in the first
place; we exclude those primes while controlling perturbation of the
energies thanks to the tile estimates.

Then we develop the abstract combinatorics leading to improved
information in the significant case.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Interpolation

open CurvePeriods.Pair.Ultra Scales Filter Topology Finset NumberField

variable {F : Type} [Field F] [NumberField F]

/-! ## Marked sets and hot primes -/

namespace Marks
variable {A : Type*}

def marked (s : Finset A) (mark : A → Finset ℕ) (p : ℕ) :=
  {a ∈ s | p ∈ mark a}

def flagged (s : Finset A) (mark : A → Finset ℕ) (t : Finset ℕ) :=
  {a ∈ s | (t ∩ mark a).Nonempty}

def hot [Step] (s : Finset A) (mark : A → Finset ℕ) (w : A → ℝ) :=
  {p ∈ s.biUnion mark | (P:ℝ)⁻¹ ≤ ∑ a ∈ marked s mark p, w a}

section
variable {s : Finset A} {mark : A → Finset ℕ} {w : A → ℝ}

theorem scores (t : Finset ℕ) :
    (∑ p ∈ t, ∑ a ∈ marked s mark p, w a) =
      ∑ a ∈ s, #(t ∩ mark a) * w a := by
  simp only [← nsmul_eq_mul,← sum_const]
  exact sum_comm' (by intro; simp only [marked,mem_filter,mem_inter]; tauto)

variable [Step]

theorem cost (hw : ∀ a, 0 ≤ w a) :
    #(hot s mark w) * (P:ℝ)⁻¹ ≤ ∑ a ∈ s, #(mark a) * w a := by
  rw [← nsmul_eq_mul,← sum_const]
  apply le_trans (sum_le_sum fun p hp => (mem_filter.mp hp).2)
  rw [scores]
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card inter_subset_right)) (hw a)

theorem not_hot (p) (hp : p ∉ hot s mark w) :
    ∑ a ∈ marked s mark p, w a ≤ (P:ℝ)⁻¹ := by
  rcases (marked s mark p).eq_empty_or_nonempty with he | ⟨a,ha⟩
  · rw [he,sum_empty]; positivity
  exact le_of_not_ge fun h => hp (mem_filter.mpr ⟨mem_biUnion.mpr ⟨a,mem_filter.mp ha⟩,h⟩)

theorem avoid {t : Finset ℕ} (ht : ∀ p ∈ t, p ∉ hot s mark w)
    (hw : ∀ a, 0 ≤ w a) :
    ∑ a ∈ flagged s mark t, w a ≤ #t * (P:ℝ)⁻¹ := by
  rw [← nsmul_eq_mul,← sum_const]
  apply le_trans _ (sum_le_sum fun p hp => not_hot p (ht p hp))
  rw [scores,flagged,sum_filter]
  refine sum_le_sum fun a _ => ?_
  split
  · rename_i h
    exact le_mul_of_one_le_left (hw _) (Nat.one_le_cast.mpr (card_pos.mpr h))
  · exact mul_nonneg (Nat.cast_nonneg _) (hw _)

end

variable {s : Fam (Finset A)} {mark : Fam (A → Finset ℕ)} {w : Fam (A → ℝ)}

theorem price_hot (hw : Ev (∀ a, 0 ≤ w a))
    (he : (∑ a ∈ s, w a) ≪[modest] 1)
    (hm : ∀ a : Fam A, Ev (a ∈ s) → ↑(#(mark a)) ≪[modest] 1) :
    ↑(#(hot s mark w)) ≪[modest] ↑P := by
  have hc : ↑(#(hot s mark w)) * (↑P)⁻¹ ≪[modest] 1 :=
    Price.trans (.of_le (always (by intro; positivity)) (hw.mono fun _ => cost))
      (price_sum_via w (hw.mono fun _ hi _ _ => hi _) he
        (fun a ha => by price [hm a ha]))
  price [hc,largeP]

theorem saving_flagged (hw : Ev (∀ a, 0 ≤ w a))
    {t : Fam (Finset ℕ)} (ht : Ev (∀ p ∈ t, p ∉ hot s mark w))
    (hm : ↑(#t) ≪[modest] 1) :
    (∑ a ∈ flagged s mark t, w a) ≪≪[modest] 1 :=
  Price.trans_saving (.of_le (hw.mono fun _ hi => sum_nonneg fun _ _ => hi _)
    ((ht.and hw).mono fun _ hi => avoid hi.1 hi.2)) (by price [hm,hugeP])

end Marks

/-! ## Pair mass -/
variable {A : Type*}

def pairWeight (w : A → ℝ) (z : A × A) := w z.1 * w z.2

def pairMass (w : A → ℝ) (s : Finset (A × A)) :=
  ∑ z ∈ s, pairWeight w z

theorem pairWeight_nonneg {w : A → ℝ} (hw : ∀ a, 0 ≤ w a) (z) :
    0 ≤ pairWeight w z := mul_nonneg (hw _) (hw _)

theorem pairMass_nonneg {w : A → ℝ} (hw : ∀ a, 0 ≤ w a) (s) :
    0 ≤ pairMass w s :=
  sum_nonneg fun _ _ => pairWeight_nonneg hw _

theorem pairMass_sq (w : A → ℝ) (s) :
    pairMass w (s ×ˢ s) = (∑ a ∈ s, w a) ^ 2 := by
  rw [pairMass,sum_product,sq,sum_mul]; simp [pairWeight,mul_sum]

theorem pairMass_perturb {w w' g : A → ℝ} (hw : ∀ a, 0 ≤ w a)
    (hw' : ∀ a, 0 ≤ w' a)
    (hg : ∀ a, 0 ≤ g a ∧ w' a ≤ 2 * w a + g a)
    {s : Finset A} {t} (ht : t ⊆ s ×ˢ s) :
    pairMass w' t ≤
      4 * pairMass w t + (4 * (∑ a ∈ s, w a) + ∑ a ∈ s, g a) * ∑ a ∈ s, g a := by
  let v (a) := 2 * w a + g a
  have hge (a) : 2 * w a ≤ v a := le_add_of_nonneg_right (hg a).1
  have hv (a) : 0 ≤ v a := (hw' _).trans (hg a).2
  have hlo (z) : 0 ≤ pairWeight v z - 4 * pairWeight w z := by
    rw [pairWeight,pairWeight,show 4 * (w z.1 * w z.2) = (2*w z.1)*(2*w z.2) by ring]
    exact sub_nonneg.mpr (mul_le_mul (hge _) (hge _) (mul_nonneg zero_le_two (hw _)) (hv _))
  have hsub := sum_le_sum_of_subset_of_nonneg ht (fun z _ _ => hlo z)
  simp only [sum_sub_distrib,← mul_sum, ← pairMass.eq_def,pairMass_sq] at hsub
  apply le_trans (show pairMass w' t ≤ pairMass v t from
    sum_le_sum fun _ _ => mul_le_mul (hg _).2 (hg _).2 (hw' _) (hv _))
  simp only [v,sum_add_distrib,← mul_sum] at hsub ⊢
  linarith

/-! ## Tile pair pruning

b is the number of free slots, h is the number of pinned slots.
We mark a tile pair with all primes dividing the order of a
difference-tag of bounded denominator.
-/

def tagExp (F : Type) [Field F] [NumberField F] (h : ℕ) :=
  2 * (h * dim F) + 1

def tagDen (F : Type) [Field F] [NumberField F] [Step] (h : ℕ) :=
  X ^ tagExp F h

theorem tagDen_pos [Step] (h : ℕ) : 0 < tagDen F h := by
  unfold tagDen
  exact Nat.pos_of_neZero _

/-- b long enough relative to h for the analysis later.
In particular we'll be able to recognize tags uniquely. -/
def Long (F : Type) [Field F] [NumberField F] (h b : ℕ) : Prop :=
  tagExp F h * 2 < b

def tag [Step] (h : ℕ) (τ σ : Freq F) :=
  nearest (tagDen F h) (τ-σ)

def tagMarks [Step] (h : ℕ) (z : Freq F × Freq F) :=
  (addOrderOf (tag h z.1 z.2)).primeFactors

def flags (F : Type) [Field F] [NumberField F] [Step] (h b : ℕ) :=
  Marks.flagged (tiles F b ×ˢ tiles F b) (tagMarks h)

theorem tag_mem [Step] (h : ℕ) (τ σ : Freq F) :
    tag h τ σ ∈ rationals F (tagDen F h) :=
  nearest_mem (tagDen_pos h) _

theorem modest_marks (h : ℕ) (z : Fam (Freq F × Freq F)) :
    ↑(#(tagMarks h z)) ≪[modest] 1 := by
  have hb : ↑(tagDen F h) ≪[power ↑X] 1 := by
    simp only [tagDen,Nat.cast_pow]
    exact Price.pow_bound (by price [largeX]) _
  exact (price_primeFactors (Price.trans (.of_le (always (Nat.cast_nonneg _))
    (cast_le (always (mem_rationals.mp (tag_mem ..)).2))) hb)).of_base.trans
      (modestT.pow_bound _)

def pruneList [Step] (h b : ℕ) (μ : Law (𝓞 F)) :=
  Marks.hot (tiles F b ×ˢ tiles F b) (tagMarks h) (pairWeight (profile μ b))

theorem SlotLaw.price_pruneList [IsTotallyComplex F]
    {μ : Fam (Law (𝓞 F))} (hs : SlotLaw ↑X μ) (h b : ℕ) :
    ↑(#(pruneList h b μ)) ≪[modest] ↑P := by
  refine Marks.price_hot (always (pairWeight_nonneg (profile_nonneg _ _)))
    ?_ (fun z _ => modest_marks h z)
  simp only [← pairMass.eq_def, pairMass_sq]
  exact (hs.energy b).pow_bound _

theorem SlotLaw.avoid [IsTotallyComplex F] {μ ν : Fam (Law (𝓞 F))}
    (hs : SlotLaw ↑X μ) (hr : Refines ν μ) {h b : ℕ} {t : Fam (Finset ℕ)}
    (ht : Ev (∀ l ∈ t, l ∉ pruneList h b μ)) (hm : ↑(#t) ≪[modest] 1) :
    pairMass (profile ν b) (flags F h b t) ≪≪[modest] 1 := by
  have hw : pairMass (profile μ b) (flags F h b t) ≪≪[modest] 1 :=
    Marks.saving_flagged (always (pairWeight_nonneg (profile_nonneg _ _))) ht hm
  obtain ⟨g,hg,he⟩ := hs.energy_refines hr b
  refine Price.trans_saving (.of_le (always (pairMass_nonneg (profile_nonneg _ _) _))
    (hg.mono fun _ hi => pairMass_perturb (profile_nonneg _ _) (profile_nonneg _ _) hi
      (filter_subset ..))) ?_
  price [hw,he,hs.energy b]

/-- Sampler ready for use with h pinned and b free slots. -/
structure Ready [IsTotallyComplex F] (p : Fam Palette) (μ : Fam (Fleet F))
    (h b : ℕ) : Prop extends Sampler p μ where
  long : Long F h b
  pruned : ∀ (i : Row) (t : Fam (Finset ℕ)), Ev (∀ l ∈ t, p l ≠ none) →
    (↑(#t) ≪[modest] 1) →
    pairMass (profile (μ i) b) (flags F h b t) ≪≪[modest] 1

/-- Simultaneous palette and sampler. -/
theorem generate_ready [IsTotallyComplex F] (jobs : Finset (ℕ × ℕ)) :
    ∃ p : Fam Palette, ∃ μ : Fam (Fleet F),
      ∀ h b, (h,b) ∈ jobs → Long F h b → Ready p μ h b := by
  obtain ⟨μ,hs,hgen⟩ := generate (F:=F)
  let job (z : (ℕ × ℕ) × Row) : Fam (Finset ℕ) := pruneList z.1.1 z.1.2 (μ z.2)
  let s : Fam (Finset ℕ) := (jobs ×ˢ univ).biUnion (fun z => job z)
  have hc : ↑(#s) ≪≪[modest] ↑Z := by
    refine Price.trans_saving (.of_le (always (Nat.cast_nonneg _))
      (cast_le (always (by intro; exact card_biUnion_le)))) ?_
    simp only [Nat.cast_sum]
    exact Price.trans_saving (.sum fun z _ => (hs z.2).price_pruneList z.1.1 z.1.2)
      (by price [gapBP,gapPZ])
  obtain ⟨p,ν,hν,hr,homit⟩ := hgen s hc
  refine ⟨p,ν,fun h b hj hl => ⟨hν,hl,fun i t ht hm => (hs i).avoid (hr i) ?_ hm⟩⟩
  filter_upwards [homit,ht] with j ho ht l hlt hbad
  exact ht l hlt (ho l (mem_biUnion.mpr ⟨((h,b),i),mem_product.mpr ⟨hj,mem_univ _⟩,hbad⟩))

/-! ## An anti-spreading bound

Suppose in a cluster a weight is bounded by an envelope via
an injection. Bad pairs of envelope entries have small total
pair mass. Moreover in the cluster each entry has only a few
good neighbors.

Then for total cluster weight to be significant, some entry
must itself have significant weight.
-/

namespace Energy
variable {J : Type*}

open Classical in
def neighbors (s : Finset A) (φ : A → J) (bad : Finset (J × J)) (a : A) :=
  {x ∈ s | (φ x, φ a) ∉ bad}

open Classical in
theorem mem_neighbors {s : Finset A} {φ : A → J} {bad : Finset (J × J)} {a x} :
    x ∈ neighbors s φ bad a ↔ x ∈ s ∧ (φ x, φ a) ∉ bad :=
  mem_filter

structure Sparse (s : Finset A) (φ : A → J) (bad : Finset (J × J)) (k : ℕ) : Prop where
  inj : Set.InjOn φ s
  few : ∀ a ∈ s, #(neighbors s φ bad a) ≤ k

theorem Sparse.estimate {s : Finset A} {φ : A → J} {bad} {k}
    (hs : Sparse s φ bad k)
    {f : A → ℝ} {w : J → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hf : ∀ a ∈ s, 0 ≤ f a ∧ f a ≤ w (φ a))
    {m : ℝ} (hm : 0 ≤ m) (h : ∀ a ∈ s, f a ≤ m) :
    (∑ a ∈ s, f a)^2 ≤
      pairMass w bad + (k * m) * ∑ a ∈ s, f a := by
  classical
  let g (z : A × A) := (φ z.1, φ z.2)
  let t := {z ∈ s ×ˢ s | g z ∈ bad}
  have ht (z) (hz : z ∈ t) := mem_product.mp (mem_filter.mp hz).1
  rw [← pairMass_sq,pairMass, ← sum_filter_add_sum_filter_not _ (fun z => g z ∈ bad)]
  apply add_le_add
  · calc
      _ ≤ ∑ z ∈ t, pairWeight w (g z) := by
        refine sum_le_sum fun z hz => ?_
        obtain ⟨h₁,h₂⟩ := ht z hz
        exact mul_le_mul (hf _ h₁).2 (hf _ h₂).2 (hf _ h₂).1 (hw _)
      _ = pairMass w (t.image g) := by
        refine (sum_image ?_).symm
        exact fun z hz y hy e => Prod.ext
          (hs.inj (ht _ hz).1 (ht _ hy).1 (congrArg Prod.fst e))
          (hs.inj (ht _ hz).2 (ht _ hy).2 (congrArg Prod.snd e))
      _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pairWeight_nonneg hw _)
        intro z hz
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
        exact (mem_filter.mp hy).2
  · rw [sum_filter,sum_product_right,mul_sum]
    refine sum_le_sum fun a ha => ?_
    simp only [pairWeight,g, ← sum_filter, ← sum_mul]
    apply mul_le_mul_of_nonneg_right _ (hf _ ha).1
    change (∑ x ∈ neighbors s φ bad a, _) ≤ _
    exact (sum_le_card_nsmul _ _ _ (fun x hx => h x (mem_neighbors.mp hx).1)).trans (by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hs.few a ha)) hm)

theorem focus {s : Fam (Finset A)} {φ : Fam (A → J)}
    {bad : Fam (Finset (J × J))} {k : Fam ℕ}
    (hs : Ev (Sparse s φ bad k)) (hk : ↑k ≪[modest] 1)
    {f : Fam (A → ℝ)} {w : Fam (J → ℝ)} (hw : Ev (∀ j, 0 ≤ w j))
    (hb : pairMass w bad ≪≪[modest] 1)
    (hf : Ev (∀ a ∈ s, 0 ≤ f a ∧ f a ≤ w (φ a)))
    (h : 1 ≪[modest] ∑ a ∈ s, f a) :
    ∃ a : Fam A, Ev (a ∈ s) ∧ 1 ≪[modest] f a := by
  have hne : Ev s.Nonempty := by
    filter_upwards [h.ne (always one_ne_zero)] with i hi
    obtain ⟨x,hx,-⟩ := exists_ne_zero_of_sum_ne_zero hi
    exact ⟨x,hx⟩
  obtain ⟨a,ha,hm⟩ := ev_max hne f
  refine ⟨a,ha,?_⟩
  have he : Ev ((∑ x ∈ s, f x)^2 ≤ pairMass w bad + (k * f a) * ∑ x ∈ s, f x) := by
    filter_upwards [hs,hw,hf,ha,hm] with i hs hw hf ha hm
    exact hs.estimate hw hf (hf _ ha).1 hm
  price [he,hk,hb,h]

/-! ## Cauchy–Schwarz step

To get individual significant entries from significance of a
trilinear form we argue by clusters. The form is a sum over a
set s, each summand a product of three values (think l² data
pulled back via three projections). It's enough for each value to
be bounded in absolute value by such pulled-back l² data.

The following gives information on the first factor; thus φ and ψ
are the *other two* projections. For fixed j in the target, we
have a cluster of pairs (a,a') with φ(a) = φ(a') and ψ(a') = j.

f represents squared size in the first factor; v, w the squared
envelopes for the other two. -/

open Classical in
def matched (s : Finset A) (φ : A → J) :=
  {z ∈ s ×ˢ s | φ z.1 = φ z.2}

open Classical in
def cluster (s : Finset A) (φ ψ : A → J) (j : J) :=
  {z ∈ matched s φ | ψ z.2 = j}

theorem mem_cluster {s : Finset A} {φ ψ : A → J} {j z} :
    z ∈ cluster s φ ψ j ↔
      z.1 ∈ s ∧ z.2 ∈ s ∧ φ z.1 = φ z.2 ∧ ψ z.2 = j := by
  classical
  simp [cluster,matched,and_assoc]

theorem cluster_mono {s s' : Finset A} {φ ψ : A → J} {j} (h : s ⊆ s') :
    cluster s φ ψ j ⊆ cluster s' φ ψ j := by
  intro z hz
  obtain ⟨ha,ha',hm⟩ := mem_cluster.mp hz
  exact mem_cluster.mpr ⟨h ha,h ha',hm⟩

theorem cluster_bound {s : Finset A} {t : Finset J} {φ ψ : A → J}
    (hφ : ∀ a ∈ s, φ a ∈ t) (hψ : ∀ a ∈ s, ψ a ∈ t)
    {k f : A → ℝ} {v w : J → ℝ} (hv : ∀ j, 0 ≤ v j) (hw : ∀ j, 0 ≤ w j)
    (hf : ∀ a ∈ s, 0 ≤ f a)
    (h : ∀ a ∈ s, k a ^ 2 ≤ f a * (v (φ a) * w (ψ a))) :
    (∑ a ∈ s, k a) ^ 2 ≤ (∑ i ∈ t, v i) *
      ∑ j ∈ t, (∑ z ∈ cluster s φ ψ j, f z.1) * w j := by
  classical
  let r (i) := {a ∈ s | φ a = i}
  let g (i) := (∑ a ∈ r i, f a) * ∑ a ∈ r i, w (ψ a)
  have hn (i) : 0 ≤ g i := mul_nonneg
    (sum_nonneg (fun _ ha => hf _ (mem_filter.mp ha).1)) (sum_nonneg (fun _ _ => hw _))
  have hm (i) : (∑ a ∈ r i, k a)^2 ≤ v i * g i := by
    rw [show v i * g i = (∑ a ∈ r i, f a) * (v i * ∑ a ∈ r i, w (ψ a)) from
      mul_left_comm ..,mul_sum]
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun _ ha => hf _ (mem_filter.mp ha).1) (fun _ _ => mul_nonneg (hv _) (hw _))
      (fun a ha => ?_)
    obtain ⟨ha,e⟩ := mem_filter.mp ha
    rw [← e]; exact h _ ha
  have he : (∑ i ∈ t, g i) = ∑ z ∈ matched s φ, f z.1 * w (ψ z.2) := by
    have hmaps (z) (hz : z ∈ matched s φ) : φ z.1 ∈ t :=
      hφ _ (mem_product.mp (mem_filter.mp hz).1).1
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun i _ => ?_
    have ei : {z ∈ matched s φ | φ z.1 = i} = r i ×ˢ r i := by
      ext
      simp only [matched,mem_filter,mem_product,r]
      grind
    rw [ei,sum_product]
    dsimp only [g]
    rw [sum_mul]
    simp only [mul_sum]
  have he' : (∑ z ∈ matched s φ, f z.1 * w (ψ z.2)) =
      ∑ j ∈ t, (∑ z ∈ cluster s φ ψ j, f z.1) * w j := by
    have hmaps (z) (hz : z ∈ matched s φ) : ψ z.2 ∈ t :=
      hψ _ (mem_product.mp (mem_filter.mp hz).1).2
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]
  rw [← he', ← he, ← sum_fiberwise_of_maps_to hφ]
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => hv _) (fun _ _ => hn _) (fun _ _ => hm _)

theorem Sparse.sub {s r : Finset A} {φ : A → J} {bad} {k}
    (h : Sparse s φ bad k) (hr : r ⊆ s) : Sparse r φ bad k := by
  refine ⟨h.inj.mono hr, fun a ha => le_trans (card_le_card ?_) (h.few a (hr ha))⟩
  intro x hx
  exact mem_neighbors.mpr ⟨hr (mem_neighbors.mp hx).1,(mem_neighbors.mp hx).2⟩

/-- Cluster sparsity criterion. -/
def Thin (s : Fam (Finset A)) (φ : Fam (Row → A → J))
    (w : Fam (Row → J → ℝ)) : Prop :=
  ∀ i j k : Row, i ≠ j → i ≠ k → j ≠ k → ∀ t : Fam J,
    ∃ bad : Fam (Finset (J × J)), ∃ m : Fam ℕ,
      (pairMass (w i) bad ≪≪[modest] 1) ∧ (↑m ≪[modest] 1) ∧
      Ev (Sparse (cluster s (φ j) (φ k) t) (fun z => φ i z.1) bad m)

/-- Keep a significant piece choosing *one* bottleneck factor. -/
private theorem bottleneck {r : Fam (Finset A)} {g : Fam (A → ℝ)}
    (h : 1 ≪[modest] ∑ a ∈ r, g a)
    (f : Fam (Row → A → ℝ)) :
    ∃ i : Row, ∃ s : Fam (Finset A), Ev (s ⊆ r) ∧
      (1 ≪[modest] ∑ a ∈ s, g a) ∧
      Ev (∀ a ∈ s, ∀ j, f i a ≤ f j a) := by
  classical
  have hex : Ev (∃ p : A → Row, ∀ a j, f (p a) a ≤ f j a) := always (by
    intro; exact Classical.skolem.mp fun a => by
      simpa using exists_min_image univ (fun i => f i a) univ_nonempty)
  obtain ⟨p,hp⟩ := ev_exists.mp hex
  by_contra hn
  apply not_saving.mpr h
  refine Saving.congr_left ?_ (always (sum_fiberwise_of_maps_to (g:=p)
    (fun _ _ => mem_univ _) g))
  refine Saving.sum (fun i _ => ?_) (always one_ne_zero)
  intro hi
  exact hn ⟨i,_,always (by intro; exact filter_subset ..),hi,
    hp.mono (fun _ hj a ha => by rw [← (mem_filter.mp ha).2]; exact hj a)⟩

theorem Thin.sub {s r : Fam (Finset A)} {φ : Fam (Row → A → J)}
    {w : Fam (Row → J → ℝ)}
    (h : Thin s φ w) (hr : Ev (r ⊆ s)) : Thin r φ w := by
  intro i j k hij hik hjk t
  obtain ⟨_,_,ha,hb,hc⟩ := h i j k hij hik hjk t
  exact ⟨_,_,ha,hb,(hr.and hc).mono fun _ hi => hi.2.sub (cluster_mono hi.1)⟩

private theorem rotate (i : Row) :
    ∃ j k : Row, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ univ = {i,j,k} := by
  fin_cases i
  · exact ⟨1,2,by decide⟩
  · exact ⟨0,2,by decide⟩
  · exact ⟨0,1,by decide⟩

/-- Abstract trilinear significance lemma. -/
theorem Thin.point {s : Fam (Finset A)} {φ : Fam (Row → A → J)}
    {w : Fam (Row → J → ℝ)} (hs : Thin s φ w)
    {t : Fam (Finset J)} (hφ : Ev (∀ i a, φ i a ∈ t))
    (hw : Ev (∀ i v, 0 ≤ w i v))
    (he : ∀ i : Row, (∑ v ∈ t, w i v) ≪[modest] 1)
    {f : Fam (Row → A → ℝ)} (hf : Ev (∀ i a, f i a ^ 2 ≤ w i (φ i a)))
    (h : 1 ≪[modest] ∑ a ∈ s, ∏ i, f i a) :
    ∃ a : Fam A, Ev (a ∈ s) ∧ ∀ i : Row, 1 ≪[modest] f i a := by
  obtain ⟨i,r,hr,h,hm⟩ := bottleneck h (fun i a => f i a ^ 2)
  obtain ⟨j,k,hij,hik,hjk,e⟩ := rotate i
  let F : Fam (J → ℝ) := fun v =>
    ∑ z ∈ cluster r (φ j) (φ k) v, f i z.1 ^ 2
  have hb : Ev ((∑ a ∈ r, ∏ l, f l a)^2 ≤
      (∑ v ∈ t, w j v) * ∑ v ∈ t, F v * w k v) := by
    filter_upwards [hφ,hw,hf] with n hφ hw hf
    unfold F
    refine cluster_bound (φ:=φ j) (ψ:=φ k) (f:=fun a => f i a ^ 2)
      (fun a _ => hφ j a) (fun a _ => hφ k a) (hw j) (hw k)
      (fun a _ => sq_nonneg (f i a)) (fun a _ => ?_)
    rw [e,prod_insert (by simp [hij,hik]), prod_insert (by simp [hjk]),
      prod_singleton,mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hf _ _) (hf _ _) (sq_nonneg _) (hw _ _))
      (sq_nonneg _)
  have hF : 1 ≪[modest] ∑ v ∈ t, F v * w k v := by price [hb,h,he j]
  obtain ⟨v,-,hv⟩ := weighted_significant (hw.mono fun _ hw _ _ => hw _ _) (he k) hF
  obtain ⟨bad,m,hbad,hk,hsp⟩ := hs.sub hr i j k hij hik hjk v
  obtain ⟨z,hz,hz'⟩ := focus hsp hk (hw.mono fun _ hw => hw i) hbad
    (hf.mono fun _ hf z _ => ⟨sq_nonneg (f i z.1),hf _ _⟩) hv
  have ha := hz.mono fun _ hz => (mem_cluster.mp hz).1
  exact ⟨z.1,(hr.and ha).mono (fun _ hi => hi.1 hi.2),
    fun l => by price [hz',(hm.and ha).mono fun _ hi => hi.1 _ hi.2 l]⟩


end Energy
end OAI.NumberTheory.Transcendence.MixedTate.Interpolation
