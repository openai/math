module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.Dehomogenization
public import OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.Weight

/-!
# Fixed-variable degree bounds for arbitrary ideals
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Groebner

open MvPolynomial
open scoped MonomialOrder

variable {σ τ K : Type} [Field K] {n d r : ℕ} {s : Set (MvPolynomial σ K)}

theorem Generated.mono {I : Ideal (MvPolynomial σ K)}
    (h : Generated I d) (l : d ≤ r) : Generated I r := by
  obtain ⟨s, rfl, hs⟩ := h
  exact ⟨s, rfl, fun p hp => (hs p hp).trans l⟩

theorem Bounded.mono {G : Finset (MvPolynomial σ K)}
    (h : Bounded G d) (l : d ≤ r) : Bounded G r :=
  ⟨h.1.trans l, fun p hp => (h.2 p hp).trans l⟩

def cert (s : Set (MvPolynomial σ K)) (r : ℕ) : Submodule K (MvPolynomial σ K) :=
  restrictTotalDegree σ K r * Submodule.span K s

theorem restrict_mono (h : d ≤ r) :
    restrictTotalDegree σ K d ≤ restrictTotalDegree σ K r :=
  fun _ hp => (mem_restrictTotalDegree ..).mpr (((mem_restrictTotalDegree ..).mp hp).trans h)

theorem submodule_mul_mono {A : Type} [CommRing A] [Algebra K A]
    {S T U V : Submodule K A} (h : S ≤ U) (g : T ≤ V) :
    S*T ≤ U*V := Submodule.smul_mono h g

theorem cert_mono (h : d ≤ r) : cert s d ≤ cert s r :=
  submodule_mul_mono (restrict_mono h) le_rfl

theorem cert_subset (s : Set (MvPolynomial σ K)) (r : ℕ) :
    cert s r ≤ (Ideal.span s).restrictScalars K := by
  have l : Submodule.span K s ≤ (Ideal.span s).restrictScalars K :=
    Submodule.span_le.mpr Ideal.subset_span
  exact Submodule.mul_le.mpr fun a _ _ b => Ideal.mul_mem_left _ a (l b)

theorem cert_trans {t : Set (MvPolynomial σ K)} (h : t ⊆ cert s d) (r : ℕ) :
    cert t r ≤ cert s (r+d) := by
  unfold cert
  refine (submodule_mul_mono le_rfl (Submodule.span_le.mpr h)).trans ?_
  rw [cert, ← mul_assoc]
  refine submodule_mul_mono ?_ le_rfl
  -- also follows by restrictTotalDegree_mul (Groups/Moment)
  exact Submodule.mul_le.mpr fun p hp q hq =>
    (mem_restrictTotalDegree ..).mpr ((totalDegree_mul p q).trans
      (Nat.add_le_add ((mem_restrictTotalDegree ..).mp hp) ((mem_restrictTotalDegree ..).mp hq)))

open _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.Bound

theorem card_option (σ : Type*) [Finite σ] :
    Nat.card (Option σ) = Nat.card σ + 1 := by
  cases nonempty_fintype σ
  simp [Nat.card_eq_fintype_card]

namespace Dense

def patchCost (n : ℕ) : Bound :=
  (Cones.cost (n+1)).comp (arg + 1) + 1

theorem piece_patch {t : Set (MvPolynomial (Option σ) K)}
    (h : ∀ q ∈ t, q.IsHomogeneous d) (r : ℕ) :
    (piece (Ideal.span t) r).map affinePatch.toLinearMap ≤ cert (affinePatch '' t) r := by
  rw [piece_span h]
  split
  · rw [mul_comm, Submodule.map_mul, Submodule.map_span, patch_pieces]
    exact cert_mono (Nat.sub_le _ _)
  · simp

variable [Finite σ]

theorem patch_exists (hn : Nat.card σ ≤ n) (m : MonOrd σ)
    (hs : ∀ p ∈ s, p.totalDegree ≤ d) :
    ∃ G : Finset (MvPolynomial σ K), IsGB m (Ideal.span s) G ∧
      (∀ q ∈ G, q.totalDegree ≤ patchCost n d) ∧
      (G : Set (MvPolynomial σ K)) ⊆ cert s (patchCost n d) := by
  let t := {q : MvPolynomial (Option σ) K | q.IsHomogeneous d ∧ affinePatch q ∈ s}
  have eq : affinePatch '' t = s := by
    refine Set.Subset.antisymm (Set.image_subset_iff.mpr (fun _ hq => hq.2)) ?_
    intro p hp
    obtain ⟨q, hq, rfl⟩ := patch_lift (hs p hp)
    exact ⟨q, ⟨hq, hp⟩, rfl⟩
  have ht : ∀ q ∈ t, q.IsHomogeneous d := fun _ hq => hq.1
  have hj : Homogeneous (Ideal.span t) := homogeneous_span fun q hq => ⟨d, ht q hq⟩
  have deg : ∀ a ∈ corners (lifted m) (Ideal.span t), a.degree ≤ patchCost n d := by
    have hn' : Nat.card (Option σ) ≤ n+1 := by
      rw [card_option]; exact Nat.add_le_add_right hn _
    exact fun _ ha => (homogeneous_corner_bound _ hn' hj rfl
      (fun q hq => (ht q hq).totalDegree_le) ha).trans (Nat.le_succ _)
  refine ⟨patchGB m (Ideal.span t), ?_, ?_, ?_⟩
  · rw [← eq, ← Ideal.map_span]
    exact isGB_patchGB m hj
  · intro q hq
    obtain ⟨a, ha, rfl⟩ := mem_patchGB.mp hq
    exact (patch_totalDegree _).trans ((hj.row_hom ..).totalDegree_le.trans (deg a ha))
  · intro q hq
    obtain ⟨a, ha, rfl⟩ := mem_patchGB.mp hq
    apply cert_mono (deg a ha)
    rw [←eq]
    exact piece_patch ht _ ⟨_, mem_piece.mpr ⟨hj.row_hom .., row_mem ..⟩, rfl⟩

theorem corner_bound (hn : Nat.card σ ≤ n) (m : MonOrd σ)
    {I : Ideal (MvPolynomial σ K)} (hi : Generated I d) {e}
    (he : e ∈ corners m I) : e.degree ≤ patchCost n d := by
  obtain ⟨s, rfl, hs⟩ := hi
  obtain ⟨G, g, gd, -⟩ := patch_exists hn m hs
  obtain ⟨q, hq, rfl⟩ := g.has_corner he
  exact (degree_le_totalDegree m q).trans (gd q hq)

def divCost (n : ℕ) : Bound :=
  ((Weight.cost n).comp (patchCost n) + 1) * arg + patchCost n

theorem le_divCost (n d : ℕ) : d ≤ divCost n d :=
  (Nat.le_mul_of_pos_left d (Nat.succ_pos _)).trans le_self_add

theorem divide (hn : Nat.card σ ≤ n) (m : MonOrd σ)
    (hs : ∀ p ∈ s, p.totalDegree ≤ d) {p : MvPolynomial σ K} (hp : p.totalDegree ≤ d) :
    (nf m (Ideal.span s) p).totalDegree ≤ divCost n d ∧
      p - nf m (Ideal.span s) p ∈ cert s (divCost n d) := by
  obtain ⟨G, g, gd, gc⟩ := patch_exists hn m hs
  obtain ⟨w, hw⟩ := Weight.realize m hn (D := patchCost n d) (Nat.succ_pos _)
  obtain ⟨nd, nc⟩ := hw.divides g gd p
  refine ⟨nd.trans ((Nat.mul_le_mul_left _ hp).trans le_self_add), ?_⟩
  exact cert_trans gc _ (cert_mono (Nat.mul_le_mul (Nat.le_succ _) hp) nc)

theorem nf_bound (hn : Nat.card σ ≤ n) (m : MonOrd σ)
    {I : Ideal (MvPolynomial σ K)} (hi : Generated I d)
    {p : MvPolynomial σ K} (hp : p.totalDegree ≤ d) :
    (nf m I p).totalDegree ≤ divCost n d := by
  obtain ⟨s, rfl, hs⟩ := hi
  exact (divide hn m hs hp).1

end Dense

def countCost (n : ℕ) : Bound := (arg + const n + 1) ^ n

theorem count_mons [Finite σ] (hn : Nat.card σ ≤ n) (d : ℕ) :
    ({e : σ →₀ ℕ | e.degree ≤ d} : Set _).ncard ≤ countCost n d := by
  rw [card_degree_le]
  exact (Nat.choose_le_pow ..).trans
    ((Nat.pow_le_pow_left ((Nat.add_le_add_left hn d).trans (Nat.le_succ _)) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) hn))

theorem deg_mon (e : σ →₀ ℕ) : (monomial e (1 : K)).totalDegree = e.degree := by
  rw [totalDegree_monomial e one_ne_zero]
  exact (Finsupp.degree_apply e).symm

namespace Dense

variable [Finite σ]

def basisCost (n : ℕ) : Bound :=
  (countCost n).comp (patchCost n) +
  (divCost n).comp (arg + patchCost n)

theorem basis (hn : Nat.card σ ≤ n) (m : MonOrd σ)
    {I : Ideal (MvPolynomial σ K)} (hi : Generated I d) :
    Bounded (rgb m I) (basisCost n d) := by
  constructor
  · rw [← Set.ncard_coe_finset, ← Set.InjOn.ncard_image (isRGB_rgb m I).injOn_degree]
    refine ((Set.ncard_le_ncard ?_ (Finsupp.finite_of_degree_le _)).trans
      (count_mons hn (patchCost n d))).trans le_self_add
    rintro _ ⟨p, hp, rfl⟩
    exact corner_bound hn m hi ((isRGB_rgb m I).corner hp)
  · intro p hp
    obtain ⟨e, he, rfl⟩ := mem_rgb.mp hp
    have ed : (monomial e (1 : K)).totalDegree ≤ d + patchCost n d := by
      rw [deg_mon]; exact (corner_bound hn m hi he).trans le_add_self
    exact ((totalDegree_sub ..).trans (max_le (ed.trans (le_divCost n _))
      (nf_bound hn m (hi.mono le_self_add) ed))).trans le_add_self

end Dense

theorem totalDegree_rename_inj (f : τ → σ) (hf : Function.Injective f) (p : MvPolynomial τ K) :
    (rename f p).totalDegree = p.totalDegree := by
  refine le_antisymm (totalDegree_rename_le ..) ?_
  rw [totalDegree, Finset.sup_le_iff]
  intro e he
  have h := (mem_support_rename (i := ⟨f, hf⟩) p _).mpr ⟨e, he, rfl⟩
  have l : (e.mapDomain f).degree ≤ (rename f p).totalDegree :=
    (Finsupp.degree_apply _).le.trans (le_totalDegree h)
  rw [Finsupp.degree_mapDomain, Finsupp.degree_apply] at l
  exact l

theorem Generated.contract [Finite σ] {I : Ideal (MvPolynomial σ K)}
    (hi : Generated I d) (hn : Nat.card σ ≤ n) (f : τ → σ) (hf : Function.Injective f) :
    Generated (I.comap (rename f)) (Dense.basisCost n d) := by
  have : Finite τ := Finite.of_injective _ hf
  obtain ⟨m, -⟩ := exists_graded σ
  let i : τ ↪ σ := ⟨f, hf⟩
  let w := weighted (outside i) m
  let J := I.comap (rename f)
  have c : Contract w I (restrict w i) J i :=
    (compatible_restrict w i).contract_of_elim rfl (elim_outside i m)
  refine ⟨_, (isRGB_rgb (restrict w i) J).span, fun p hp => ?_⟩
  rw [←totalDegree_rename_inj _ i.injective]
  exact (Dense.basis hn w hi).2 _ (c.mem_rgb_iff.mpr hp)

open scoped Pointwise in
theorem cert_span :
    cert s d = Submodule.span K (((monomial · 1) '' {e | e.degree ≤ d}) * s) := by
  rw [←Submodule.span_mul_span, ←restrictSupport_eq_span]
  have : restrictTotalDegree σ K d = restrictSupport K {e | e.degree ≤ d} := by
    simp only [Finsupp.degree_apply]
    rfl
  rw [←this]; rfl

theorem exponent_degree_le {p : MvPolynomial σ K} {e} (he : e ∈ p.support) :
    e.degree ≤ p.totalDegree :=
  (Finsupp.degree_apply _).le.trans (le_totalDegree he)

namespace Dense

variable [Finite σ] (hn : Nat.card σ ≤ n) (m : MonOrd σ)
    (hs : ∀ p ∈ s, p.totalDegree ≤ d) (hr : divCost n d ≤ r)
include hn hs hr

theorem test_nf {p : MvPolynomial σ K} (hp : p.totalDegree ≤ d) {q} :
    nf m (Ideal.span s) p = q ↔
      p-q ∈ cert s r ∧
      q ∈ restrictSupport K {e | e.degree ≤ r ∧ e ∈ standard m (Ideal.span s)} := by
  constructor
  · rintro rfl
    obtain ⟨deg, sub⟩ := divide hn m hs hp
    exact ⟨cert_mono hr sub, (mem_restrictSupport_iff ..).mpr (fun _ he =>
      ⟨(exponent_degree_le he).trans (deg.trans hr), support_nf m _ p he⟩)⟩
  · rintro ⟨sub, supp⟩
    exact nf_eq.mpr ⟨cert_subset _ _ sub, fun _ he => ((mem_restrictSupport_iff ..).mp supp he).2⟩

theorem test_initial {e : σ →₀ ℕ} (he : e.degree ≤ d) :
    e ∈ initial m (Ideal.span s) ↔
      monomial e (1 : K) ∈ cert s r ⊔ restrictSupport K {a | a.degree ≤ r ∧ a ≺[m] e} := by
  rw [Submodule.mem_sup]
  constructor
  · intro ini
    obtain ⟨sub, supp⟩ := (test_nf hn m hs hr (p := monomial e 1) (by rwa [deg_mon])).mp rfl
    refine ⟨_, sub, _, (mem_restrictSupport_iff ..).mpr ?_, sub_add_cancel _ _⟩
    intro a ha
    obtain ⟨deg, std⟩ := (mem_restrictSupport_iff ..).mp supp ha
    refine ⟨deg, lt_of_le_of_ne ?_ ?_⟩
    · exact (m.le_degree ha).trans (by
        simpa [degree_monomial_eq one_ne_zero] using
          degree_nf_le m (Ideal.span s) (monomial e 1))
    · intro h; exact std (by rwa [m.toSyn.injective h])
  · rintro ⟨p, hp, q, hq, eq⟩
    by_contra h
    have : nf m (Ideal.span s) q = monomial e 1 := by
      apply nf_eq.mpr
      refine ⟨?_, nf_eq_self.mp (nf_monomial h _)⟩
      rw [←eq, add_comm, sub_add_eq_sub_sub, sub_self, zero_sub]
      exact neg_mem (show p ∈ Ideal.span s from cert_subset _ _ hp)
    have ne : q ≠ 0 := by
      intro heq; rw [heq, map_zero] at this
      classical
      simpa [coeff_monomial] using congrArg (coeff e) this
    have lt := ((mem_restrictSupport_iff ..).mp hq (m.degree_mem_support ne)).2
    have le := degree_nf_le m (Ideal.span s) q
    rw [this, degree_monomial_eq one_ne_zero] at le
    exact not_le.mpr lt le

end Dense
end OAI.NumberTheory.Transcendence.PeriodRelations.Groebner
