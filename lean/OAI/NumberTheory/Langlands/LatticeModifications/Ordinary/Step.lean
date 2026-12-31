module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ordinary.Defs
public import OAI.NumberTheory.Langlands.RankLimit
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Inserting a step

Suppose at a fixed raw component we additionally have a filter of angles,
with units constant over angles. We can build tests in the rank limit of
cuts for those angles. Hits, fits, etc. on the joint raw-angle filter
transfer (testing **all** stepped tests is essential). Even `Lower`
transfers: at a fixed raw component there is a uniform finite bound on
the number of tests contributing to a lower witness.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ordinary

open Filter Topology

section fixed

variable {J : Type*} {V : UFrame J} {X : J → Type*} {Y : Type*}
variable [∀ j, Lattice (X j)] [∀ j, BoundedOrder (X j)] [∀ j, Ranked (X j)]
variable [Lattice Y] [BoundedOrder Y] [Ranked Y]
variable (f : RankLimit V X (fun _ ↦ 1) Y)
variable {s t : ∀ j, Set (X j)} {L : ∀ j, X j} {a b : ℝ}

/-- Induced tests in a rank limit. -/
def stepSet (s : ∀ j, Set (X j)) : Set Y :=
  f '' {x | ∀ᶠ j in V.f, x j ∈ s j}

lemma stepSet_mono (h : ∀ᶠ j in V.f, s j ⊆ t j) : stepSet f s ⊆ stepSet f t :=
  Set.image_mono (fun _ hx => (hx.and h).mono fun _ h => h.2 h.1)


private lemma tendsto_gap (x y) :
    Tendsto (fun j => gap (x j) (y j)) V.f (𝓝 (gap (f x) (f y))) := by
  simpa using f.tendsto_gap x y

private lemma tendsto_rk (x) :
    Tendsto (fun j => rk (x j)) V.f (𝓝 (rk (f x))) := by
  simpa using f.tendsto_rk x

lemma pass_stepSet (h : ∀ᶠ j in V.f, Pass (s j) a (L j)) :
    Pass (stepSet f s) a (f L) := by
  rintro _ ⟨x, hx, rfl⟩
  exact le_of_tendsto (tendsto_gap f x L) ((h.and hx).mono fun _ h => h.1 _ h.2)

lemma eventually_pass (h : Pass (stepSet f s) a (f L)) (hab : a < b) :
    ∀ᶠ j in V.f, Pass (s j) b (L j) := by
  simp only [Pass, V.eventually_forall]
  intro x
  by_cases hx : ∀ᶠ j in V.f, x j ∈ s j
  · have lt := (h _ ⟨x, hx, rfl⟩).trans_lt hab
    filter_upwards [(tendsto_gap f x L).eventually (gt_mem_nhds lt)] with j hj _
    exact hj.le
  · exact (Ultrafilter.eventually_not.mpr hx).mono (fun _ h h' => absurd h' h)

lemma forces_stepSet (hf : Function.Surjective f)
    (h : ∀ᶠ j in V.f, Forces (s j) (t j) a b) {c : ℝ} (hc : c < a) :
    Forces (stepSet f s) (stepSet f t) c b := by
  intro y hy
  obtain ⟨x, rfl⟩ := hf y
  exact pass_stepSet f ((h.and (eventually_pass f hy hc)).mono fun _ h => h.1 _ h.2)

private lemma tendsto_sup {N : ℕ} (R : ∀ j, Fin N → X j) :
    Tendsto (fun j ↦ rk (Finset.univ.sup (R j))) V.f
      (𝓝 (rk (Finset.univ.sup fun k => f (fun j => R j k)))) := by
  let r := fun k j => R j k
  change Tendsto _ _ (𝓝 (rk (Finset.univ.sup (f ∘ r))))
  rw [← map_finset_sup f _ r]
  have he (j) : Finset.univ.sup (R j) = Finset.univ.sup r j := by
    rw [Finset.sup_apply]
  simpa only [← he] using tendsto_rk f (Finset.univ.sup r)

lemma lower_stepSet (p C r : ℝ) (hp : 0 < p)
    (h : ∀ᶠ j in V.f, ∃ (N : ℕ) (R : Fin N → X j),
      (∀ k, R k ∈ s j) ∧ N * p ≤ C ∧ r ≤ rk (Finset.univ.sup R)) :
    ∃ (N : ℕ) (R : Fin N → Y),
      (∀ k, R k ∈ stepSet f s) ∧ N * p ≤ C ∧ r ≤ rk (Finset.univ.sup R) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (C/p)
  let P (j : J) (N : ℕ) (R : Fin N → X j) :=
    (∀ k, R k ∈ s j) ∧ N * p ≤ C ∧ r ≤ rk (Finset.univ.sup R)
  obtain ⟨N, hN⟩ : ∃ N : Fin m, ∀ᶠ j in V.f, ∃ R, P j N R := by
    by_contra! hn
    have hn' : ∀ᶠ j in V.f, ∀ N : Fin m, ¬∃ R, P j N R :=
      eventually_all.mpr fun N => by simpa using hn N
    obtain ⟨j, hj, N, R, hR⟩ := (hn'.and h).exists
    have : (N : ℝ) < m := ((le_div_iff₀ hp).mpr hR.2.1).trans_lt hm
    exact hj ⟨N, Nat.cast_lt.mp this⟩ ⟨R, hR⟩
  obtain ⟨R, hR⟩ := V.eventually_exists.mp hN
  obtain ⟨j, hj⟩ := hR.exists
  exact ⟨N, _, fun k ↦ ⟨_, hR.mono (fun _ h => h.1 k), rfl⟩, hj.2.1,
    ge_of_tendsto (tendsto_sup f R) (hR.mono fun _ h => h.2.2)⟩

end fixed

variable {I : Type*} {U : UFrame I} {J : I → Type*} {V : ∀ i, UFrame (J i)}
variable {X : Sigma J → Type*} [∀ j, Lattice (X j)] [∀ j, BoundedOrder (X j)]
  [∀ j, Ranked (X j)]
variable {Y : I → Type*} [∀ i, Lattice (Y i)] [∀ i, BoundedOrder (Y i)] [∀ i, Ranked (Y i)]
variable (f : ∀ i, RankLimit (V i) (fun j => X ⟨i, j⟩) (fun _ ↦ 1) (Y i))

def stepTests (t : ∀ j, ℕ → Set (X j)) (i) (n : ℕ) : Set (Y i) :=
  stepSet (f i) (fun j => t ⟨i, j⟩ n)

def step (L : ∀ j, X j) (i) : Y i := f i (fun j => L ⟨i, j⟩)

variable {t : ∀ j, ℕ → Set (X j)} {L : ∀ j, X j}
variable {p d : I → ℝ} {v : ℝ}

lemma stepTests_mono (h : ∀ᶠ j in (U.bind V).f, Monotone (t j)) :
    ∀ᶠ i in U.f, Monotone (stepTests f t i) :=
  (U.eventually_bind.mp h).mono fun _ hi _ _ h ↦ stepSet_mono _ (hi.mono fun _ hj => hj h)

lemma hits_step (hp : ∀ᶠ i in U.f, 0 < p i) :
    Hits U p (stepTests f t) (step f L) ↔ Hits (U.bind V) (fun j => p j.1) t L := by
  constructor <;> intro h n ε he
  · apply U.eventually_bind.mpr
    filter_upwards [hp, h n _ (half_pos he)] with i hp hi
    exact eventually_pass (f i) hi (mul_lt_mul_of_pos_right (half_lt_self he) hp)
  · filter_upwards [U.eventually_bind.mp (h n ε he)] with i hi
    exact pass_stepSet (f i) hi

lemma fits_step (hd : ∀ᶠ i in U.f, 0 < d i) :
    Fits U d v (step f L) ↔ Fits (U.bind V) (fun j => d j.1) v L := by
  constructor <;> intro h ε he
  · apply U.eventually_bind.mpr
    filter_upwards [hd, h _ (half_pos he)] with i hd hi
    have e := hi.trans_lt (mul_lt_mul_of_pos_right (by linarith : v+ε/2 < v+ε) hd)
    exact (tendsto_rk (f i) (fun j => L ⟨i, j⟩)).eventually (ge_mem_nhds e)
  · filter_upwards [U.eventually_bind.mp (h ε he)] with i hi
    exact le_of_tendsto (tendsto_rk (f i) _) hi

lemma valid_step (hp : ∀ᶠ i in U.f, 0 < p i) (hd : ∀ᶠ i in U.f, 0 < d i) :
    Valid U p d v (stepTests f t) (step f L) ↔
      Valid (U.bind V) (fun j => p j.1) (fun j => d j.1) v t L :=
  ⟨fun h => ⟨(fits_step f hd).mp h.fits, (hits_step f hp).mp h.hits⟩,
    fun h => ⟨(fits_step f hd).mpr h.fits, (hits_step f hp).mpr h.hits⟩⟩

lemma Upper.step (h : Upper (U.bind V) (fun j => p j.1) (fun j => d j.1) v t) :
    Upper U p d v (stepTests f t) := by
  intro n B hb ε he
  filter_upwards [U.eventually_bind.mp (h n B hb ε he)] with i hi
  intro N R hR bd
  choose A hA hRA using hR
  rw [← funext hRA]
  apply le_of_tendsto (tendsto_sup (f i) (fun j k => A k j))
  have hA' : ∀ᶠ j in (V i).f, ∀ k, A k j ∈ t ⟨i, j⟩ n := eventually_all.mpr hA
  filter_upwards [hi, hA'] with j hj ha
  exact hj _ _ ha bd

lemma Lower.step (h : Lower (U.bind V) (fun j => p j.1) (fun j => d j.1) v t)
    (hp : ∀ᶠ i in U.f, 0 < p i) :
    Lower U p d v (stepTests f t) := by
  intro ε he
  obtain ⟨n, B, hb, hB⟩ := h ε he
  refine ⟨n, B, hb, ?_⟩
  filter_upwards [hp, U.eventually_bind.mp hB] with i hp h
  exact lower_stepSet (f i) _ _ _ hp h

end OAI.NumberTheory.Langlands.LatticeModifications.Ordinary
