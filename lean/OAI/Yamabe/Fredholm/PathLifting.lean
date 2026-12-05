module
public import OAI.Yamabe.Fredholm.SignLocalSystem

namespace OAI

/-!
# Path lifting in a sign local system
-/

public section
namespace Yamabe.Fredholm.SignBundle

open unitInterval Set Filter Topology

variable {B : Type*} {P : B → Type*} [TopologicalSpace B] [∀ b, Torsor ℤˣ (P b)]
    {D : SignBundle P}

theorem ContinuousSectionOn.smul {X : Type*} [TopologicalSpace X] {f : X → B}
    {s : (i : X) → P (f i)} {u : Set X}
    (h : D.ContinuousSectionOn f s u) (hd : D.Coherent) (a : ℤˣ) : D.ContinuousSectionOn f (fun i => a • s i) u :=
  fun i hi => (h i hi).smul hd a

theorem ContinuousSection.smul {X : Type*} [TopologicalSpace X] {f : X → B} {s : (i : X) → P (f i)}
    (h : D.ContinuousSection f s) (hd : D.Coherent) (a : ℤˣ) : D.ContinuousSection f (fun i => a • s i) :=
  fun i => (h i).smul hd a

private theorem splice (hd : D.Coherent) (f : I → B) (a b : I) (hab : a ≤ b)
    (ha : ∃ s, D.ContinuousSectionOn f s (Icc 0 a)) (hb : ∃ s, D.ContinuousSectionOn f s (Icc a b)) :
    ∃ s, D.ContinuousSectionOn f s (Icc 0 b) := by
  obtain ⟨s, hs⟩ := ha
  obtain ⟨t, ht⟩ := hb
  let u i := (s a /ₛ t a) • t i
  have hu : D.ContinuousSectionOn f u _ := ht.smul hd _

  refine ⟨fun i => if i ≤ a then s i else u i, ?_⟩
  rw [← Icc_union_Icc_eq_Icc (show (0 : I) ≤ a from bot_le) hab]
  refine ContinuousSectionOn.closed_union (hs.congr ?_) (hu.congr ?_) isClosed_Icc isClosed_Icc
  · exact fun i hi => (ite_eq_left hi.2).symm
  · intro i hi
    by_cases hia : i ≤ a
    · have : i = a := le_antisymm hia hi.1
      subst i
      simp [u]
    · exact (ite_eq_right hia).symm

/-- A prescribed orientation extends along any good path. -/
theorem lift (hd : D.Coherent) (f : I → B) (hf : Continuous f) (hg : ∀ i, D.admissible (f i))
    (t : I) (o : P (f t)) : ∃ s, D.ContinuousSection f s ∧ s t = o := by
  have step (i : I) : ∃ u : Set I, i ∈ u ∧ IsOpen u ∧ ∃ s, D.ContinuousSectionOn f s u := by
    have hc : ∀ᶠ j in 𝓝 i, D.Chart (f i) (f j) :=
      ((hf.tendsto i).eventually (hd.eventually_chart (hg i))).mono fun j hj => hj (hg j)
    obtain ⟨u, hu, ho, hi⟩ := mem_nhds_iff.mp hc
    exact ⟨u, hi, ho, _, on_chart (f i) (Classical.ofNonempty) (fun j hj => hu hj)
      hf.continuousOn (fun j _ => hg j)⟩
  choose u hu ho hs using step
  obtain ⟨a, ha, hm, ⟨n,hn⟩, h⟩ := exists_monotone_Icc_subset_open_cover_unitInterval ho
    (fun i _ => mem_iUnion.mpr ⟨i,hu i⟩)

  have aux (m : ℕ) : ∃ s, D.ContinuousSectionOn f s (Icc 0 (a m)) := by
    induction m with
    | zero =>
      rw [ha, Icc_self]
      obtain ⟨s,hs⟩ := hs 0
      exact ⟨s, hs.mono (singleton_subset_iff.mpr (hu 0))⟩
    | succ m ih =>
      refine splice hd f _ _ (hm (Nat.le_succ m)) ih ?_
      obtain ⟨i,hi⟩ := h m
      obtain ⟨s,hs⟩ := hs i
      exact ⟨s,hs.mono hi⟩
  obtain ⟨s,hs⟩ := aux n
  rw [hn n le_rfl, ← unitInterval.univ_eq_Icc, on_univ_iff] at hs
  exact ⟨_, hs.smul hd (o /ₛ s t), sdiv_smul _ _⟩

variable {X : Type*}

omit [∀ b, Torsor ℤˣ (P b)] in
theorem ContinuousSectionOn.identify_constant [TopologicalSpace X] {f : X → B}
    {s : (i : X) → P (f i)} {u : Set X}
    (hs : D.ContinuousSectionOn f s u) (hu : IsPreconnected u) {a : B} (hc : ∀ i ∈ u, D.Chart a (f i))
    {i j} (hi : i ∈ u) (hj : j ∈ u) :
    D.identify a (f i) (s i) = D.identify a (f j) (s j) :=
  lc_constant hu _ (fun k hk => (hs k hk).identify_eq (hc k hk)) hi hj

/-- Stability under joint convergence of paths; convergence of the lifts anywhere
implies convergence everywhere. No continuity in the family parameter required. -/
theorem lift_lim (hd : D.Coherent) (l : Filter X) (f : X → I → B) (g : I → B)
    (h : ∀ i, Tendsto (Function.uncurry f) (l ×ˢ 𝓝 i) (𝓝 (g i)))
    (s : ∀ x i, P (f x i)) (t : ∀ i, P (g i))
    (hs : ∀ᶠ x in l, D.ContinuousSection (f x) (s x)) (ht : D.ContinuousSection g t)
    (a b : I) (ha : D.Converges l (f · a) (s · a) (g a) (t a)) :
    D.Converges l (f · b) (s · b) (g b) (t b) := by
  let R i := D.Converges l (f · i) (s · i) (g i) (t i)

  refine Eq.mp (lc_constant isPreconnected_univ R ?_ (mem_univ a) (mem_univ b)) ha
  intro i _
  have hc := hd.eventually_chart (ht i).admissible
  have hc' : ∀ᶠ j in 𝓝 i, D.Chart (g i) (g j) :=
    ((ht i).tends.eventually hc).mono fun j hj => hj (ht j).admissible
  obtain ⟨u, hu, v, hv, huv⟩ := mem_prod_iff.mp ((h i).eventually hc)
  obtain ⟨c,d,hi,w,hvw⟩ := exists_Icc_mem_subset_of_mem_nhds (inter_mem hv hc')
  have go (z y : I) (hz : z ∈ Icc c d) (hy : y ∈ Icc c d) (hr : R z) : R y := by
    have hc'' : ∀ j ∈ Icc c d, D.Chart (g i) (g j) := fun _ hj => (hvw hj).2
    have htend : Tendsto (f · y) l (𝓝 (g y)) :=
      (h y).comp (show Tendsto (fun x => (x, y)) l (l ×ˢ 𝓝 y) from
        tendsto_id.prodMk tendsto_const_nhds)
    refine (hc'' y hy).lim (ht y).admissible (hs.mono fun x hx => (hx y).admissible) htend ?_
    have hw : IsPreconnected (Icc c d) := isPreconnected_Icc
    filter_upwards [hu, hs, Converges.identify_eq hr (hc'' z hz)] with x hx hs he
    have hc3 : ∀ j ∈ Icc c d, D.Chart (g i) (f x j) :=
      fun j hj => @huv (x,j) ⟨hx, (hvw hj).1⟩ (hs j).admissible
    exact ((hs.on _).identify_constant hw hc3 hy hz).trans
      (he.trans ((ht.on _).identify_constant hw hc'' hz hy))

  rw [nhdsWithin_univ]
  filter_upwards [w] with j hj using propext ⟨go _ _ hj hi, go _ _ hi hj⟩

end Yamabe.Fredholm.SignBundle

end

end OAI
