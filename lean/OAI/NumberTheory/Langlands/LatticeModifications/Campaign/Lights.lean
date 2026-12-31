module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Lookout

/-!
# Toll bridge — countable pole lists

A countable list of good bills that suffices as detector **regardless
of tuning parameters**. Intended for pressure-in-mean, where the list
must be independent of a scalar evaluation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign

open Filter Topology Set

variable {I : Type*} {S : I → Type*} {U : UFrame I}
  {X D : Type} {A : Type*}

open Sampling

variable {J F : Type} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]
  {G : Plaques J D}

variable [SMul J X]
variable [Lattice A] [Ranked A] [Lowers A] [OrderBot A]
  {P : Surface (U.Sky S) A} {W : Wharf P X D F}
  {p : Port G X F}


/-- Certificate: contains detectors with arbitrarily small error,
at arbitrarily small markdown depending on error. -/
def Lights (s : Set (Bill X D F × ℝ)) (p : Port G X F)
    (area : F → ℝ) (r : ℕ) (K H T : ℝ) :=
  ∀ d > 0, ∃ ε ∈ Ioc 0 d, ∀ m > 0, ∃ μ ∈ Ioc 0 m, ∃ l : Lookout X D F,
    l.Alert p area r K H T ε μ ∧ ∀ b ∈ l.watch, (b,l.R) ∈ s

variable {s : Set (Bill X D F × ℝ)} {area : F → ℝ} {r : ℕ}
  {K H T : ℝ}

lemma Lights.strikes (ls : Lights s p area r K H T)
    (bank : W.Bankable p area r K)
    (rich : P.Rich (W.registry.country U))
    {h g : D → X → ℝ} (high : ∀ z x, h z x ≤ H) {t : ℝ} (low : t ≤ T)
    (law : W.TollLaw p h g t)
    {a : A} (ha : W.registry.Strikes P a g)
    (pay : ∀ b R, (b,R) ∈ s → ∀ z ∈ b.sel,
      max (g z b.x) 0 < h z b.x → P.Covers a (W.pole b R) (fun _ => h z b.x)) :
    W.registry.Strikes P a h := by
  have cap : Capped h := ⟨_,high⟩
  obtain ⟨k,hk⟩ := Registry.bid_finite_tail rich cap
  apply (Registry.bid_le rich cap).mp
  apply gap_nonpos.mp
  by_contra! big
  obtain ⟨d,dp,small⟩ := exists_pos_mul_lt big (max k 0 + 1)
  obtain ⟨ε,⟨ep,ed⟩,ok⟩ := ls d dp
  obtain ⟨m,mp,tune⟩ := law ε ep
  obtain ⟨μ,⟨up,um⟩,l,alert,sub⟩ := ok m mp
  have sum := add_le_add (tail_gap_lower hk ep)
    (alert.use ep.le high low bank rich (tune.weaken le_rfl um) ha
      (fun _ hb _ hz act => (pay _ _ (sub _ hb) _ hz act).down
        (fun _ _ => sub_le_self _ (by positivity))))
  have bound := (gap_triangle ..).trans sum
  refine small.not_ge (bound.trans ?_)
  nlinarith [le_max_left k 0, le_max_right k 0]

lemma Port.Looped.lights {good : Bill X D F → Prop}
    (loop : p.Looped area good r) (high : 0 ≤ H) (K T D₀ : ℝ) :
    ∃ s : Set (Bill X D F × ℝ), s.Countable ∧
      (∀ b R, (b,R) ∈ s → D₀ ≤ R ∧ 0 < R ∧ p.honest b ∧ good b ∧ b.sel.Nonempty) ∧
      Lights s p area r K H T := by
  let e (n : ℕ) := 1 / ((n : ℝ) + 1)
  have ep n : 0 < e n := by unfold e; positivity
  choose l depth ready alert using fun n m => loop.spot high (ep n) (ep m) K T D₀
  refine ⟨⋃ n, ⋃ m, ((fun b => (b,(l n m).R)) '' (l n m).watch),
    countable_iUnion fun n => countable_iUnion fun m =>
      (l n m).watch.finite_toSet.countable.image _, ?_, ?_⟩
  · intro b R h
    obtain ⟨n,h⟩ := mem_iUnion.mp h
    obtain ⟨m,_,hb,E⟩ := mem_iUnion.mp h
    cases E
    exact ⟨depth n m,(l n m).pos,(ready n m).honest _ hb,
      (ready n m).good _ hb,(ready n m).sel _ hb⟩
  · intro d dp
    obtain ⟨n,hd⟩ := exists_nat_one_div_lt dp
    refine ⟨_,⟨ep n,hd.le⟩, fun d' dp' => ?_⟩
    obtain ⟨m,hm⟩ := exists_nat_one_div_lt dp'
    exact ⟨_,⟨ep m,hm.le⟩,_,alert n m,fun _ hb =>
      mem_iUnion₂.mpr ⟨n,m,_,hb,rfl⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
