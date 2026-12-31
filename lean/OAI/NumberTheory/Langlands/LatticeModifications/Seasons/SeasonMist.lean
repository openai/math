module

public import OAI.NumberTheory.Langlands.PerformanceAnnual
public import OAI.NumberTheory.Langlands.DG.Mist

/-! # Annual wavering to a countably complete mist -/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Seasons
open Heart DG Filter
open scoped Ac

abbrev Bits (T : Type) := {s : Set T // s.Countable}

instance (T) : Nonempty (Bits T) := ⟨⟨∅,Set.countable_empty⟩⟩
instance (T) : IsDirectedOrder (Bits T) :=
  ⟨fun x y => ⟨⟨_,x.2.union y.2⟩,Set.subset_union_left,Set.subset_union_right⟩⟩

def bits (T : Type) : Mist where
  I := Bits T
  l := atTop
  proper := inferInstance
  inter := ⟨by
    intro S h g
    choose u e using fun i : S => mem_atTop_sets.mp (g _ i.2)
    have := h.to_subtype
    refine mem_atTop_sets.mpr ⟨⟨_,Set.countable_iUnion (fun i => (u i).2)⟩, ?_⟩
    exact fun j d s t => e ⟨s,t⟩ j (show (u ⟨s,t⟩).1 ⊆ j.1 from
      (Set.subset_iUnion (fun i => (u i).1) _).trans d)⟩

lemma seen {T} (x : T) : ∀ᶠ (s : Bits T) in (bits T).l, x ∈ s.1 :=
  (eventually_ge_atTop (⟨{x},Set.countable_singleton x⟩ : Bits T)).mono
    fun _ h => h (Set.mem_singleton _)

variable {I : Type} {U : UFrame I} [U.CI]

lemma diag {T : Type} {J : I → Type}
    (q : ∀ i, J i → T → Prop) (l : ∀ i, Filter (J i)) (proper : ∀ i, (l i).NeBot)
    (g : ∀ i t, ∀ᶠ j in l i, q i j t)
    (s : Bits T) :
    ∃ j : ∀ i, J i, ∀ t ∈ s.1, ∀ᶠ i in U.f, q i (j i) t := by
  have := s.2.to_subtype
  obtain ⟨r,inj⟩ := this.exists_injective_nat
  obtain ⟨w,h⟩ := UFrame.CI.exists_tendsto U
  have ok i : ∃ j, ∀ t : s.1, r t ≤ w i → q i j t := by
    have : Set.Finite {t | r t ≤ w i} :=
      (Set.finite_Iic (w i)).preimage inj.injOn
    exact ((eventually_all_finite this).mpr fun t _ => g i t).exists
  choose j e using ok
  exact ⟨j, fun t a => (h.eventually (eventually_ge_atTop (r ⟨t,a⟩))).mono
    fun i b => e i ⟨t,a⟩ b⟩

variable {H : I → Heart} {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    [Serre.Available.{0}]
    (w : Seasons U H N)

local notation "P" => plan U H

omit [U.CI] in
lemma later {J : Type} (l : Filter J)
    (F G : AF (P).cat (P).cat) (z : ∀ X, J → Mor (F X) (G X))
    (h : ∀ X Y f, ∀ᶠ j in l, F.map ((P).map X Y f) ≫ₐ z Y j = z X j ≫ₐ G.map ((P).map X Y f))
    {X Y} (g : Mor X Y) :
    ∀ᶠ j in l, F.map g ≫ₐ z Y j = z X j ≫ₐ G.map g := by
  obtain ⟨W, s, f, hs, he⟩ := (P).roof g
  filter_upwards [h W X s,h W Y f] with j e t
  apply (F.map_isIso hs).cancel_left.mp
  rw [← Mor.seq_assoc, ← AF.map_seq, he, t, ← he, AF.map_seq,
    ← Mor.seq_assoc, ← e, Mor.seq_assoc]

public lemma wave (h : ∀ i, (w.t i).Vibrates) : ∃ m : Mist, m.Wavering w.stage := by
  let T := Σ X Y : (P).cat, ∀ i, Mor (X.rep i) (Y.rep i)
  refine ⟨bits T, ?_⟩
  intro a b e
  choose J l p u g using fun i => h i a b e
  let q i (j : J i) (f : T) :=
    (w.t i).map (f.2.2 i) (aid a) ≫ₐ (u i j _).hom =
      (u i j _).hom ≫ₐ (w.t i).map (f.2.2 i) (aid b)
  choose j d using diag (U := U) q l p (fun i f => g i (f.2.2 i))
  let v (X : (P).cat) s : IsoA (w.stage X a) (w.stage X b) :=
    (P).iso _ _ fun i => u i (j s i) (X.rep i)
  refine ⟨v,later _ (w.stage.right a) (w.stage.right b) (fun X s => (v X s).hom) ?_⟩
  intro X Y f
  simp only [BiAF.right,v,ULPlan.iso,stage_map,← (P).map_seq]
  refine (seen (⟨X,Y,f⟩ : T)).mono fun s z => (P).map_congr_ae _ _ (d s _ z)

end OAI.NumberTheory.Langlands.LatticeModifications.Seasons
