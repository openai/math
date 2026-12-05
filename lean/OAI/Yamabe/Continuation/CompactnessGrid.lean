module

public import Mathlib.Topology.Constructions
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Topology.Ultrafilter
public import Mathlib.Topology.Separation.Hausdorff

namespace OAI

/-!
# Compactness grids

An auxiliary formalism expressing compactness surrogates via ultrafilters.
-/

@[expose] public section
open Topology Filter

namespace Yamabe.Continuation.DegreeComparison

structure CompactFamily (I P W : Type) where
  X : I → Type
  [top : (i : I) → TopologicalSpace (X i)]
  observation : (i : I) → X i → W
  accepts : (i : I) → P → X i → Prop

namespace CompactFamily
attribute [instance] top

variable {I J P W : Type} [TopologicalSpace P] [TopologicalSpace W]

/-- Sufficient ultrafilter compactness conditions.

* `sep`, `inj`: observations separate solutions.
* `stable`: along any ultrafilter of solutions whose parameter converges,
the slot is eventually constant.
* `compact`: along such an ultrafilter, now with slot fixed throughout,
there is convergence to a solution; either genuine convergence in the slot,
or convergence through observations to a solution in a higher-ranked slot.
-/
structure Compactness (F : CompactFamily I P W) (r : I → ℕ) : Prop where
  continuous : ∀ i, Continuous (F.observation i)
  separates : ∀ {i j p} {x : F.X i} {y : F.X j},
    F.accepts i p x → F.accepts j p y → F.observation i x = F.observation j y → i = j
  inj : ∀ {i p} {x y : F.X i},
    F.accepts i p x → F.accepts i p y → F.observation i x = F.observation i y → x = y
  stable : ∀ {A : Type} (u : Ultrafilter A) (i : A → I)
    (p : A → P) (p₀ : P) (x : (a : A) → F.X (i a)),
    (∀ a, F.accepts (i a) (p a) (x a)) →
    Tendsto p u (𝓝 p₀) → ∃ j, ∀ᶠ a in u, i a = j
  compact : ∀ {A : Type} (u : Ultrafilter A) (i : I)
    (p : A → P) (p₀ : P) (x : A → F.X i),
    (∀ a, F.accepts i (p a) (x a)) →
    Tendsto p u (𝓝 p₀) →
      (∃ x₀, F.accepts i p₀ x₀ ∧ Tendsto x u (𝓝 x₀)) ∨
      ∃ j, r i < r j ∧ ∃ x₀, F.accepts j p₀ x₀ ∧
        Tendsto (fun a => F.observation i (x a)) u (𝓝 (F.observation j x₀))

def pull (F : CompactFamily I P W) (e : J → I) : CompactFamily J P W where
  X j := F.X (e j)
  observation j := F.observation (e j)
  accepts j := F.accepts (e j)

/-- Reindexing. -/
theorem Compactness.pull {F : CompactFamily I P W} {r : I → ℕ}
    (h : F.Compactness r) (e : J → I) (he : Function.Bijective e)
    (r' : J → ℕ) (hr : ∀ {j j'}, r (e j) < r (e j') → r' j < r' j') :
    (F.pull e).Compactness r' where
  continuous j := h.continuous (e j)
  separates hx hy heq := he.1 (h.separates hx hy heq)
  inj hx hy heq := h.inj hx hy heq
  stable u i p p₀ x hx hp := by
    obtain ⟨k, hk⟩ := h.stable u (fun a => e (i a)) p p₀ x hx hp
    obtain ⟨j, rfl⟩ := he.2 k
    exact ⟨j, hk.mono fun a h' => he.1 h'⟩
  compact u i p p₀ x hx hp := by
    rcases h.compact u (e i) p p₀ x hx hp with H|⟨j,hj,y,hy,hw⟩
    · exact Or.inl H
    obtain ⟨j,rfl⟩ := he.2 j
    exact Or.inr ⟨j, hr hj, y, hy, hw⟩

def splitRank (r : I → ℕ) (j : I × Bool) : ℕ :=
  2 * r j.1 + j.2.toNat

private theorem splitRank_lt (r : I → ℕ) {i j : I}
    (h : r i < r j) (a b : Bool) :
    splitRank r (i,a) < splitRank r (j,b) := by
  cases a <;> cases b <;> simp [splitRank] <;> omega

/-- Splitting each slot into an open and a closed part (only required to
cover solutions). -/
theorem Compactness.split {F : CompactFamily I P W} {r : I → ℕ}
    (h : F.Compactness r)
    (G : CompactFamily (I × Bool) P W)
    (e : (j : I × Bool) → G.X j → F.X j.1)
    (E : ∀ j, IsEmbedding (e j))
    (O : ∀ j x, G.observation j x = F.observation j.1 (e j x))
    (A : ∀ {j p x}, G.accepts j p x → F.accepts j.1 p (e j x))
    (U : (i : I) → Set (F.X i))
    (op : ∀ i, IsOpen (U i))
    (bit : ∀ j x, e j x ∈ U j.1 ↔ j.2 = false)
    (cover : ∀ {i p x}, F.accepts i p x →
      ∃ b y, G.accepts (i,b) p y ∧ e (i,b) y = x) :
    G.Compactness (splitRank r) where
  continuous j := by
    rw [show G.observation j = F.observation j.1 ∘ e j from funext (O j)]
    exact (h.continuous j.1).comp (E j).continuous
  separates := by
    rintro ⟨i,b⟩ ⟨j,c⟩ p x y hx hy heq
    rw [O, O] at heq
    have : i = j := h.separates (A hx) (A hy) heq
    subst j
    have hem : e (i,b) x = e (i,c) y := h.inj (A hx) (A hy) heq
    have : b = false ↔ c = false := (bit _ x).symm.trans
      ((show e (i,b) x ∈ U i ↔ e (i,c) y ∈ U i by rw [hem]).trans (bit _ y))
    cases b <;> cases c <;> simp_all only [Bool.true_eq_false, iff_true, true_iff]
  inj hx hy heq := by
    rw [O, O] at heq
    exact (E _).injective (h.inj (A hx) (A hy) heq)
  stable {L} u i p p₀ x hx hp := by
    obtain ⟨j,hj⟩ := h.stable u (fun a => (i a).1) p p₀ _ (fun a => A (hx a)) hp
    obtain ⟨b,hb⟩ : ∃ b, ∀ᶠ a in u, (i a).2 = b := by
      rcases (show (∀ᶠ a in u, (i a).2 = false) ∨ (∀ᶠ a in u, (i a).2 = true) from
        Ultrafilter.eventually_or.mp (Eventually.of_forall fun a => by cases (i a).2 <;> simp))
        with H|H
      · exact ⟨_, H⟩
      · exact ⟨_, H⟩
    exact ⟨(j,b), (hj.and hb).mono fun a ⟨hc,hd⟩ => Prod.ext hc hd⟩
  compact := by
    rintro L u ⟨i,b⟩ p p₀ x hx hp
    rcases h.compact u i p p₀ (fun a => e _ (x a)) (fun a => A (hx a)) hp with
      ⟨x₀,hx₀,ht⟩ | ⟨j,hj,x₀,hx₀,ht⟩
    · obtain ⟨c,y,hy,rfl⟩ := cover hx₀
      by_cases hbc : b = c
      · subst c
        exact Or.inl ⟨y,hy,(E _).tendsto_nhds_iff.mpr ht⟩
      have hct : c = true := by
        by_contra! hc
        have hc : c = false := by simpa using hc
        have hm : e (i,c) y ∈ U i := (bit _ y).mpr hc
        obtain ⟨a,ha⟩ := (ht.eventually ((op i).eventually_mem hm)).exists
        exact hbc (((bit _ (x a)).mp ha).trans hc.symm)
      subst c
      have hb : b = false := by simpa using hbc
      subst b
      refine Or.inr ⟨(i,true), ?_, y, hy, ?_⟩
      · simp [splitRank]
      · simp only [O]
        exact ((h.continuous i).tendsto _).comp ht
    · obtain ⟨c,y,hy,rfl⟩ := cover hx₀
      refine Or.inr ⟨(j,c), splitRank_lt r hj _ _, y, hy, ?_⟩
      simp only [O]
      exact ht

abbrev Solution (F : CompactFamily I P W) (i : I) : Type :=
  {v : P × F.X i // F.accepts i v.1 v.2}

private theorem eventually_lift {A X Y : Type} (f : X → Y) (g : A → Y)
    (u : Ultrafilter A) (hg : ∀ᶠ a in u, g a ∈ Set.range f) :
    ∃ k : A → X, ∀ᶠ a in u, f (k a) = g a := by
  obtain ⟨a,x,_⟩ := hg.exists
  have : Nonempty X := ⟨x⟩
  exact ⟨_, hg.mono (fun a ha => Function.invFun_eq ha)⟩

/-- Consequence for an arbitrary ultrafilter of solutions. -/
theorem Compactness.extract {F : CompactFamily I P W} {r : I → ℕ} (h : F.Compactness r)
    {A : Type} (u : Ultrafilter A) (i : A → I)
    (p : A → P) (p₀ : P) (x : (a : A) → F.X (i a))
    (hx : ∀ a, F.accepts (i a) (p a) (x a))
    (hp : Tendsto p u (𝓝 p₀)) :
    ∃ j y, F.accepts j p₀ y ∧
      Tendsto (fun a => F.observation _ (x a)) u (𝓝 (F.observation j y)) ∧
      ∀ᶠ a in u, r (i a) ≤ r j := by
  obtain ⟨k,hk⟩ := h.stable u i p p₀ x hx hp
  let g (j : I) (v : F.Solution j) := (v.val.1, F.observation j v.val.2)
  obtain ⟨z,hz⟩ := eventually_lift (g k) (fun a => (p a, F.observation _ (x a))) u
    (hk.mono fun a ha => by
      rw [← ha]
      exact ⟨⟨(p a,x a),hx a⟩, rfl⟩)
  have he : Tendsto (fun a => (z a).val.1) u (𝓝 p₀) :=
    hp.congr' (by
      filter_upwards [hz] with a ha
      exact congrArg Prod.fst ha.symm)
  have hw : (fun a => F.observation k (z a).val.2) =ᶠ[u] (fun a => F.observation _ (x a)) :=
    hz.mono fun a ha => congrArg Prod.snd ha
  rcases h.compact u k _ p₀ _ (fun a => (z a).property) he with
      ⟨y,hy,ht⟩ | ⟨j,hj,y,hy,ht⟩
  · exact ⟨k,y,hy,(((h.continuous k).tendsto _).comp ht).congr' hw,
      hk.mono fun a ha => by rw [ha]⟩
  exact ⟨j,y,hy,ht.congr' hw,hk.mono fun a ha => by rw [ha]; exact hj.le⟩

/-- Embedding into observation space on each slot. -/
theorem Compactness.embedding [T2Space W] {F : CompactFamily I P W} {r : I → ℕ} (h : F.Compactness r)
    (i : I) :
    IsEmbedding (fun v : F.Solution i => (v.val.1, F.observation i v.val.2)) := by
  constructor
  · rw [isInducing_iff_nhds]
    intro v
    apply le_antisymm
    · rw [← map_le_iff_le_comap]
      exact (continuous_subtype_val.fst.prodMk
        ((h.continuous i).comp continuous_subtype_val.snd)).tendsto v
    rw [le_iff_ultrafilter]
    intro u hu
    rw [← map_le_iff_le_comap] at hu
    have ht : Tendsto (fun y : F.Solution i => (y.val.1, F.observation i y.val.2))
        u (𝓝 (v.val.1, F.observation i v.val.2)) := hu
    rw [← tendsto_id', tendsto_subtype_rng]
    have hf := ht.fst_nhds
    have hs := ht.snd_nhds
    rcases h.compact u i _ _ _ (fun y => y.property) hf with
        ⟨x,hx,hx'⟩ | ⟨j,hj,x,hx,hx'⟩
    · have hxe : v.val.2 = x :=
        h.inj v.property hx (tendsto_nhds_unique hs
          (((h.continuous i).tendsto x).comp hx'))
      subst x
      exact hf.prodMk_nhds hx'
    · have hji : i = j := h.separates v.property hx (tendsto_nhds_unique hs hx')
      subst j
      exact (lt_irrefl _ hj).elim
  · rintro ⟨⟨p,x⟩,hx⟩ ⟨⟨q,y⟩,hy⟩ he
    change (p, F.observation i x) = (q, F.observation i y) at he
    obtain ⟨rfl,hoo⟩ := Prod.mk.inj he
    have : x = y := h.inj hx hy hoo
    subst y
    rfl

end CompactFamily

/-! ## Rankings -/

theorem splitRank_bijective {I : Type} (r : I → ℕ) (hr : Function.Bijective r) :
    Function.Bijective (CompactFamily.splitRank r) := by
  constructor
  · rintro ⟨i,a⟩ ⟨j,b⟩ h
    change _ + a.toNat = _ + b.toNat at h
    have ⟨hij, hab⟩ : r i = r j ∧ a = b := by
      cases a <;> cases b <;> simp at * <;> omega
    rw [hr.1 hij, hab]
  intro n
  obtain ⟨i,hi⟩ := hr.2 (n / 2)
  by_cases h : n % 2 = 0
  · exact ⟨(i,false), by simp [CompactFamily.splitRank,hi]; omega⟩
  exact ⟨(i,true), by simp [CompactFamily.splitRank,hi]; omega⟩

/-- Allowable simple charge vectors. -/
abbrev NegativeCharge : Type := {k : Fin 3 → ℤ // ∀ i, k i < 0}

namespace NegativeCharge

def top : NegativeCharge := ⟨fun _ => -1, fun _ => by dsimp; decide⟩

def rank (k : NegativeCharge) : ℕ :=
  let u i := (-1 - k.val i).toNat
  Nat.pair (u 0) (Nat.pair (u 1) (u 2))

theorem rank_top : rank top = 0 := rfl

theorem rank_bijective : Function.Bijective rank := by
  constructor
  · intro k l h
    simp only [rank, Nat.pair_eq_pair] at h
    apply Subtype.ext
    funext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hk := k.property i
    have hl := l.property i
    rcases hi with rfl|rfl|rfl <;> omega
  intro n
  let a := n.unpair.1
  let b := n.unpair.2.unpair.1
  let c := n.unpair.2.unpair.2
  let u (i : Fin 3) := if i = 0 then a else if i = 1 then b else c
  refine ⟨⟨fun i => -1 - (u i : ℤ), fun i => by dsimp; omega⟩, ?_⟩
  simp [rank,u,a,b,c]

private theorem pair_mono {a b c d : ℕ} (h : a ≤ c) (h' : b ≤ d) :
    Nat.pair a b ≤ Nat.pair c d := by
  apply le_trans (b := Nat.pair c b)
  · rcases h.eq_or_lt with rfl|h
    · exact le_rfl
    exact (Nat.pair_lt_pair_left _ h).le
  rcases h'.eq_or_lt with rfl|h
  · exact le_rfl
  exact (Nat.pair_lt_pair_right _ h).le

theorem rank_strict {k l : NegativeCharge} (h : k.val < l.val) : l.rank < k.rank := by
  apply lt_of_le_of_ne
  · have ht (i) : (-1 - l.val i).toNat ≤ (-1 - k.val i).toNat := by
      have hv : k.val i ≤ l.val i := h.le i
      omega
    exact pair_mono (ht _) (pair_mono (ht _) (ht _))
  rintro e
  exact h.ne (congrArg Subtype.val (rank_bijective.1 e.symm))

end NegativeCharge
end Yamabe.Continuation.DegreeComparison

end

end OAI
