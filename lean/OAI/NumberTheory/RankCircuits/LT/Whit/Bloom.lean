module
public import OAI.NumberTheory.RankCircuits.LT.Whit.Echo
public import OAI.NumberTheory.RankCircuits.LT.Amp.Bank

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K]

variable {S : Set Primes} {ω : (Ade K)ˣ →* ℂ} {t : Tones K}
variable {f g : GL2 (Ade K) → ℂ}

lemma Bank.bloom {G : Type} [Group G] [TopologicalSpace G]
    {ι : Type} {X : ι → Type} [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)]
    (b : Bank G X) (B : Set ι) (x : G) (P : G → Prop)
    (p : P (b.clip B x))
    (grow : ∀ i ∉ B, ∀ y, b.get i y = 1 → P y → P (b.send i (b.get i x) * y))
    (closed : IsClosed {y | P y}) : P x := by
  classical
  let f (s : Finset ι) := b.clip (↑s ∪ B) x
  have t : Tendsto f atTop (𝓝 x) := by
    conv_rhs => rw [← b.clip_univ x]
    refine b.tendsto_clip ?_ tendsto_const_nhds
    exact fun i => (eventually_finset_mem_atTop i).mono fun _ h => iff_of_true (.inl h) trivial
  refine closed.mem_of_tendsto t (Eventually.of_forall (fun s => ?_))
  change P (b.clip _ x)
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s h ih =>
    rw [Finset.coe_insert, Set.insert_union]
    by_cases e : i ∈ (s : Set ι) ∪ B
    · rwa [Set.insert_eq_of_mem e]
    rw [← Set.singleton_union, b.clip_union (Set.disjoint_singleton_left.mpr e), b.clip_singleton]
    exact grow i (fun h => e (.inr h)) _ (b.get_clip_of_notMem e x) ih

lemma bloom_roots {x} (R : Set (Place K)) (h : x ∈ (Ade.placeU K).zone R) :
    Rooted R (diagA x) := by
  intro v hv
  rw [map_diagA]
  change diagA ((Ade.placeU K).get v x) = _
  rw [h v hv, map_one]

namespace Singer

lemma heard (hf : Singer S ω t f) (good : ∀ p ∈ S, Good K p) (nf : f ≠ 0) :
    ∃ u a, Rooted (badPlaces K S) (diagA u) ∧ Rooted (sky K) a ∧ voice f (diagA u * a) ≠ 0 := by
  by_contra! h
  apply nf
  refine voice_detect hf.continuous hf.root hf.cusp (fun z => ?_)
  let b := Ade.placeU K
  refine b.bloom (badPlaces K S) z
    (fun y => ∀ a, Rooted (sky K) a → voice f (diagA y * a) = 0)
    (fun a => h _ _ (bloom_roots _ (b.clip_mem _ _))) ?_ ?_
  · intro v hv y hy p a ha
    change voice f (diagA (v.postU (v.readU z) * y)*a) = 0
    by_cases sk : v ∈ sky K
    · rw [mul_comm _ y, map_mul, mul_assoc, ← Place.postG_diagA]
      apply p
      apply Rooted.mul _ ha
      exact fun w hw => Place.readG_postG_of_ne (show w ≠ v by rintro rfl; exact hw sk) _
    have hx : v.readG (diagA y*a) = 1 := by
      rw [map_mul, show v.readG a = 1 from ha v sk, mul_one]
      change GL2.map _ _ = _
      rw [map_diagA]
      change diagA (b.get v y) = _
      rw [hy, map_one]
    rw [map_mul, mul_assoc, ← Place.postG_diagA, (post_commutes hx _).eq]
    rcases v with ⟨_|q, w⟩
    · exact (sk rfl).elim
    have hq : q ∈ S := Classical.byContradiction (fun n => hv ⟨q, n, rfl⟩)
    exact hf.vv_good hq (good q hq) w hx (p a ha) _
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun a => isClosed_iInter (fun _ => isClosed_eq
      ((continuous_voice hf.continuous).comp (by fun_prop)) continuous_const))

lemma tune_up (hf : Singer S ω t f) (good : ∀ p ∈ S, Good K p) (nf : f ≠ 0)
    {W : ℕ → Amp (GL2 (Ade K))} (pads : Pads S W) :
    ∀ᶠ n in atTop, Attuned S ω t (W n) := by
  obtain ⟨u, a, hu, ha, ne⟩ := hf.heard good nf
  refine (hf.shift hu).launch pads (ha.mono (sky_bad ..).subset_compl_right) ?_
  rwa [voice_shift, (ha.commute hu (sky_bad ..)).eq]

variable {W : Amp (GL2 (Ade K))}

lemma sounded (hf : Singer S ω t f) (good : ∀ p ∈ S, Good K p) (nf : f ≠ 0)
    (pad : Pad S W) (wf : W.act f = f) :
    ∃ a, Rooted (sky K) a ∧ voice f a ≠ 0 := by
  obtain ⟨u, a, hu, ha, ne⟩ := hf.heard good nf
  rw [hf.vv_slide pad wf (ha.mono (sky_bad ..).subset_compl_right) hu ne] at ne
  exact ⟨a, ha, ne⟩

lemma taut (hf : Singer S 1 t f) (good : ∀ p ∈ S, Good K p) (ac : AllComplex K)
    (pad : Pad S W) (wf : W.act f = f) (silent : voice f 1 = 0) : f = 0 := by
  by_contra nf
  obtain ⟨a, ha, ne⟩ := hf.sounded good nf pad wf
  apply ne
  let b := Ade.placeG K
  have hz : b.clip (sky K)ᶜ a = 1 := b.clip_of_disjoint disjoint_compl_left ha
  refine b.bloom (sky K)ᶜ a (voice f · = 0) (by rwa [hz]) ?_
    (isClosed_eq (continuous_voice hf.continuous) continuous_const)
  rintro ⟨_|q, w⟩ hw y e z
  · exact hf.vv_complex ac w e z _
  · exfalso; apply hw; exact fun e => by cases e
