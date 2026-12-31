module

public import OAI.NumberTheory.Langlands.Plaques.PlaqueWeightBound

/-!
# Finite local additivity gives temporary receipts

Main step in adapting weight extension to finite request diagrams.
Given prices that only obey additivity and a norm control condition
*eventually*, on each independent coin relation separately, we
need the ordinary bound and linear relation checks for the attendant
step-weight measurement eventually (each finite check separately).

We show that on any finite request list we eventually have some
*global* additive temporary coin prices, with the uniform bound condition
multiplied only by the number of colors. Local construction on
one color: refine the list into independent atoms inside this color,
and evaluate on the projection picking one sample per small atom.
Use finiteness and eventual additivity to enforce all the relations
needed to define such a temporary price.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.Plaques

open Set Filter _root_.Topology MeasureTheory

variable {J D : Type*} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]
    {P : Plaques J D} {U : Subgroup J} {O : Set J}

private lemma shadow (s : Set (Set D)) (hs : s.Finite) (hc : ∀ a ∈ s, P.Coin U O a)
    (b : Set D) (hb : P.Coin U O b) :
    ∃ F : Set D → Set D, (range F).Finite ∧
      (∀ a, F a ⊆ b ∧ P.Coin U O (F a)) ∧
      (∀ a d, F (a ∪ d) = F a ∪ F d) ∧
      (∀ a d, Disjoint a d → Disjoint (F a) (F d)) ∧
      ∀ a, a ∈ s ∨ b ⊆ a ∨ Disjoint b a → F a = a ∩ b := by
  classical
  induction s, hs using Set.Finite.induction_on generalizing b with
  | empty =>
    rcases b.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · exact ⟨fun _ => ∅,finite_range_const,fun _ => ⟨Subset.rfl,hb⟩,
        by simp, by simp, by simp⟩
    refine ⟨fun a => if x ∈ a then b else ∅, ?_, ?_, ?_, ?_, ?_⟩ <;> try dsimp only
    · apply ((finite_singleton (∅ : Set D)).insert b).subset
      rintro _ ⟨_,rfl⟩
      dsimp only
      split <;> simp
    · intro a
      split
      · exact ⟨Subset.rfl,hb⟩
      · exact ⟨empty_subset _, coin_empty ..⟩
    · intro a d
      by_cases h : x ∈ a <;> by_cases g : x ∈ d <;> simp [h,g]
    · intro a d ad
      by_cases h : x ∈ a
      · simp [disjoint_left.mp ad h]
      · simp [h]
    · rintro a (_|h|h)
      · contradiction
      · rw [ite_eq_left (h hx), inter_eq_self_of_subset_right h]
      · rw [ite_eq_right (disjoint_left.mp h hx), h.symm.inter_eq]
  | @insert c s _ _ ih =>
    have core := hc c (mem_insert _ _)
    have x := hb.inter (P.sub core.small) core.fixed
    have y := hb.sdiff (P.sub core.small) core.fixed
    have h cs (m : cs ∈ s) := hc cs (mem_insert_of_mem _ m)
    obtain ⟨F,f,v,w,d,r⟩ := ih h _ x
    obtain ⟨G,g,v',w',d',r'⟩ := ih h _ y
    refine ⟨fun a => F a ∪ G a, (f.image2 (· ∪ ·) g).subset ?_, ?_, ?_, ?_, ?_⟩ <;> try dsimp only
    · rintro _ ⟨a,rfl⟩
      exact mem_image2_of_mem (mem_range_self a) (mem_range_self a)
    · intro a
      obtain ⟨s,t⟩ := v a
      obtain ⟨u,o⟩ := v' a
      have sub := union_subset (s.trans inter_subset_left) (u.trans sdiff_subset)
      exact ⟨sub,hb.of_subset sub (P.sub (P.ring.union_mem t.small o.small)) (fun j hj => by
        rw [preimage_union,t.fixed j hj,o.fixed j hj])⟩
    · intro a k
      rw [w,w']
      ac_rfl
    · have cross a k : Disjoint (F a) (G k) := disjoint_left.mpr fun _ h j =>
        ((v' k).1 j).2 ((v a).1 h).2
      intro a k h
      rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
      exact ⟨⟨d _ _ h,cross ..⟩,(cross ..).symm,d' _ _ h⟩
    · intro a h
      simp only [mem_insert_iff] at h
      rw [r,r', ← inter_union_distrib_left, inter_union_sdiff]
      · rcases h with ((rfl|h)|h|h)
        · exact .inr (.inr disjoint_sdiff_left)
        · exact .inl h
        · exact .inr (.inl (sdiff_subset.trans h))
        · exact .inr (.inr (h.mono_left sdiff_subset))
      · rcases h with ((rfl|h)|h|h)
        · exact .inr (.inl inter_subset_right)
        · exact .inl h
        · exact .inr (.inl (inter_subset_left.trans h))
        · exact .inr (.inr (h.mono_left inter_subset_left))

variable {I : Type*} (P U O) (l : Filter I)

def PartAdd (t : I → Set D → ℂ) : Prop :=
  ∀ ⦃a b⦄, P.Coin U O a → P.Coin U O b → P.Coin U O (a ∪ b) →
    Disjoint a b → ∀ᶠ i in l, t i (a ∪ b) = t i a + t i b

def PartBound (G : I → ℝ → Prop) (t : I → Set D → ℂ) : Prop :=
  ∀ a, P.Coin U O a → ∀ᶠ i in l, ∀ C, G i C → ‖t i a‖ ≤ C

private def Boost (G : I → ℝ → Prop) (t : I → Set D → ℂ)
    (s : Set (Set D)) (b : Set D) (K : ℝ) : Prop :=
  ∀ᶠ i in l, ∃ f, P.CoinAdd U O f ∧ (range f).Finite ∧
    (∀ a ∈ s, f a = t i (a ∩ b)) ∧
    ∀ C, G i C → ∀ a, ‖f a‖ ≤ K*C

variable {P U O l} {G : I → ℝ → Prop} {t : I → Set D → ℂ} {s : Set (Set D)}

private lemma boost (add : P.PartAdd U O l t) (bd : P.PartBound U O l G t)
    (hs : s.Finite) (hc : ∀ a ∈ s, P.Coin U O a)
    {b} (hb : P.Coin U O b) :
    Boost P U O l G t s b 1 := by
  obtain ⟨F,hf,c,u,d,e⟩ := shadow _ hs hc _ hb
  have q : ∀ᶠ i in l, ∀ a ∈ range F, ∀ k ∈ range F, Disjoint a k →
      t i (a ∪ k) = t i a + t i k := by
    refine (eventually_all_finite hf).mpr ?_
    rintro _ ⟨a,rfl⟩
    refine (eventually_all_finite hf).mpr ?_
    rintro _ ⟨k,rfl⟩
    by_cases g : Disjoint (F a) (F k)
    · have h : P.Coin U O (F a ∪ F k) := u a k ▸ (c _).2
      exact (add (c _).2 (c _).2 h g).mono fun _ hi _ => hi
    · exact Eventually.of_forall fun _ j => (g j).elim
  have r : ∀ᶠ i in l, ∀ a ∈ range F, ∀ C, G i C → ‖t i a‖ ≤ C :=
    (eventually_all_finite hf).mpr (by rintro _ ⟨a,rfl⟩; exact bd _ (c a).2)
  unfold Boost
  filter_upwards [q,r] with i qi ri
  refine ⟨t i ∘ F, ?_, by rw [range_comp]; exact hf.image _, fun a h => congrArg (t i) (e a (.inl h)), ?_⟩
  · intro a k _ _ _ j
    simp only [Function.comp_apply,u]
    exact qi _ (mem_range_self _) _ (mem_range_self _) (d a k j)
  · intro C h a
    rw [one_mul]
    exact ri _ (mem_range_self _) C h

private lemma combine (add : P.PartAdd U O l t) (hs : s.Finite)
    (hc : ∀ a ∈ s, P.Coin U O a) {x y : Set D} {M N}
    (ax : Boost P U O l G t s x M) (ay : Boost P U O l G t s y N)
    (hx : x ∈ P.large) (fx : Fixed U x) (hy : y ∈ P.large) (fy : Fixed U y)
    (d : Disjoint x y) :
    Boost P U O l G t s (x ∪ y) (M+N) := by
  have q : ∀ᶠ i in l, ∀ a ∈ s, t i (a ∩ (x ∪ y)) = t i (a ∩ x) + t i (a ∩ y) :=
    (eventually_all_finite hs).mpr fun a ha => by
      have c := hc a ha
      rw [inter_union_distrib_left]
      exact add (c.inter hx fx) (c.inter hy fy) (by
        rw [← inter_union_distrib_left]
        exact c.inter (P.alg.union_mem hx hy) fun j hj => by
          rw [preimage_union,fx j hj,fy j hj]) (d.mono inter_subset_right inter_subset_right)
  unfold Boost at ax ay ⊢
  filter_upwards [q,ax,ay] with i qi xi yi
  obtain ⟨f,hf,r,u,b⟩ := xi
  obtain ⟨g,hg,r',u',b'⟩ := yi
  refine ⟨f+g,?_,(r.image2 (·+·) r').subset ?_,?_,?_⟩
  · intro a k i j h d
    simp only [Pi.add_apply,hf i j h d,hg i j h d]
    ac_rfl
  · rintro _ ⟨a,rfl⟩
    exact mem_image2_of_mem (mem_range_self _) (mem_range_self _)
  · intro a h
    rw [Pi.add_apply, u a h,u' a h,qi a h]
  · intro C h a
    rw [Pi.add_apply,add_mul]
    exact (norm_add_le ..).trans (add_le_add (b C h a) (b' C h a))

private lemma stock (hs : s.Finite) (hc : ∀ a ∈ s, P.Coin U O a) :
    ∃ b ∈ P.small, Fixed U b ∧ ∀ a ∈ s, a ⊆ b := by
  induction s,hs using Set.Finite.induction_on with
  | empty =>
    exact ⟨∅,P.ring.empty_mem,fun _ _ => rfl,nofun⟩
  | @insert c s _ _ ih =>
    have v := hc c (mem_insert _ _)
    obtain ⟨b,h,f,k⟩ := ih fun _ h => hc _ (mem_insert_of_mem _ h)
    refine ⟨_,P.ring.union_mem v.small h,fun j hj => by
      rw [preimage_union,v.fixed j hj,f j hj],?_⟩
    rintro _ (rfl|m)
    · exact subset_union_left
    · exact (k _ m).trans subset_union_right

theorem temporary (col : P.Colorable U (O \ U)) (l : Filter I) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ⦃G t⦄, P.PartAdd U O l t → P.PartBound U O l G t →
      ∀ s : Set (Set D), s.Finite → (∀ a ∈ s, P.Coin U O a) →
        ∀ᶠ i in l, ∃ f, P.CoinAdd U O f ∧ (range f).Finite ∧
          (∀ a ∈ s, f a = t i a) ∧
          ∀ C, G i C → ∀ a, ‖f a‖ ≤ K*C := by
  classical
  obtain ⟨n,z,hz,-,cover⟩ := col
  refine ⟨n+1,by positivity, ?_⟩
  intro G t add bd s hs hc
  have aux (p : Finset (Fin n)) :
      ∀ b ∈ P.small, Fixed U b → b ⊆ ⋃ i ∈ p, z i →
        Boost P U O l G t s b (p.card+1) := by
    induction p using Finset.induction_on with
    | empty =>
      intro b _ _ h
      simp at h
      subst b
      simpa using boost add bd hs hc (coin_empty ..)
    | @insert i p fresh ih =>
      intro b hb fb h
      obtain ⟨big,fix,ind⟩ := hz i
      have c : P.Coin U O (b ∩ z i) :=
        ⟨P.mono (P.alg.inter_mem (P.sub hb) big) hb inter_subset_left,
         fun j hj => by rw [preimage_inter,fb j hj,fix j hj],
         fun j hj => (ind j hj).mono inter_subset_right (preimage_mono inter_subset_right)⟩
      have hy := P.alg.sdiff_mem (P.sub hb) big
      have fy : Fixed U (b \ z i) :=
        fun j hj => by rw [preimage_sdiff,fb j hj,fix j hj]
      have rec' := ih _ (P.mono hy hb sdiff_subset) fy (by
        intro d hd
        obtain ⟨j,hj,g⟩ := mem_iUnion₂.mp (h hd.1)
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact (hd.2 g).elim
        · exact mem_iUnion₂.mpr ⟨j,hj,g⟩)
      have combined := combine add hs hc (boost add bd hs hc c) rec'
        (P.sub c.small) c.fixed hy fy (disjoint_left.mpr fun _ x y => y.2 x.2)
      rw [inter_union_sdiff,add_comm 1] at combined
      simpa [fresh] using combined
  obtain ⟨b,hb,f,m⟩ := stock hs hc
  have h : Boost P U O l G t s b (n+1) := by
    simpa using aux Finset.univ b hb f (by simp [cover])
  unfold Boost at h
  filter_upwards [h] with i hi
  obtain ⟨g,ag,r,u,v⟩ := hi
  exact ⟨g,ag,r,fun a ha => by rw [u a ha, inter_eq_self_of_subset_left (m a ha)],v⟩

end OAI.NumberTheory.Langlands.Plaques
