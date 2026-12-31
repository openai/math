module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Model
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Columns
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Move

/-!
# Working away from a barrier of rows

For merging a set of rows `I`, we want new seed conditions on the
remaining rows only. Extend such partial seed data to a token. Likewise
when checking commutation against seeds, one can assume spectator rows
away from the barrier.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup
open Cardinal
open scoped Classical

variable {W k : Type} [CommRing k] {P : Pool W}
variable {M : Type} {m : M → Model k P}

/-- A placement fixing the given set, agreed elsewhere with another placement. -/
theorem splice {α T : Type} {c : α → T} (s : Set α) (p : Place c c)
    (h : ∀ i, p i ∉ s) :
    ∃ q : Place c c, (∀ i ∈ s, q i = i) ∧ (∀ i ∉ s, q i = p i) := by
  let id : Place (fun x : s => c x) c := ⟨⟨_, Subtype.val_injective⟩, fun _ => rfl⟩
  obtain ⟨q,l,r⟩ := Place.extend_of_disjoint id p (fun x i e => h i (e ▸ (show id x ∈ s from x.2)))
  exact ⟨q,fun i hi => l ⟨i,hi⟩,r⟩

theorem small_union {I J : Set P.I} (h : #I < P.κ) (h' : #J < P.κ) : #(I ∪ J : Set P.I) < P.κ :=
  (mk_union_le _ _).trans_lt (add_lt_of_lt P.aleph0_le h h')

private theorem avoid (I : Set P.I) (h : #I < P.κ) : ∃ p : P.Move, ∀ i, p i ∉ I :=
  Place.exists_avoiding _ _ P.aleph0_le P.size (fun t => (P.fiber t).ge) I h

/-- If a placement sends s (outside barrier I) outside I, can arrange
the same there with a placement fixing I. -/
private theorem dodge {I : Set P.I} (h : #I < P.κ) (p : P.Move) (s : Finset P.I)
    (hs : ∀ i ∈ s, i ∉ I) (hp : ∀ i ∈ s, p i ∉ I) :
    ∃ q : P.Move, (∀ i ∈ s, q i = p i) ∧ (∀ i ∈ I, q i = i) := by
  obtain ⟨r,hr⟩ := avoid _ (small_union h (P.finite_small (s.map p.emb)))
  let f : Place (fun x : (s : Set P.I) => P.wire x) P.wire :=
    ⟨⟨_,p.injective.comp Subtype.val_injective⟩,fun x => p.label x⟩
  obtain ⟨u,l,a⟩ := Place.extend_of_disjoint f r (fun x i e =>
    hr i (.inr (Finset.mem_map.mpr ⟨x, x.2, e⟩)))
  have hu i : u i ∉ I := by
    by_cases hi : i ∈ s
    · rw [show u i = p i from l ⟨i,hi⟩]
      exact hp i hi
    · rw [a i hi]
      exact fun b => hr i (.inl b)
  obtain ⟨q,hq,t⟩ := splice I u hu
  exact ⟨q,fun i hi => (t i (hs i hi)).trans (l ⟨i,hi⟩),hq⟩

/-- Partial token on the complement of `I`. -/
structure Cache (m : M → Model k P) (I : Set P.I) (w : W) where
  seed : (i : P.I) → (a : M) → Finset P.I → (m a).R → Prop
  valid {i a s x} : seed i a s x →
    (∀ j ∈ s, j ∉ I) ∧ P.wire i = w ∧ i ∈ s ∧ x ∈ (m a).onWord s
  move {i a s x} (p : P.Move) : (∀ i ∈ I, p i = i) → seed i a s x →
    seed (p i) a (s.map p.emb) ((m a).move p x)
  commute {i a s t x y} :
    seed i a s x → seed i a t y → OnlyAt i s t → Commute x y

/-- Extend the cache to a token. -/
theorem Cache.extend {I : Set P.I} {w : W} (c : Cache m I w) (h : #I < P.κ) :
    ∃ t : Token m, t.wire = w ∧ ∀ i a s x, (∀ j ∈ s, j ∉ I) →
      (t.seed i a s x ↔ c.seed i a s x) := by
  let t : Token m :=
    { wire := w
      seed := fun i a s x =>
        (P.wire i = w ∧ i ∈ s ∧ x ∈ (m a).onWord s) ∧
        ∀ p : P.Move, (∀ j ∈ s, p j ∉ I) →
          c.seed (p i) a (s.map p.emb) ((m a).move p x)
      valid := fun hx => hx.1
      move := by
        rintro i a s x p ⟨⟨hi,hs,hx⟩,test⟩
        refine ⟨⟨(p.label i).trans hi, Finset.mem_map.mpr ⟨i,hs,rfl⟩,
          (m a).move_mem p hx⟩,fun q hq => ?_⟩
        rw [← (m a).move_mul, ← Place.map_mul]
        exact test (q*p) (fun j hj => hq _ (Finset.mem_map.mpr ⟨j,hj,rfl⟩))
      commute := by
        intro i a s t x y hx hy o
        obtain ⟨p,hp⟩ := avoid I h
        apply (m a).move_injective p
        rw [map_mul,map_mul]
        exact c.commute (hx.2 p (fun j _ => hp j)) (hy.2 p (fun j _ => hp j))
          (o.map _) }
  refine ⟨t,rfl,fun i a s x hs => ⟨fun hx => ?_,fun hx => ?_⟩⟩
  · simpa only [Place.map_one, (m a).move_one] using! hx.2 1 hs
  · refine ⟨(c.valid hx).2, fun p hp => ?_⟩
    obtain ⟨q,f,hq⟩ := dodge h p s hs hp
    obtain ⟨-,-,hi,xs⟩ := c.valid hx
    rw [← f i hi, ← Place.map_congr s f, ← (m a).move_congr xs f]
    exact c.move q hq hx

/-- To check `GoodAt`, can assume the spectator off a barrier. -/
theorem test {I : Set P.I} (h : #I < P.κ) {t : Token m}
    {i a s} {x} (hi : i ∈ s) (hx : x ∈ (m a).onWord s)
    (comm : ∀ u y, t.seed i a u y → OnlyAt i u s →
      (∀ j ∈ u, j ≠ i → j ∉ I) → Commute y x) :
    t.GoodAt i a s x := by
  intro u y hy o
  obtain ⟨r,hr⟩ := avoid _ (small_union h (P.finite_small s))
  obtain ⟨p,e,b⟩ := splice (↑s) r (fun j hj => hr j (.inr hj))
  have o' : OnlyAt i (u.map p.emb) s := by
    intro k hk hks
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hk
    have he := p.injective (e _ hks)
    exact o _ (he.symm ▸ hj) hks
  apply (m a).move_injective p
  rw [map_mul,map_mul, (m a).move_congr (q := 1) hx (fun j hj => e j hj), (m a).move_one]
  apply comm _ _ (e i hi ▸ t.move p hy) o'
  intro k hk ne
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hk
  have hv : j ∉ s := fun h => ne ((e _ h).trans (o j hj h))
  rw [Place.emb_apply, b j hv]
  exact fun h => hr j (.inl h)

/-- Make room at an anchor while retaining a whole column. -/
theorem room (B : Stage m) {I J : Set P.I} (hi : #I < P.κ) (hj : #J < P.κ)
    (dis : Disjoint I J) {j} (fresh : j ∉ I ∪ J) :
    ∃ p c : B.Rows, (∀ k, p k ≠ j) ∧ (∀ k ∈ I, p k = k) ∧
      (∀ k ∈ J, c k = k) ∧ (∀ k, c k ∉ I) ∧ (∀ k, p (c k) = c k) := by
  have hn : lift.{0} #ℕ ≤ lift.{0} P.κ := by simpa using P.aleph0_le
  have sing : #({j} : Set P.I) < P.κ := by simpa using P.finite_small {j}
  obtain ⟨cols,hr,d⟩ := B.columns_avoiding hn _ (small_union (small_union hi hj) sing)
  obtain ⟨c,f,g⟩ := splice J (cols 0) (fun k h => hr 0 k (.inl (.inr h)))
  have off k : c k ∉ I := by
    by_cases e : k ∈ J
    · rw [f k e]; exact Set.disjoint_right.mp dis e
    · rw [g k e]; exact fun h => hr 0 k (.inl (.inl h))
  have ok k : cols 1 k ∉ I ∪ Set.range c := by
    rintro (h|⟨l,h⟩)
    · exact hr 1 k (.inl (.inl h))
    by_cases e : l ∈ J
    · rw [f l e] at h; exact hr 1 k (.inl (.inr (h ▸ e)))
    · exact d zero_ne_one l k ((g l e).symm.trans h)
  obtain ⟨p,fix,hp⟩ := splice _ _ ok
  refine ⟨p,c,fun k => ?_, fun k h => fix k (.inl h), f, off,
    fun k => fix _ (.inr ⟨k,rfl⟩)⟩
  by_cases h : k ∈ I ∪ Set.range c
  · rw [fix k h]
    rcases h with h|⟨l,rfl⟩
    · rintro rfl; exact fresh (.inl h)
    by_cases e : l ∈ J
    · rw [f l e]; rintro rfl; exact fresh (.inr e)
    · rw [g l e]; exact fun o => hr 0 l (.inr o)
  · rw [hp k h]; exact fun o => hr 1 k (.inr o)

theorem refine_avoiding (B : Stage m) {I : Set P.I} (hi : #I < P.κ) (p : B.Rows) :
    ∃ q : B.Rows, ∀ i, p (q i) ∉ I := by
  have h : #(p ⁻¹' I) ≤ #I := mk_le_of_injective
    (show Function.Injective (fun i : p ⁻¹' I => (⟨p i,i.2⟩ : I)) from
      fun _ _ e => Subtype.ext (p.injective (congrArg Subtype.val e)))
  exact B.row_avoiding _ (h.trans_lt hi)
