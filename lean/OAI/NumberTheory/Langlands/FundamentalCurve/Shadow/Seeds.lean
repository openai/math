module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Columns

/-! Creating tokens from commuting operators. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow

universe u
variable {W k : Type u} [CommRing k] {P : Pool W}
variable {M : Type u} {m : M → Model k P}

/-- A list (set) of seed generators on a fixed row, one list per model.
Commutation must hold for placements overlapping in just that row. -/
structure Seeds (m : M → Model k P) (i : P.I) where
  gen : (a : M) → Finset P.I → (m a).R → Prop
  valid {a s x} : gen a s x → i ∈ s ∧ x ∈ (m a).onWord s
  commute {a s t x y} : gen a s x → gen a t y →
    ∀ p q : P.Move, p i = q i → OnlyAt (p i) (s.map p.emb) (t.map q.emb) →
      Commute ((m a).move p x) ((m a).move q y)

namespace Seeds

variable {i : P.I} (S : Seeds m i)

/-- Token generated from all placements of generators. -/
def token : Token m where
  wire := P.wire i
  seed j a t y := ∃ s x, S.gen a s x ∧ ∃ p : P.Move,
    p i = j ∧ s.map p.emb = t ∧ (m a).move p x = y
  valid := by
    rintro j a t y ⟨s,x,hx,p,rfl,rfl,rfl⟩
    exact ⟨p.label _, Finset.mem_map.mpr ⟨i,(S.valid hx).1,rfl⟩,
      (m a).move_mem p (S.valid hx).2⟩
  move := by
    rintro j a t y q ⟨s,x,hx,p,rfl,rfl,rfl⟩
    exact ⟨s,x,hx,q * p,rfl,Place.map_mul _ _ _,(m a).move_mul _ _ _⟩
  commute := by
    rintro j a _ _ _ _ ⟨s,x,hx,p,rfl,rfl,rfl⟩ ⟨t,y,hy,q,hq,rfl,rfl⟩
    exact S.commute hx hy p q hq.symm

theorem seed_token {a s x} (hx : S.gen a s x) : S.token.seed i a s x :=
  ⟨s,x,hx,1,rfl,Place.map_one _,(m a).move_one _⟩

/-- Generators supported on a singleton, from a commuting set of operators. -/
def single (gen : (a : M) → (m a).R → Prop)
    (hs : ∀ a x, gen a x → x ∈ (m a).onWord {i})
    (hc : ∀ a x y, gen a x → gen a y → Commute x y) : Seeds m i where
  gen a s x := s = {i} ∧ gen a x
  valid := by
    rintro a _ x ⟨rfl,hx⟩
    exact ⟨Finset.mem_singleton_self _, hs _ _ hx⟩
  commute := by
    rintro a _ _ x y ⟨rfl,hx⟩ ⟨rfl,hy⟩ p q hpq -
    have he : (m a).move p x = (m a).move q x := by
      apply (m a).move_congr (hs _ _ hx)
      intro j hj
      rwa [Finset.mem_singleton.mp hj]
    rw [he]
    exact (hc _ _ _ hx hy).map _

end Seeds

namespace Stage

variable {B : Stage m}

theorem accept_of_seed {a x i} (hx : (B.color i).seed i a {i} x) :
    B.Accept {i} a x := by
  intro _ _ hy
  exact hy.seed i (Finset.mem_singleton_self _) _ _ hx
    (fun _ hj _ => Finset.mem_singleton.mp hj)

theorem obs_of_seed {x i} (hx : x ∈ B.bg {i})
    (hs : ∀ a, (B.color i).seed i a {i} (x a)) : B.Obs {i} x :=
  ⟨hx,fun a => accept_of_seed (hs a)⟩

/-- Put a generated token on a fresh row. -/
theorem move_seeds (B : Stage m) {i} (S : Seeds m i)
    (X : Set P.I) (hX : Cardinal.mk X < P.κ) :
    ∃ p : P.Move, p i ∉ X ∧ B.color (p i) = S.token ∧
      ∀ a s x, S.gen a s x →
        (B.color (p i)).seed (p i) a (s.map p.emb) ((m a).move p x) := by
  obtain ⟨j,hj,hjX⟩ := B.fresh X hX S.token
  have hw : P.wire i = P.wire j := by rw [← B.wire j, hj]; rfl
  obtain ⟨e,he,_⟩ := Place.exists_swap hw
  have hc : B.color (e.val i) = S.token := he.symm ▸ hj
  exact ⟨e.val, he.symm ▸ hjX, hc,
    fun _ _ _ hx => hc.symm ▸ S.token.move _ (S.seed_token hx)⟩

/-- A set of background operators on one row, pairwise commuting,
can be placed on a fresh row as observables. -/
theorem fresh_observables (B : Stage m) {i : P.I} (G : Set (Families m))
    (hb : ∀ x ∈ G, x ∈ B.bg {i})
    (hc : ∀ x ∈ G, ∀ y ∈ G, Commute x y)
    (X : Set P.I) (hX : Cardinal.mk X < P.κ) :
    ∃ p : P.Move, p i ∉ X ∧ ∀ x ∈ G, B.Obs {p i} (moveFamily m p x) := by
  let S : Seeds m i := Seeds.single (fun a u => ∃ x ∈ G, x a = u)
    (by rintro a _ ⟨x,hx,rfl⟩; exact B.valid (hb _ hx) a)
    (by rintro a _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩; exact congrFun (hc x hx y hy) a)
  obtain ⟨p,hp,_,hs⟩ := B.move_seeds S X hX
  refine ⟨p,hp,fun x hx => obs_of_seed ?_ ?_⟩
  · simpa only [Finset.map_singleton, Place.emb_apply] using B.move p (hb x hx)
  · intro a
    simpa only [moveFamily, Finset.map_singleton, Place.emb_apply] using
      hs a {i} (x a) ⟨rfl,x,hx,rfl⟩

theorem fresh_observable {i x} (hx : x ∈ B.bg {i})
    (X : Set P.I) (hX : Cardinal.mk X < P.κ) :
    ∃ p : P.Move, p i ∉ X ∧ B.Obs {p i} (moveFamily m p x) := by
  simpa using B.fresh_observables (i := i) {x} (by simpa) (by simp) X hX

end Stage
end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow
