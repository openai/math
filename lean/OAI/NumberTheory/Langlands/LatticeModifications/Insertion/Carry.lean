module

public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Relay.RelayContract
public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.PagesSeq

/-!
# Finite stock relays
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Insertion

open CategoryTheory.Langlands
open Filter

variable {J : Type*}

/-- Joint decomposition. Require the source already equal to the
reserve everywhere in the empty-family case. -/
structure Carry (A : Badges) (P Q : Reserve)
    (t : Finset J) (T : J → Take) : Prop where
  nil : t = ∅ → P = Q
  split : ∀ b ∈ A, ∀ w,
    (P b w = true ↔ (∃ j ∈ t, b ∈ (T j).badges ∧ (T j).workers b w = true) ∨ Q b w = true)
  exclusive : ∀ j ∈ t, ∀ b ∈ (T j).badges, ∀ w, (T j).workers b w = true →
    Q b w ≠ true ∧
    ∀ k ∈ t, b ∈ (T k).badges → (T k).workers b w = true → j = k

lemma Carry.plan [DecidableEq J] {A P Q} {t : Finset J} {T : J → Take}
    (h : Carry A P Q t T) (sub : ∀ j ∈ t, (T j).badges ⊆ A) :
    ∃ r : Finset J → Reserve, r t = P ∧ r ∅ = Q ∧ ∀ s j, j ∉ s → insert j s ⊆ t →
      (T j).Splits A (r (insert j s)) (r s) := by
  classical
  let p j b w := b ∈ (T j).badges ∧ (T j).workers b w = true
  let r : Finset J → Reserve := fun s => if s=t then P else
    (fun b w => decide ((∃ j ∈ s, p j b w) ∨ Q b w = true))
  have e s b (hb : b ∈ A) w :
      r s b w = true ↔ (∃ j ∈ s, p j b w) ∨ Q b w = true := by
    rcases eq_or_ne s t with rfl|ne
    · simpa [r,p] using h.split b hb w
    · simp [r,ne]
  refine ⟨r,by simp [r],?_,?_⟩
  · dsimp [r]; split
    · exact h.nil (by symm; assumption)
    · funext b w; simp
  intro s j hj hi
  obtain ⟨hj',hs⟩ := Finset.insert_subset_iff.mp hi
  refine ⟨sub j hj',?_,?_⟩
  · intro b hb w
    simp only [e _ b hb w,Finset.exists_mem_insert,p,or_assoc]
  · intro b hb w hw hr
    obtain ⟨n,m⟩ := h.exclusive j hj' b hb w hw
    obtain ⟨k,hk,kb,kw⟩ := ((e s b (sub _ hj' hb) w).mp hr).resolve_right n
    exact hj ((m k (hs hk) kb kw).symm ▸ hk)

universe u
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type u} {U : UFrame I}
    {r : Station I l y} {A : Badges}

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
    {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
    [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
    [VelocityKit.{0}] (V : ∀ i, Vocalist R p (C i))
    (q : Gears)
    {v : Viewport U} {H : ℝ}

open Rates

variable [Serre.Available.{u}]

lemma Carry.pages {P Q} {t : Finset J} {T : J → Take}
    (valid : ∀ X, (r.capsule (fun i => (V i).vox) q X A).Valid U)
    (h : Carry A P Q t T)
    (unit : J → (Σ i, r.poses A i) → ℝ → ℝ → Prop)
    (relay : ∀ j ∈ t, ∃ m, Relay r A (fun i => (V i).vox) v H (T j) m (unit j))
    {claim : (Σ i, r.poses A i) → ℝ → ℝ → Prop}
    (cost : ∀ᶠ y in U.sites (r.poses A), ∀ l u, claim y l u → Bills t (fun j => unit j y) l u) :
    PaysPages (Capsule.book _ (valid P) v).book (Capsule.book _ (valid Q) v).book H claim := by
  classical
  obtain ⟨f,rfl,rfl,sp⟩ := h.plan (fun j hj => (relay j hj).choose_spec.sub)
  refine payBills unit (fun s => (Capsule.book _ (valid (f s)) v).book) t ?_ cost
  intro s j hj hi
  obtain ⟨_,b⟩ := relay j (hi (Finset.mem_insert_self ..))
  exact ((b.contract V q (sp s j hj hi)).offers (valid _) (valid _)).pages

end OAI.NumberTheory.Langlands.LatticeModifications.Insertion
