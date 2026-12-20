module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Harvest
public import OAI.NumberTheory.RankCircuits.DeskTheory.Core
public import OAI.NumberTheory.RankCircuits.WAPI

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open NumberField Filter Spectrum
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {S : Scene} {α β : Type}
variable {p : Nat.Primes}

variable {P : Setup K S} {I J : Type}

namespace Fieldwork


/-- All columns tagged subject to the entry list. -/
def Vineyard (e : I → Entry K) (x : Desk P α) (f : J → α → 𝓞 K) :=
  ∀ i j, x.Tagged (e i) (f j)

def Separates (f : J → α → β) := Function.Injective (fun a j => f j a)

def hue (σ : Gal(K/ℚ)) : 𝓞 K →+* 𝓞 K := RingOfIntegers.mapRingHom σ.toAlgHom.toRingHom

lemma coe_hue (σ : Gal(K/ℚ)) (x : 𝓞 K) : (hue σ x : K) = σ x := rfl

lemma hue_inj (σ : Gal(K/ℚ)) : Function.Injective (hue σ) := by
  intro a b h
  exact Subtype.ext (σ.injective (congrArg (fun x : 𝓞 K => (x:K)) h))

lemma width_hue {f : α → 𝓞 K} {B} (hf : Width f B) (σ : Gal(K/ℚ)) :
    Width (hue σ ∘ f) B := fun τ => hf (τ.comp σ.toAlgHom.toRingHom)

/-- Everywhere payable in this color, at this band. -/
def Offer (P : Setup K S) (e : I → Entry K) (b : Band) (σ : Gal(K/ℚ)) (r : ℝ) :=
  ∀ {α : Type} (x : Desk P α) (f : α → 𝓞 K),
    (∀ i, x.Tagged (e i) f) →
    ∃ (s : Finset (FinPlace K)) (m : FinPlace K → ℝ),
      (∀ v ∈ s, Reward x b (hue σ ∘ f) v (m v)) ∧ r ≤ wt K * ∑ v ∈ s, m v

variable {x y z : Desk P α} {e : I → Entry K} {f : J → α → 𝓞 K}
variable {b : Band} {σ : Gal(K/ℚ)} {B r d g g' h h' : ℝ}

/-- Action between desks; at income rate d, height slippage ≤g
and entropy loss ≤h. -/
structure Move (x y : Desk P α) (d g h : ℝ) : Prop where
  carry : x.Carries id y id
  nonneg : y.e ≤ x.e
  loss : x.e - y.e ≤ h
  ht : y.ht - x.ht + d * (x.e - y.e) ≤ g

lemma Move.refl (x : Desk P α) (d : ℝ) : Move x x d 0 0 :=
  ⟨.refl _ _, le_rfl, by simp,by simp⟩

lemma Move.mono (m : Move x y d g h) (gg : g ≤ g') (hh : h ≤ h') :
    Move x y d g' h' :=
  ⟨m.carry,m.nonneg,m.loss.trans hh,m.ht.trans gg⟩

lemma Move.trans (m : Move x y d g h) (n : Move y z d g' h') :
    Move x z d (g+g') (h+h') :=
  ⟨m.carry.trans n.carry, n.nonneg.trans m.nonneg,
    by linarith [m.loss,n.loss], by linarith [m.ht,n.ht]⟩

variable [IsGalois ℚ K] [WAPI]

lemma carry_tagged {y : Desk P β} {f : α → 𝓞 K} {g : β → 𝓞 K} {p}
    (h : x.Carries f y g) (t : x.Tagged p f) : y.Tagged p g :=
  fun v F j hj => World.TagRules.carries_tag (h v) (F.slab_cell j)
    ⟨j.a,j.b,subset_rfl⟩ (t v F j hj)

lemma Move.tag {f : α → 𝓞 K} (m : Move x y d g h) (t : x.Tag b f) : y.Tag b f :=
  fun v F j hj => World.TagRules.carries_tag ((m.carry.comp f) v) (F.slab_cell j)
    ⟨j.a,j.b,subset_rfl⟩ (t v F j hj)

lemma Move.keep (m : Move x y d g h) (t : Vineyard e x f) : Vineyard e y f :=
  fun i j => carry_tagged (m.carry.comp (f j)) (t i j)

variable [DeskTheory.Laws P]

omit [IsGalois ℚ K] [WAPI] in
lemma Offer.move (q : Offer P e b σ r) {f : α → 𝓞 K} (tag : ∀ i, x.Tagged (e i) f)
    {w} (hB : 0 ≤ B) (hw : Width f B) (wg : 1 ≤ w) (rate : d ≤ r - (B+w)/b.a) :
    ∃ y : Desk P α, y.Tag b (hue σ ∘ f) ∧
      Move x y d (100 * Real.exp (-w)/b.a) b.ell := by
  obtain ⟨s,m,hm,le⟩ := q x f tag
  obtain ⟨y,step⟩ := Sensors.sensor x b (hue σ ∘ f)
  have nn : y.e ≤ x.e := step.dom.le_ent
  refine ⟨y,step.tag,step.carry,nn,step.loss,?_⟩
  have diff := step.ht B w hB (width_hue hw σ) wg s m hm
  rw [← le_sub_iff_add_le]
  refine diff.trans ?_
  have rat : (B+w)/b.a - wt K * ∑ v ∈ s, m v ≤ -d := by linarith
  linarith only [mul_le_mul_of_nonneg_left rat (sub_nonneg.mpr nn)]

lemma Offer.collection [Fintype J] (q : Offer P e b σ r)
    (vine : Vineyard e x f) {w} (hB : 0 ≤ B)
    (hw : ∀ j, Width (f j) B) (wg : 1 ≤ w) (rate : d ≤ r - (B+w)/b.a) :
    ∃ y : Desk P α,
      Move x y d (Fintype.card J * (100 * Real.exp (-w)/b.a)) (Fintype.card J * b.ell) ∧
      ∀ j, y.Tag b (hue σ ∘ f j) := by
  classical
  suffices ∀ s : Finset J, ∃ y,
      Move x y d (s.card * (100 * Real.exp (-w)/b.a)) (s.card * b.ell) ∧
      ∀ j ∈ s, y.Tag b (hue σ ∘ f j) by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨x, by simpa using Move.refl x d,by simp⟩
  | @insert j s hj ih =>
    obtain ⟨y,m,t⟩ := ih
    obtain ⟨z,tj,n⟩ := q.move (fun i => m.keep vine i j) hB (hw j) wg rate
    rw [Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_mul,add_mul,
      one_mul,one_mul]
    refine ⟨z,m.trans n,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|h
    · exact tj
    · exact n.tag (t i h)

end Fieldwork

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
