module

public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Pricing
public import OAI.NumberTheory.Langlands.UFrame.Sky
import Mathlib.Tactic.Linarith

/-!
# Local fees

Local claims (signed, not necessarily simultaneously continuous) suffice
for pricing. This file implements local patching; see OrderPrice for usage
on order sheets.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Insertion

open Set Filter Topology

variable {I : Type*} {U : UFrame I} {S : I → Type*}

/-- Local choices on the compact sky, spread to raw sites. -/
lemma patch {α : Type*} [Nonempty α] (G : α → Set (U.Sky S))
    (op : ∀ a, IsOpen (G a))
    (loc : ∀ x, ∃ a, x ∈ G a) :
    ∃ m : (Σ i, S i) → α, ∀ x : U.Sky S, ∃ a, x ∈ G a ∧ ∀ᶠ y in x.f, m y = a := by
  classical
  let P := fun s => ∃ m : (Σ i, S i) → α, ∀ x ∈ U.sees s, ∃ a, x ∈ G a ∧ ∀ᶠ y in x.f, m y = a
  suffices ∃ s, univ ⊆ U.sees s ∧ P s by
    obtain ⟨s,h,m,t⟩ := this
    exact ⟨m, fun x => t x (h <| mem_univ x)⟩
  refine U.compact_induction isCompact_univ P
    ⟨fun _ => Classical.ofNonempty, by simp⟩ ?_ ?_
  · rintro s t ⟨m,p⟩ ⟨m',q⟩
    refine ⟨fun y => if y ∈ s then m y else m' y, fun x h => ?_⟩
    by_cases e : x ∈ U.sees s
    · obtain ⟨a,ha,g⟩ := p x e
      refine ⟨a,ha,?_⟩
      change ∀ᶠ y in x.f, y ∈ s at e
      filter_upwards [g,e] with y hy e
      exact (ite_eq_left e).trans hy
    · rw [U.sees_union] at h
      obtain ⟨a,ha,g⟩ := q x (Or.resolve_left h e)
      refine ⟨a,ha,?_⟩
      have h' : x ∈ U.sees sᶜ := by rw [U.sees_compl]; exact e
      change ∀ᶠ y in x.f, y ∉ s at h'
      filter_upwards [g,h'] with y hy e
      exact (ite_eq_right e).trans hy
  · intro x _
    obtain ⟨a,ha⟩ := loc x
    obtain ⟨s,h,g⟩ := U.sees_basis ((op a).mem_nhds ha)
    exact ⟨s,h,(fun _ => a),fun _ y => ⟨a,g y,.of_forall fun _ => rfl⟩⟩

/-- Four raw offers at a site satisfy this if we can absorb the old and
deliver the new, net of allowed fees (or the site is idle). -/
def Handles (claim : ℝ → ℝ → Prop) (p₀ p₁ q₀ q₁ : ℝ) : Prop :=
  (p₀ = 0 ∧ p₁ = 0 ∧ q₁ ≤ q₀) ∨
    ∃ l u, claim l u ∧ p₀ - max l 0 ≤ q₀ ∧ (q₁ ≤ q₀ ∨ q₁ + max u 0 ≤ p₁)

/-- A fee claim rule locally achieves these prices if nearby each
relevant sky point we can claim both with arbitrarily small tolerance.
All fees are interpreted clamped from below at 0, through ceiling H:
lower prices need only hold through H; an upper price of H (or more)
requires no upper bound. -/
def LocalPrices (claim : (Σ i, S i) → ℝ → ℝ → Prop) (D : Set (U.Sky S)) (H : ℝ)
    (low high : U.Sky S → ℝ) : Prop :=
  ∀ x ∈ D, ∀ ε : ℝ, 0 < ε → ∀ᶠ y in x.f,
    ∃ l u, claim y l u ∧ min (low x) H ≤ max l 0 + ε ∧ min (max u 0) H ≤ high x + ε

/-- Through a strict margin, a raw offer is covered on the sky. -/
def Tight (D : Set (U.Sky S)) (f : U.Sky S → ℝ) (p : (Σ i, S i) → ℝ) (r : ℝ) : Prop :=
  ∀ x : U.Sky S, ∀ᶠ y in x.f, 0 < p y → x ∈ D ∧ p y + r ≤ f x

variable {claim : (Σ i, S i) → ℝ → ℝ → Prop} {D T E : Set (U.Sky S)}
  {f f₀ f₁ g₀ g₁ low high : U.Sky S → ℝ} {p p₀ q₁ : (Σ i, S i) → ℝ}
  {r s H : ℝ}

lemma Tight.mono (t : Tight D f p r) (h : s ≤ r) : Tight D f p s := by
  intro x
  filter_upwards [t x] with y hy
  exact fun hp => ⟨(hy hp).1, (add_le_add le_rfl h).trans (hy hp).2⟩

private lemma open_valid (soft : Soft D f) (a : ℝ) :
    IsOpen {x | 0 < a → x ∈ D ∧ a < f x} := by
  by_cases h : 0 < a
  · simpa [h] using soft.isOpen a h.le
  · simp [h]

private lemma slack (hH : 0 ≤ H) (hr : 0 < r) (x : U.Sky S)
    (b : ∀ x ∈ D, f x ≤ H) :
    ∃ a : Icc 0 H, (0 < (a:ℝ) → x ∈ D ∧ (a:ℝ) < f x) ∧
      (x ∈ D → f x ≤ (a:ℝ) + r) ∧ (x ∉ D → (a:ℝ) = 0) := by
  by_cases h : x ∈ D
  · by_cases k : r < f x
    · refine ⟨⟨_,(sub_pos.mpr k).le,(sub_le_self _ hr.le).trans (b _ h)⟩,
        fun _ => ⟨h,sub_lt_self _ hr⟩, ?_, ?_⟩ <;> simp [h]
    · exact ⟨⟨0,le_rfl,hH⟩, by simp, fun _ => by simpa using le_of_not_gt k, fun _ => rfl⟩
  · exact ⟨⟨0,le_rfl,hH⟩, by simp [h]⟩

private lemma pay_old {p f l g b H low ε : ℝ} (he : 0 < ε)
    (h : 0 < p → p + 2*ε ≤ f) (hf : f ≤ H)
    (w : 0 < f → f - low ≤ max 0 g)
    (c : min low H ≤ max l 0 + ε)
    (z : 0 ≤ b) (s : g ≤ b + ε) :
    p - max l 0 ≤ b := by
  rcases le_or_gt p 0 with e|e
  · exact (sub_le_self _ (le_max_right ..)).trans (e.trans z)
  have k := h e
  have a := (w (by linarith)).trans (max_le (by linarith) s)
  rcases min_le_iff.mp c with c|c <;> linarith

private lemma pay_new {q g f high a u H ε : ℝ} (he : 0 < ε)
    (pos : 0 < q) (hq : q + 2*ε ≤ g)
    (w : g + high ≤ f) (hf : f ≤ H)
    (s : f ≤ a + ε)
    (c : min (max u 0) H ≤ high + ε) :
    q + max u 0 ≤ a := by
  rcases min_le_iff.mp c with c|c <;> linarith

private lemma local_claim
    (c : LocalPrices claim D H low high) (hH : 0 ≤ H)
    (hT : T ⊆ D) (hE : T ⊆ E)
    (bf₀ : ∀ x ∈ T, f₀ x ≤ H) (bf₁ : ∀ x ∈ T, f₁ x ≤ H)
    (bg₀ : ∀ x ∈ E, g₀ x ≤ H)
    (lo : ∀ x ∈ T, 0 < f₀ x → f₀ x - low x ≤ max 0 (g₀ x))
    (hi : ∀ x ∈ E, max 0 (g₀ x) < g₁ x → x ∈ T ∧ g₁ x + high x ≤ f₁ x)
    (z : ∀ y, 0 ≤ p₀ y) (ε : ℝ) (he : 0 < ε)
    (p : Tight T f₀ p₀ (2*ε)) (q : Tight E g₁ q₁ (2*ε))
    (x : U.Sky S) :
    ∃ a b : Icc 0 H, (0 < (a:ℝ) → x ∈ T ∧ (a:ℝ) < f₁ x) ∧
      (0 < (b:ℝ) → x ∈ E ∧ (b:ℝ) < g₀ x) ∧
      ∀ᶠ y in x.f, Handles (claim y) (p₀ y) a b (q₁ y) := by
  obtain ⟨a,va,sa,na⟩ := slack hH he x bf₁
  obtain ⟨b,vb,sb,_⟩ := slack hH he x bg₀
  refine ⟨a,b,va,vb,?_⟩
  have zb := b.prop.1
  have deliver : ∀ᶠ y in x.f, (b:ℝ) < q₁ y →
      x ∈ T ∧ g₁ x + high x ≤ f₁ x ∧ q₁ y + 2*ε ≤ g₁ x := by
    filter_upwards [q x] with y h g
    obtain ⟨hx,t⟩ := h (zb.trans_lt g)
    obtain ⟨u,v⟩ := hi x hx (max_lt (by linarith) (by linarith [sb hx]))
    exact ⟨u,v,t⟩
  by_cases hx : x ∈ T
  · filter_upwards [p x, deliver, c x (hT hx) ε he] with y hy d cy
    obtain ⟨l,u,m,L,R⟩ := cy
    right
    refine ⟨l,u,m,pay_old he (fun h => (hy h).2) (bf₀ x hx)
      (lo x hx) L zb (sb (hE hx)), ?_⟩
    apply or_iff_not_imp_left.mpr
    intro h
    have g := lt_of_not_ge h
    obtain ⟨_,v,t⟩ := d g
    exact pay_new he (zb.trans_lt g) t v (bf₁ x hx) (sa hx) R
  · filter_upwards [p x, deliver] with y hy d
    left
    exact ⟨le_antisymm (not_lt.mp (fun h => hx (hy h).1)) (z y),
      na hx, not_lt.mp (fun h => hx (d h).1)⟩

/-- Patch local claims to new raw offers on the same supported set `K`
(any set containing both original positive supports). -/
lemma LocalPrices.patch
    (c : LocalPrices claim D H low high) (hH : 0 ≤ H)
    (hT : T ⊆ D) (hE : T ⊆ E)
    (bf₀ : ∀ x ∈ T, f₀ x ≤ H) (bf₁ : ∀ x ∈ T, f₁ x ≤ H)
    (bg₀ : ∀ x ∈ E, g₀ x ≤ H)
    (sf : Soft T f₁) (sg : Soft E g₀)
    (lo : ∀ x ∈ T, 0 < f₀ x → f₀ x - low x ≤ max 0 (g₀ x))
    (hi : ∀ x ∈ E, max 0 (g₀ x) < g₁ x → x ∈ T ∧ g₁ x + high x ≤ f₁ x)
    (z : ∀ y, 0 ≤ p₀ y) (hr : 0 < r) (hs : 0 < s)
    (p : Tight T f₀ p₀ r) (q : Tight E g₁ q₁ s)
    {K : Set (Σ i, S i)}
    (kp : {y | 0 < p₀ y} ⊆ K) (kq : {y | 0 < q₁ y} ⊆ K) :
    ∃ p₁ q₀, Tight T f₁ p₁ 0 ∧ Tight E g₀ q₀ 0 ∧
      (∀ y, p₁ y ∈ Icc 0 H) ∧ (∀ y, q₀ y ∈ Icc 0 H) ∧
      ({y | 0 < p₁ y} ⊆ K) ∧ ({y | 0 < q₀ y} ⊆ K) ∧
      ∀ x : U.Sky S, ∀ᶠ y in x.f, Handles (claim y) (p₀ y) (p₁ y) (q₀ y) (q₁ y) := by
  classical
  let G (t : Icc 0 H × Icc 0 H) :=
    {x | 0 < (t.1:ℝ) → x ∈ T ∧ (t.1:ℝ) < f₁ x} ∩
    ({x | 0 < (t.2:ℝ) → x ∈ E ∧ (t.2:ℝ) < g₀ x} ∩
    U.sees {y | Handles (claim y) (p₀ y) t.1 t.2 (q₁ y)})
  have op : ∀ t, IsOpen (G t) := fun _ =>
    (open_valid sf _).inter ((open_valid sg _).inter (U.isClopen_sees _).isOpen)
  have loc : ∀ x, ∃ t, x ∈ G t := by
    intro x
    let ε := min r s / 2
    have h : 2*ε = min r s := by dsimp [ε]; linarith
    have LC := local_claim c hH hT hE bf₀ bf₁ bg₀ lo hi z ε (half_pos (lt_min hr hs))
      (p.mono (h.trans_le (min_le_left ..))) (q.mono (h.trans_le (min_le_right ..))) x
    obtain ⟨a,b,spec⟩ := LC
    exact ⟨(a,b),spec⟩
  let o : Icc 0 H := ⟨0,le_rfl,hH⟩
  have : Nonempty (Icc 0 H) := ⟨o⟩
  obtain ⟨m,w⟩ := Insertion.patch G op loc
  let m' y := if y ∈ K then m y else (o,o)
  refine ⟨fun y => (m' y).1,fun y => (m' y).2, ?_, ?_,
    fun _ => Subtype.prop _, fun _ => Subtype.prop _, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨t,⟨v,_,_⟩,e⟩ := w x
    filter_upwards [e] with y hy
    rw [add_zero]
    unfold m'
    rw [hy]
    split
    · exact fun h => ⟨(v h).1,(v h).2.le⟩
    · simp [o]
  · intro x
    obtain ⟨t,⟨_,v,_⟩,e⟩ := w x
    filter_upwards [e] with y hy
    rw [add_zero]
    unfold m'
    rw [hy]
    split
    · exact fun h => ⟨(v h).1,(v h).2.le⟩
    · simp [o]
  · intro y hy; by_contra n; simp [m', n, o] at hy
  · intro y hy; by_contra n; simp [m', n, o] at hy
  intro x
  obtain ⟨t,⟨_,_,g⟩,e⟩ := w x
  change ∀ᶠ y in x.f, Handles _ _ t.1 t.2 _ at g
  filter_upwards [g,e] with y gy hy
  unfold m'
  rw [hy]
  split
  · exact gy
  · rename_i n
    left
    exact ⟨le_antisymm (not_lt.mp (fun h => n (kp h))) (z y),
      rfl, not_lt.mp (fun h => n (kq h))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Insertion
