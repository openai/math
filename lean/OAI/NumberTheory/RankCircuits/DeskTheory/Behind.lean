module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Recover
public import OAI.NumberTheory.RankCircuits.DeskTheory.Attach
public import OAI.NumberTheory.RankCircuits.DeskTheory.Rebase

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

namespace Reel

/-- This bit of the port can be recovered arbitrarily far behind. The
record may be different for each bit. -/
def Trail (x : Reel C Ω α) (f : α → Bool) :=
  ∀ a : ℝ, ∀ᶠ s in horizon, ∃ d ≤ a, (x.shot s).cfg.Holds (S.core d) (f ∘ x.port)

/-- The bits recovered behind separate the alphabet. -/
def Behind (x : Reel C Ω α) :=
  ∀ ⦃i j : α⦄, i ≠ j → ∃ f : α → Bool, x.Trail f ∧ f i ≠ f j

variable {x : Reel C Ω α} {y : Reel C Ω' β}

lemma Iso.trail {e E} (h : x.Iso y e E) {f : β → Bool} (hy : y.Trail f) :
    x.Trail (f ∘ e) := by
  intro a
  filter_upwards [hy a] with s hs
  obtain ⟨d,hd,u⟩ := hs
  refine ⟨d,hd,?_⟩
  rw [h.shot,Function.comp_assoc,h.port]
  exact u.pull E

lemma Iso.behind {e E} (h : x.Iso y e E) (hy : y.Behind) : x.Behind := by
  intro i j hij
  obtain ⟨f,t,n⟩ := hy (e.injective.ne hij)
  exact ⟨_,h.trail t,n⟩

lemma Trail.prod_fst {f} (t : x.Trail f) :
    (x.prod y).Trail (f ∘ Prod.fst) := by
  intro a
  filter_upwards [t a] with s hs
  obtain ⟨d,hd,u⟩ := hs
  exact ⟨d,hd,(u.pull Prod.fst).add⟩

lemma Trail.prod_snd {f} (t : y.Trail f) :
    (x.prod y).Trail (f ∘ Prod.snd) :=
  (prod_comm_iso ..).trail t.prod_fst

lemma Behind.prod (hx : x.Behind) (hy : y.Behind) :
    (x.prod y).Behind := by
  intro i j hij
  by_cases h : i.1 = j.1
  · obtain ⟨_,t,n⟩ := hy (show i.2 ≠ j.2 from fun e => hij (Prod.ext h e))
    exact ⟨_,t.prod_snd,n⟩
  · obtain ⟨_,t,n⟩ := hx h
    exact ⟨_,t.prod_fst,n⟩

lemma behind_unit : (unit C).Behind :=
  fun _ _ h => (h (Subsingleton.elim ..)).elim

lemma Trail.install {f} (t : x.Trail f) (D : ℝ → Shot C α) :
    (x.install D).Trail f := by
  intro a
  filter_upwards [rest_tendsto.eventually (t a)] with s hs
  obtain ⟨d,hd,u⟩ := hs
  exact ⟨d,hd,u.add⟩

lemma Behind.install (h : x.Behind) (D : ℝ → Shot C α) :
    (x.install D).Behind := by
  intro i j hij
  obtain ⟨_,t,n⟩ := h hij
  exact ⟨_,t.install D,n⟩

lemma Trail.placeAt {f} (t : x.Trail f) (b : ℝ) : (x.placeAt b).Trail f := by
  intro a
  filter_upwards [t (a-b)] with s hs
  obtain ⟨d,hd,u⟩ := hs
  exact ⟨d+b,le_sub_iff_add_le.mp hd,u.shift b⟩

lemma Behind.placeAt (h : x.Behind) (b : ℝ) : (x.placeAt b).Behind := by
  intro i j hij
  obtain ⟨_,t,n⟩ := h hij
  exact ⟨_,t.placeAt b,n⟩

lemma behind_of_full
    (h : ∀ a : ℝ, ∀ᶠ s in horizon, ∃ d ≤ a,
      (x.shot s).cfg.Holds (S.core d) x.port) :
    x.Behind := by
  classical
  intro i j hij
  refine ⟨fun u => decide (u = j),fun a => ?_,by simp [hij]⟩
  filter_upwards [h a] with s hs
  obtain ⟨d,hd,u⟩ := hs
  exact ⟨d,hd,u.comp _⟩

lemma Trail.recover {f} (t : x.Trail f) (hp : x.Ported) {a : ℝ} (ha : a ≤ 0) :
    ∀ᶠ s in horizon, RD (x.shot s).cfg (S.core a) (f ∘ x.port) := by
  filter_upwards [t a,eventually_ge 0] with s hs s0
  obtain ⟨_,hl,u⟩ := hs
  exact (RD.holds u).between (RD.holds ((hp s0).comp f)) hl ha

lemma Behind.recover [Finite Ω] (h : x.Behind) (hp : x.Ported)
    {a : ℝ} (ha : a ≤ 0) :
    ∀ᶠ s in horizon, RD (x.shot s).cfg (S.core a) x.port := by
  have g : ∀ᶠ s in horizon, ∀ i j, x.port i ≠ x.port j →
      ∃ (B : Type) (f : Ω → B), RD (x.shot s).cfg (S.core a) f ∧ f i ≠ f j := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    by_cases e : x.port i = x.port j
    · exact Eventually.of_forall fun _ k => (k e).elim
    obtain ⟨_,t,n⟩ := h e
    exact (t.recover hp ha).mono fun _ r _ => ⟨_,_,r,n⟩
  exact g.mono fun _ => RD.separated

end Reel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
