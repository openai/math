module

public import OAI.NumberTheory.Langlands.LatticeModifications.Travel.SampleTile
import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Assembly.Fit.Assemble
import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Travel

/-!
# Samples commute with travel
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Travel

open CategoryTheory Supply Filter
open scoped Classical

variable {I K : Type} {J : K → Type} {U : UFrame I} {V : ∀ k, UFrame (J k)} {W : UFrame K}
variable {P N C : Type*} {P' N' : K → Type*} [Canvas P] [∀ k, Canvas (P' k)]
variable [Preorder P] [∀ k, Preorder (P' k)] [Category* C]
variable {R : Realm U P N} {R' : ∀ k, Realm (V k) (P' k) (N' k)}
variable {T : Tram N C} {T' : ∀ k, Tram (N' k) C}

variable {S : Assembly R W R'} {B : UP W T'} {A : Probe T B}
variable {x y z : Stop U P N} {x' y' z' : ∀ k, Stop (V k) (P' k) (N' k)}

lemma Tram.Valid.between_comp (v : T.Valid R)
    (hx : R.Apt x) (hy : R.Apt y) (hz : R.Apt z)
    (l : x.tempo ≤ y.tempo) (m : y.tempo ≤ z.tempo)
    {F G H} (ex : F = x.face) (ey : G = y.face) (ez : H = z.face) :
    T.between R x y ex ey ≫ T.between R y z ey ez = T.between R x z ex ez := by
  subst F G H
  exact v.travel_comp hx hy hz l m

namespace Probe.Valid

variable (v : A.Valid S) {h : S.Span x x'} {l : S.Span y y'} {r : S.Span z z'}
include v

lemma trans (e : Eqn A h l) (f : Eqn A l r) : Eqn A h r := by
  refine ⟨e.le.trans f.le, (e.le'.and f.le').mono (fun _ t => t.1.trans t.2),
    (e.square.comp f.square v.up).congr v.up
      (v.left.travel_comp (v.fit.apt h) (v.fit.apt l) (v.fit.apt r) e.le f.le) ?_⟩
  unfold Fleet.Eqv
  filter_upwards [v.right, h.right, l.right, r.right, e.le', f.le']
    with k vk hx hy hz s t
  exact vk.between_comp hx hy hz s t (h.pal.shape k) (l.pal.shape k) (r.pal.shape k)

variable (h l)

lemma le (s : x.tempo ≤ y.tempo)
    (s' : ∀ᶠ k in W.f, (x' k).tempo ≤ (y' k).tempo)
    (p : x.pal ≤ y.pal) (p' : ∀ᶠ k in W.f, (x' k).pal ≤ (y' k).pal) :
    Eqn A h l := by
  obtain ⟨i, hx, hy⟩ : ∃ i, x.name ≠ i ∧ i ≠ y.name := ⟨x.name + y.name + 1, by omega⟩
  obtain ⟨_, _, g⟩ := v.fit.hybrid h l l.pal s s' i
  have ax := v.fit.apt h
  have ay := v.fit.apt l
  have ag := v.fit.apt g
  have xsep := (v.fit.left.tempo h.time).separated
  have ysep := (v.fit.left.tempo l.time).separated
  refine v.trans (v.link h g ⟨ax, ag, ⟨⟨le_rfl, s.2⟩, xsep⟩, p, hx⟩ ?_).1
    (v.link g l ⟨ag, ay, ⟨⟨s.1, le_rfl⟩, ysep⟩, le_rfl, hy⟩ ?_).1
  · filter_upwards [h.right, g.right, h.card, s', p'] with k ak bk ck sk pk
    have nx : (x' k).name ≠ i := (show x.name = (x' k).name from ck.name) ▸ hx
    exact ⟨ak, bk, ⟨⟨le_rfl, sk.2⟩, ck.tempo.right.separated⟩, pk, nx⟩
  · filter_upwards [g.right, l.right, l.card, s'] with k ak bk ck sk
    have ny : i ≠ (y' k).name := (show y.name = (y' k).name from ck.name) ▸ hy
    exact ⟨ak, bk, ⟨⟨sk.1, le_rfl⟩, ck.tempo.right.separated⟩, le_rfl, ny⟩

lemma mixer (s : x.tempo ≤ y.tempo) (s' : ∀ᶠ k in W.f, (x' k).tempo ≤ (y' k).tempo)
    {p p'} (hp : S.Match p p')
    (hx : x.pal ≤ p) (hx' : ∀ᶠ k in W.f, (x' k).pal ≤ p' k)
    (hy : y.pal ≤ p) (hy' : ∀ᶠ k in W.f, (y' k).pal ≤ p' k) : Eqn A h l := by
  obtain ⟨i, hn⟩ : ∃ i, y.name ≠ i := ⟨_, Nat.ne_of_lt (Nat.lt_succ_self _)⟩
  obtain ⟨_, _, g⟩ := v.fit.peer l hp i
  have ys : y.tempo.Step y.tempo := ⟨le_rfl, (v.fit.left.tempo l.time).separated⟩
  refine v.trans (v.le h g s s' hx hx')
    ((v.link l g ⟨v.fit.apt l, v.fit.apt g, ys, hy, hn⟩ ?_).2 le_rfl (.of_forall fun _ => le_rfl))
  filter_upwards [l.right, g.right, l.card, hy'] with k ak bk ck pk
  have ny : (y' k).name ≠ i := (show y.name = (y' k).name from ck.name) ▸ hn
  exact ⟨ak, bk, ⟨le_rfl, ck.tempo.right.separated⟩, pk, ny⟩

end Probe.Valid

namespace Assembly

/-- Matched palettes can be bridged, via a third and common extensions. -/
def Connected (S : Assembly R W R') : Prop :=
  ∀ ⦃p p' q q'⦄, S.Match p p' → S.Match q q' →
    ∃ a a' b b' c c', S.Match a a' ∧ S.Match b b' ∧ S.Match c c' ∧
      p ≤ b ∧ a ≤ b ∧ q ≤ c ∧ a ≤ c ∧
      (∀ᶠ k in W.f, p' k ≤ b' k) ∧ (∀ᶠ k in W.f, a' k ≤ b' k) ∧
      (∀ᶠ k in W.f, q' k ≤ c' k) ∧ (∀ᶠ k in W.f, a' k ≤ c' k)

end Assembly

namespace Probe.Valid

/-- When assembled stops match components on both sides and can be
bridged, the travel arrows commute with the sampling arrows. -/
theorem square (v : A.Valid S) (hc : S.Connected)
    (h : S.Span x x') (l : S.Span y y') (s : x.tempo ≤ y.tempo)
    (s' : ∀ᶠ k in W.f, (x' k).tempo ≤ (y' k).tempo) :
    A.Square (T.travel R x y) (h.between l T') := by
  obtain ⟨_, _, _, _, _, _, ha, hb, hd, b₁, b₂, d₁, d₂, b₃, b₄, d₃, d₄⟩ :=
    hc h.pal l.pal
  obtain ⟨_, _, g⟩ := v.fit.peer l ha 0
  exact (v.trans (v.mixer h g s s' hb b₁ b₃ b₂ b₄)
    (v.mixer g l le_rfl (.of_forall fun _ => le_rfl) hd d₂ d₄ d₁ d₃)).square

end Probe.Valid

end OAI.NumberTheory.Langlands.LatticeModifications.Travel
