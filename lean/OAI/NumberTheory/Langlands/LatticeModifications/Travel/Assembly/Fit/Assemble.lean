module

public import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Assembly
import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Triangle

/-!
# Assemble stops and tiles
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

namespace Assembly

namespace Fit

variable (v : S.Fit)
include v

lemma lift_span (h : S.Span x x') :
    S.Lift {x.card} x.pal x.data (fun k => {(x' k).card})
      (fun k => (x' k).pal) (fun k => (x' k).data) :=
  have hx : R.Layout {x.card} x.pal := by
    obtain ⟨_, ha⟩ := v.left.has_stop h.pal.left h.time x.name
    exact ha.toLayout
  ⟨hx, h.right, h.pal, h.card.mono (fun _ => Deck.sync_singleton), h.merge⟩

lemma apt (h : S.Span x x') : R.Apt x :=
  v.lift (v.lift_span h)

private lemma agree_span (h : S.Span x x') {n' : ∀ k, N' k}
    (ha : ∀ᶠ k in W.f, (R' k).agree {(x' k).card} (x' k).data (n' k)) :
    R.agree {x.card} x.data (S.merge n') := by
  rw [h.merge]
  exact v.agree (v.lift_span h).sync ha

lemma lift_tile (h : S.Span x x') (l : S.Span y y') (hl : R.Link x y)
    {n' : ∀ k, N' k} (ht : ∀ᶠ k in W.f, (R' k).Tile (x' k) (y' k) (n' k)) :
    S.Lift {x.card, y.card} y.pal (S.merge n')
      (fun k => {(x' k).card, (y' k).card}) (fun k => (y' k).pal) n' := by
  have hd := v.left.pair_layout hl
  refine ⟨hd, ht.mono (fun _ t => t.station), l.pal, Deck.sync_family S.π ?_, rfl⟩
  filter_upwards [h.card, l.card, ht] with k hx hy ht
  exact Deck.tune_pair hd.valid ht.station.valid hx hy

lemma tile (h : S.Span x x') (l : S.Span y y') (hl : R.Link x y)
    {n' : ∀ k, N' k} (ht : ∀ᶠ k in W.f, (R' k).Tile (x' k) (y' k) (n' k)) :
    R.Tile x y (S.merge n') :=
  ⟨hl, v.lift (v.lift_tile h l hl ht),
    v.agree_span h (ht.mono fun _ t => t.agree₁),
    v.agree_span l (ht.mono fun _ t => t.agree₂)⟩

lemma has_tile (hl : ∀ᶠ k in W.f, (R' k).Link (x' k) (y' k)) :
    ∃ n' : ∀ k, N' k, ∀ᶠ k in W.f, (R' k).Tile (x' k) (y' k) (n' k) := by
  have : ∀ k, Nonempty (N' k) := fun k => ⟨(x' k).data⟩
  exact W.eventually_exists.mp ((v.right.and hl).mono fun _ ⟨hk, h⟩ => hk.has_tile h)

variable {p : P} {p' : ∀ k, P' k} {t : Tempo U} {t' : ∀ k, Tempo (V k)}

lemma has_span [∀ k, Nonempty (N' k)] (hp : S.Match p p') (ht : R.time t)
    (ht' : ∀ᶠ k in W.f, (R' k).time (t' k) ∧ Tempo.Sync (S.proj k) t (t' k))
    (i : ℕ) :
    ∃ (m : N) (m' : ∀ k, N' k),
      S.Span ⟨p, t, i, m⟩ (fun k => ⟨p' k, t' k, i, m' k⟩) := by
  have he : ∀ᶠ k in W.f, ∃ m, (R' k).Apt ⟨p' k, t' k, i, m⟩ := by
    filter_upwards [hp.right, v.right, ht'] with k hpk vk htk
    exact vk.has_stop hpk htk.1 i
  obtain ⟨m', hm'⟩ := W.eventually_exists.mp he
  exact ⟨_, _, ht, hm', hp, ht'.mono (fun k hk => ⟨hk.2, hp.shape k, rfl⟩), rfl⟩

lemma peer (h : S.Span x x') (hp : S.Match p p') (i : ℕ) :
    ∃ (m : N) (m' : ∀ k, N' k),
      S.Span ⟨p, x.tempo, i, m⟩ (fun k => ⟨p' k, (x' k).tempo, i, m' k⟩) :=
  haveI : ∀ k, Nonempty (N' k) := fun k => ⟨(x' k).data⟩
  v.has_span hp h.time ((h.right.and h.card).mono fun _ ⟨hx, hc⟩ =>
    ⟨hx.in_time, hc.tempo⟩) i

lemma hybrid (h : S.Span x x') (l : S.Span y y') (hp : S.Match p p')
    (le : x.tempo ≤ y.tempo) (le' : ∀ᶠ k in W.f, (x' k).tempo ≤ (y' k).tempo) (i : ℕ) :
    ∃ (m : N) (m' : ∀ k, N' k),
      S.Span ⟨p, hybrid x.tempo y.tempo, i, m⟩
        (fun k => ⟨p' k, hybrid (x' k).tempo (y' k).tempo, i, m' k⟩) := by
  have hl := v.left.mix h.time l.time le
  have : ∀ k, Nonempty (N' k) := fun k => ⟨(x' k).data⟩
  refine v.has_span hp hl ?_ i
  filter_upwards [v.right, h.right, l.right, h.card, l.card, le']
    with k vk hx hy cx cy lk
  have hr := vk.mix hx.in_time hy.in_time lk
  exact ⟨hr, v.left.tempo hl, vk.tempo hr, cx.tempo.design, cy.tempo.regime, cy.tempo.traces⟩

end Fit

end Assembly

end OAI.NumberTheory.Langlands.LatticeModifications.Travel
