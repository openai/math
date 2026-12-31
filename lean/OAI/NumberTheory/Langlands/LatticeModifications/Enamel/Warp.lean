module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enamel.Slip
import OAI.NumberTheory.Langlands.LatticeModifications.Enamel.Relay
import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Pace
import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Nib

/-!
# Scheduling and eligibility on singleton trays
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enamel

open Supply Easel Finset

variable {S : Scheme} {p : Ticket} {T : Tray}

lemma inventory (e : T = {p}) : T.kit.tokens = p.lane.tokens := by simp [e, Tray.kit]

lemma listed (e : T = {p}) {t : Token} (k : t ∈ T.kit.tokens) : p.lane.Listed t :=
  Lane.listed (inventory e ▸ k)

lemma rear_ticket (e : T = {p}) : T.last = p := by
  have h : ∃ x, T.Last x ∧ ∀ y, T.Last y → x.name ≤ y.name :=
    ⟨p, by simp [e, Tray.Last]⟩
  have mem : T.last ∈ T := (Classical.epsilon_spec h).1.1
  simpa [e] using mem

private lemma finish (e : T = {p}) (shape : p.shape = S.face) (n : 8 ≤ p.lane.n) :
    ∃ t ∈ T.kit.tokens, t.kind = .mark S.col.2 false ∧ stripes p.draft.n ≤ row t ∧
      (T.mark S.face).word = {t} := by
  have w : S.col ∈ S.face := mem_singleton_self _
  have name : S.face.name S.col.1 = S.col.2 :=
    congrArg Prod.snd (mem_singleton.mp (Face.name_mem (Face.slot_mem w)))
  have k : S.col ∈ p.lane.shape := show _ ∈ p.shape from shape.symm ▸ w
  rw [inventory e, Tray.mark, rear_ticket e]
  refine ⟨_, (Lane.listed_mark le_rfl (Nat.zero_le _) k false (show 0 < p.lane.n by omega)).mem,
    rfl, rear rfl, ?_⟩
  refine (Scheme.word_one (S := S) rfl).trans ?_
  simp [Lane.last, Lane.marker, Marker.token, name, Lane.mark]

lemma earlier {S' : Scheme} {d d' : Draft} {t u : Token} {x y : Badge}
    (h : t.addr.n < u.addr.n ∨ t.addr.n = u.addr.n ∧ row t < row u)
    (f : x ∈ ink S d t) (g : y ∈ ink S' d' u) : y.exp < x.exp := by
  rw [ink_eq] at f g
  obtain ⟨_, _, _, rfl⟩ := Brush.core f
  obtain ⟨_, _, _, rfl⟩ := Brush.core g
  exact advance h

private lemma zoom {m : ℕ} (e : ∀ p ∈ T, p.zoom = m) {x : Badge} (k : x ∈ T.badges) :
    T.zoom x.lane = m :=
  e _ (Classical.epsilon_spec (Tray.of_badge k).1).1

lemma scan {d : Draft} {m : ℕ} (L : S.Legible d T) (e : ∀ p ∈ T, p.zoom = m) :
    Scan S d m T where
  scans t kt x k := by
    rw [ink_eq] at k
    have kx := L.brush kt k
    refine ⟨kx, ?_, by rw [Tray.micro, zoom e kx]⟩
    obtain ⟨r, rfl⟩ := (Tray.of_badge kx).2
    exact r.expo.2
  positions t kt u ku x f y g := by
    have f₀ := f
    have g₀ := g
    rw [ink_eq] at f g
    have kx := L.brush kt f
    have ky := L.brush ku g
    refine ⟨Tray.exp_injective kx ky, ?_⟩
    rintro (w | w)
    · have h := Scheme.brush_lags f g w
      simpa [Tray.lags, zoom e kx, zoom e ky] using h
    · exact earlier (.inr ⟨(L.n kt).trans (L.n ku).symm, w⟩) f₀ g₀

lemma layout (e : T = {p}) (shape : p.shape = S.face) (n : 8 ≤ p.lane.n)
    (L : S.Legible p.draft T) : Layout S p T where
  stocks := ⟨inventory e, fun _ => L.n⟩
  ample := ample n
  last := finish e shape n
  toScan := scan L (by simp [e])

open Filter

private lemma precise {d : Draft} (L : S.Legible d T)
    (lit : ∀ t ∈ T.kit.tokens, S.tone t.addr.lane = .literal)
    (small : ((dials d).wob : ℝ) < mesh d.n)
    (total : (T.kit.tokens.card : ℝ) * (dials d).wob < mesh d.n) : Fine S d T := by
  refine ⟨L, lit, show (dials d).wob ≤ mesh d.n from (Rat.cast_lt.mp small).le, ?_⟩
  intro A a
  have x := L.net_lit a (fun t k => lit t (a k))
  have i : (A.card : ℚ) ≤ T.kit.tokens.card := Nat.cast_le.mpr (card_le_card a)
  refine ⟨sub_nonneg.mp (L.net_nonneg a), sub_lt_iff_lt_add'.mp ?_⟩
  exact (x.trans (mul_le_mul_of_nonneg_right i (dials d).wob_pos.le)).trans_lt
    (by exact_mod_cast total)

lemma smooth {I : Type} {U : UFrame I} {c : Card U} {R : Roster I}
    (shape : c.shape = S.face) (tone : S.tone c.name = .literal)
    (v : c.tempo.Valid) (r : ∀ᶠ i in U.f, R i = {c.ticket i}) :
    Smooth U S c.tempo.design.seq R := by
  let D : Deck U := {c}
  have h : S.Choir D c.tempo :=
    ⟨Deck.valid_singleton c v, singleton_nonempty _, by simp [D, shape], by simp [D]⟩
  have pos (n : ℕ) : (0 : ℝ) < mesh n := Rat.cast_pos.mpr (mesh_pos _)
  refine ⟨v.design.tendsto, ?_⟩
  filter_upwards [r, h.legible, wob_small v.design _ pos, h.lot_wob _ pos] with i e L small total
  have w : D.tray i = {c.ticket i} := by simp [Deck.tray, D]
  rw [e, ← w]
  refine precise L ?_ small total
  intro t a
  rw [(listed w a).name]
  exact tone

end OAI.NumberTheory.Langlands.LatticeModifications.Enamel
