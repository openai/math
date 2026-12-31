module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Session

/-!
# Power estimates and positivity
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Analysis.Langlands

open Logic.Langlands.Pulse Real

section

variable {A : Alphabet} {D : Drum A} {L : Mill} {s : Side} {C : Climate L.S}

lemma Drum.tier_le (D : Drum A) (s : Side) : D.level (D.tier s) ≤ D.f := by
  apply le_trans _ D.core_le
  cases s with
  | low => exact D.level_le (.left ..)
  | high => exact D.level_le (.right ..)

lemma Drum.bank_le (D : Drum A) (s : Side) (R : Alphabet) :
    D.level (D.bank s R) ≤ D.f + D.level R := by
  rw [D.level_prod]
  exact add_le_add (D.tier_le s) le_rfl

lemma Gust.power {R : Alphabet} {w : L.S.Flag (A.prod R)} (hw : Gust D C s R w)
    (hc : C.Valid) : pairing w w ≤ D.f + D.level R := by
  obtain ⟨X,p,h,rfl⟩ := hw
  rw [hc.pairing_tag, ←pow_two]
  exact h.trans (D.bank_le ..)

lemma Binding.power {P : Panel} {J : Type} [Fintype J] (B : Binding D s J P)
    (T : Texture L D s J) (hc : C.Valid) (ha : 0 ≤ D.amp) (j : J) :
    Placed C (B.sheet T C j) ∧
    pairing (B.sheet T C j) (B.sheet T C j) ≤
      D.f + D.level P.rear + (D.f + D.f) := by
  rw [B.sheet_step T hc ha, Texture.step]
  refine ⟨D.placed_stack s hc (placed_tag hc ..) .., ?_⟩
  rw [D.pairing_stack s hc (placed_tag hc ..), hc.pairing_tag]
  have aux {x : ℝ} {Y : Alphabet} (h : x = D.amp ∨ x = 0) (le : D.level Y ≤ D.f) :
      x*x*log (Nat.card Y) ≤ D.f := by
    rw [←pow_two]
    rcases h with rfl|rfl
    · exact le
    · simpa using D.f_nonneg
  refine add_le_add ?_ (add_le_add (aux ?_ (D.tier_le _)) (aux ?_ D.bonus_le))
  · rw [←pow_two]
    exact (D.level_le (P.axis B.e s j)).trans (D.bank_le ..)
  · cases s <;> simp [sel]
  · unfold Texture.boost; split <;> simp

end

open Binding

variable [Scope] [Clock] {J : Type} [Fintype J] [Nonempty J]
    {L : ∀ [Tick], Mill} {A : ∀ [Tick], Alphabet} {D : ∀ [Tick], Drum A}
    {s : Side}

lemma tame_bound {S : ∀ [Tick], Static} {x : ∀ [Tick], S.Flag A}
    {v : ∀ [Tick], ℝ} (m : Moderate base (glim v)) (b : Often (pairing x x ≤ v)) :
    Tame x := by
  rw [tame_dot,dot,moderate_ink]
  refine m.of_le ?_ ?_
  · pulse; rw [pairing_self]; positivity
  · pulse [b] with h; exact h

namespace Session

variable
    {C : ∀ [Tick], Climate L.S}
    {T : ∀ [Tick], Texture L D s J}
    {r : ∀ [Tick], Roster}
    {z : ∀ [Tick], L.F.board.Flag A}
    {P : ∀ [Tick], Palette D s J} {ε : HR}
    (h : Session C T r z P ε)

include h


lemma safe (B : ∀ [Tick], Binding D s J P.panel) (j : ∀ [Tick], J) :
    Often (Placed C (B.sheet T C j)) ∧ Tame (B.sheet T C j) := by
  constructor
  · pulse [h.gauge.climate,h.gauge.drum.amp] with hc ha
    exact (B.power T hc ha j).1
  apply tame_bound (v := D.f + D.level P.panel.rear + (D.f + D.f))
  · simp only [glim_add]
    have m := h.gauge.drum.size
    exact (m.add h.rear).add (m.add m)
  · pulse [h.gauge.climate,h.gauge.drum.amp] with hc ha
    exact (B.power T hc ha j).2

variable [SessionKit]

lemma rear_pos :
    0 ≤ dot (L.F.board.run (.left A P.panel.rear) z)
      (L.F.board.play (C.tag (.right A P.panel.rear) (chill D s (Nat.card J)))) := by
  apply h.positive
  · pulse [h.gauge.climate] with hc
    exact placed_tag hc ..
  · let m : ℝ := copies (Nat.card J) s
    let a : ℝ := (sel s (m-1) m)^2
    apply tame_bound (v := a * D.level P.panel.rear)
    · rw [glim_mul]
      exact (limited_std a).moderate.mul h.rear
    pulse [h.gauge.climate] with hc
    rw [hc.pairing_tag]
    unfold chill a m Drum.level
    cases s <;> simp only [sel] <;> exact le_of_eq (by ring)
  pulse [h.gauge.climate] with hc
  intro Y p
  rw [Drum.tag, ← Climate.tag_trans,
    hc.pairing_tag_apart ((Port.apart _ _).pre_left _)]

lemma gust_pos [EN.PredictionResults] {u : ∀ [Tick], L.S.Flag (A.prod P.panel.rear)}
    (hu : Often (Gust D C s P.panel.rear u)) :
    0 ≤ dot (L.F.board.run (.left A P.panel.rear) z) (L.F.board.play u) := by
  apply h.positive
  · pulse [hu,h.gauge.climate] with g hc
    obtain ⟨_,_,_,e⟩ := g; rw [← e]; exact placed_tag hc ..
  · apply tame_bound (v := D.f + D.level P.panel.rear)
    · rw [glim_add]; exact h.gauge.drum.size.add h.rear
    pulse [hu,h.gauge.climate] with g hc; exact g.power hc
  pulse [hu,h.gauge.climate,h.gauge.drum.amp] with g hc ha
  intro Y p; obtain ⟨_,_,_,e⟩ := g
  rw [←e,Drum.tag,←Climate.tag_trans]; exact positive_hot hc _ _ ha ha

end Session
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
