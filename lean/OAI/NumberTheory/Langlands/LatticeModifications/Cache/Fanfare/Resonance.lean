module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Buzz
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Brass
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Clapper
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Clang

/-! # Buzz ratios realized by annual scalar sounds -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare

open _root_.CategoryTheory Filter

open DG PIT
open scoped Ac

noncomputable section

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
  {F : Folio M D ι} {L : Lab ι} {m : Seal.Mode}
  [Serre.Available.{0}]

def Heard (F : Folio M D ι) : Prop :=
  ∀ x, ∀ᶠ p in F.studio.test.high, F.roll.live x p

variable {s : F.Setting} {w : s.Watts}
  {e : Performance (F.venue L m).C F.thread}
  {a : F.thread} {k : F.room.Region}
  (p : Pipe w a k) (r : Beats F.room.tails e a)
  (g : Mor a a)

/-- On each generator x, ratios are (eventually) the image of
the loop edge built from any annual representative v of the pipe's tone. -/
def Resonates : Prop :=
  ∀ x, ∀ᶠ i in F.room.tails, ∀ᶠ j in F.room.tails,
    ∀ (c : Bool) (v : Blip M.bench) (h : Hush F.hedge v) (o : F.hedge.Open),
      s.arr v = p.tone (Beats.note g c) i j →
      (r.buzz g).flit.ratio (F.X L m x) i j c = F.line L m (clapper F h o x)

lemma Awards.opened (he : Awards F w e) : F.Open := by
  obtain ⟨_, _, _, hl⟩ := he
  obtain ⟨_, hb, _⟩ := hl.plays
  exact hb.op

lemma Awards.bank (he : Awards F w e) : F.room.Bank F.base :=
  (F.U.store_bank _ _).mpr he.opened.bank

lemma Awards.resonance [Rollout.Tools] (he : Awards F w e)
    (hF : Heard F) (hk : k ≤ F.base) :
    ∃ r : Beats F.room.tails e a, Resonates p r g := by
  obtain ⟨l, Y, f, hl⟩ := he
  let q : F.Prompt L m F.thread := ⟨s, l, Y, f, w.wick⟩
  obtain ⟨b, hb, jitter⟩ := show ∃ b : q.Cue e.action, _ from hl.plays
  obtain ⟨u, hu, seen⟩ := jitter p.iso (p.escapes_mono hk)
  let r : Beats F.room.tails e a := ⟨u, hu⟩
  refine ⟨r, fun x => ?_⟩
  filter_upwards [seen x] with i hi
  filter_upwards [seen x] with j hj
  intro c v h o hv
  erw [r.ratio]
  refine detect_line hb (hF x) _ _ (fun n hn => ?_)
  have tone : q.say (clapper F h o x) n hn hn =
      w.active.impulse (p.tone (Beats.note g c) i j) (q.wire x n hn) := by
    rw [← hv]
    exact clapper_read w l h o x n hn
  rw [tone]
  exact Clang.senses_pair (b.mod n) q.c.zip (q.row x n hn)
    _ _ _ (r := p.iso i) (t := p.iso j) (hi n hn) (hj n hn)

omit [AddCommGroup D] in
lemma Pipe.annual (hk : k ≤ F.base) (i j : F.room.Region) :
    ∃ v : Blip M.bench, Hush F.hedge v ∧ s.arr v = p.tone g i j :=
  (w.bank_cls _ _).mp (w.vault.mono hk _ (p.tone_held g i j))

end

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare
