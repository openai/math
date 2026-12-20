module
public import OAI.NumberTheory.RankCircuits.LT.Match.Forge
public import OAI.NumberTheory.RankCircuits.LT.Match.Deep
public import OAI.NumberTheory.RankCircuits.LT.Match.Playback

/-! Geometric comparison and hit count. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Classical

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {S : Set Nat.Primes} {t : Flight F E}

namespace Setup
variable {a : Tones E} {p : Setup t S}
  {A : Parcel E} {B : Parcel F} {r : ℂ} {N : ℕ}
  (u : Recorder p.up A r N) (d : Recorder p.down B r N)

lemma compare [Arch.Law] [FiniteLaw] [Geo.Law]
    (safe : p.desk.Safe ∅ A B) :
    d.feed.atom p.score.target = t.d * u.feed.atom p.score.target := by
  apply Tape.compare d.feed p.score.shape p.score.out
  intro L nd ok
  have v : p.score.Valid L := ⟨nd,ok⟩
  have g := p.strike_compare
    (u.engine.gate.local_shots v N)
    (d.engine.gate.local_shots v N)
    (p.middle_match safe v N) N
  rw [p.score.shape_out]
  exact g.mono fun n e => e _ _ (u.strikes v n) (d.strikes v n)

lemma down_atom :
    d.feed.atom p.score.target = Nat.card d.Hit * r^N :=
  d.atom fun _ _ => congrArg _ (congrFun p.down_spin _)

lemma up_atom [Lyric] (h : Peak p a) :
    u.feed.atom p.score.target = r^N := by
  have : Nonempty u.Hit := by
    obtain ⟨_,c⟩ := h.top_claim
    obtain ⟨i,_⟩ := u.wake c
    exact ⟨i⟩
  have : Subsingleton u.Hit := ⟨fun i j => by
    obtain ⟨_,e⟩ := h.prop (u.clef i) (u.clef j)
    exact Subtype.ext (Subtype.ext (u.separate e))⟩
  rw [u.atom (fun i => h.fixed (u.clef i)),
      Nat.card_unique, Nat.cast_one, one_mul]

lemma count_of_size (size : Nat.card d.Hit = t.d) : Count p := by
  obtain ⟨⟨i⟩,fin⟩ := Nat.card_pos_iff.mp (size.symm ▸ t.prime.pos)
  refine ⟨⟨_,_,d.clef i⟩, ?_⟩
  intro s hs
  have k (l : s) : ∃ i : d.Hit, d.line i.1 = l.val := by
    obtain ⟨_,c⟩ := hs _ l.property
    exact d.wake c
  choose g hg using k
  have inj : Function.Injective g :=
    fun x y e => Subtype.ext (by rw [← hg, ← hg, e])
  simpa [size] using Nat.card_le_card_of_injective g inj

theorem count [Arch.Law] [FiniteLaw] [Geo.Law] [Lyric] [Kernel.Playback]
    (h : Peak p a) : Count p := by
  obtain ⟨A,B,r,eu,ed,k⟩ := p.forge h
  obtain ⟨n,⟨v⟩,⟨w⟩⟩ := (eu.record.and ed.record).exists
  apply count_of_size w
  have e := compare v w k
  rw [down_atom, up_atom v h] at e
  exact_mod_cast mul_right_cancel₀ (pow_ne_zero _ eu.loud) e

end Setup

end OAI.NumberTheory.RankCircuits.LT.Match
