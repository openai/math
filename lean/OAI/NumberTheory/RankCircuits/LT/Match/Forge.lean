module
public import OAI.NumberTheory.RankCircuits.LT.Match.Engine
public import OAI.NumberTheory.RankCircuits.LT.Match.Mist
public import OAI.NumberTheory.RankCircuits.LT.Match.Clef
public import OAI.NumberTheory.RankCircuits.LT.Amp.Level

/-! Produce a safe engine pair at a peak. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Classical

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {S : Set Nat.Primes} {m : Score E S}

namespace Side
variable {P : Side m K}

private lemma product {ι R : Type*} [Fintype ι] [Monoid R]
    (f : ι → R) (h : ∀ i j, Commute (f i) (f j)) :
    Finset.univ.noncommProd f (fun i _ j _ _ => h i j) =
      (Finset.univ.toList.map f).prod := by
  simpa using Finset.noncommProd_toFinset Finset.univ.toList f
    (fun i _ j _ _ => h i j) (Finset.nodup_toList _)

lemma fog_texture (h : Knob) : Ade.ArchTexture (fog h (skyList K)) := by
  have c (v w : Spot K none) : Commute (h.ade v) (h.ade w) :=
    (Gen.sky (S:=∅) v h).quiet (.sky ..)
  rw [fog,skyList, ← product _ c]
  exact Ade.archTexture_prod h.loc h.smooth_loc _

lemma Mist.smooth {A} (a : P.Mist A) {X} (l : Ade.leftLevel K (A*X)) :
    (A*X).Smooth := by
  obtain ⟨h,Y,_,rfl⟩ := a
  rw [mul_assoc] at l ⊢
  exact (fog_texture h).smooth l

lemma forge {A} (a : P.Mist A) {j} (hs : m.plain j) (freq : m.freq j = -2)
    {b} (mute : P.HushChime b j) (ne : b.response ≠ 0) :
    P.Engine (A * P.chime b j) b.response := by
  have g := a.gate.mul (P.gate_chime hs freq b)
  rw [one_mul] at g
  have l := g.D_level
  refine ⟨g,ne,P.pos,g.D_self,P.kills_chime hs mute A,?_,l,?_⟩
  · rw [D,mul_assoc,mul_assoc] at l ⊢
    exact a.smooth l
  · intro v
    rw [D,mul_assoc,mul_assoc]
    exact (a.rough v).mul _

end Side

namespace Setup
variable {t : Flight K E} [FiniteLaw] [Arch.Law] (p : Setup t S)

lemma tail_ticket : p.desk.Safe ∅ p.up.tail p.down.tail := by
  refine Desk.Safe.lim (p.up.clip_limit Function.surjective_id)
    (p.down.clip_limit (Key.under_surj _)) (.of_forall fun s => ?_)
  induction s using Finset.induction_on with
  | empty =>
    rw [Side.clip_empty, Side.clip_empty]
    exact .one
  | insert i s _ ih =>
    rw [Side.clip_insert, Side.clip_insert]
    exact (p.ball_ticket i.1).mul ih

lemma R_ticket : p.desk.Safe ∅ p.up.R p.down.R :=
  p.pad_ticket.mul p.tail_ticket

lemma middle_match {A B} (h : p.desk.Safe ∅ A B) {L} (v : p.score.Valid L) (N : ℕ) :
    t.Matches (p.up.shots L * p.up.M A ^ N) (p.down.shots L * p.down.M B ^ N) :=
  ((p.shots_ticket v).mul ((h.mul p.R_ticket).pow N)).check

/-- There are safe engines with same response. -/
theorem forge {a} (peak : Peak p a) :
    ∃ A B r, p.up.Engine A r ∧ p.down.Engine B r ∧ p.desk.Safe ∅ A B := by
  obtain ⟨q,hq,w,f,hs,b,ne,bu,bd⟩ := Arch.Law.annihilate t peak.summit.ac S p.cofin
    (fun _ h => (p.good h).under t.i) (fun _ => p.good)
    _ peak.summit.aux p.up.windows p.down.windows
  let j : Key E S := ⟨q,hq,w⟩
  have s : p.score.plain j := hs
  have freq : p.score.freq j = -2 := (peak.freq j).symm.trans f
  obtain ⟨_,_,mu,md,k⟩ := p.mist_pair
  exact ⟨_,_,_, Side.forge mu s freq bu ne, Side.forge md s freq bd ne,
    k.mul (p.chime_ticket s b)⟩

end Setup

end OAI.NumberTheory.RankCircuits.LT.Match
