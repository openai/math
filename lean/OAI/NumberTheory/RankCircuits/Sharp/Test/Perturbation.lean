module

public import OAI.NumberTheory.RankCircuits.Sharp.Test.Homing
public import OAI.NumberTheory.RankCircuits.Sharp.Test.Console
public import OAI.NumberTheory.RankCircuits.Sharp.Test.Purchase
public import OAI.NumberTheory.RankCircuits.Sharp.Test.Reports

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open DeskTheory Encoder Spectrum NumberField
open Flow (Test Read)

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [IsGalois ℚ K]
    {S : Scene} {T : Tripods S} {P : Setup F S} {α β : Type}

variable {ϖ : 𝓞 K} [PrismAPI] [Laws P]
    {soft : Bool} {m L : ℕ} {a g : ℝ} {b : Band}
    {d : Design K} {l : Layout L d} {table : Responses K} {A C : ℝ}

/-- Valid layouts give working perturbation gates. -/
lemma Games.works (games : Games K T P) (ι : K →+* F)
    (fuel : Crown.Fuel ϖ) (loc : Localized S ϖ)
    (hs : Scale m L a) (hA : 32 ≤ A) (hg : A ≤ g)
    (vocab : ∀ addr : Address K, A ≤ addr.t → Token.Vocabulary A m L addr (table addr))
    (valid : l.Valid ϖ soft m a b g A fuel.B C table) :
    d.Works P ι soft m L a b g C := by
  intro α N _ x msg X inj tags size
  obtain ⟨c⟩ := games x
  let input (n : N) : Lane.Input d c.G.Ω :=
    ⟨fun t => msg (c.base t) n, fun i t => X i (c.base t) n, fun i t => size i _ n⟩
  have hl := hs.pos.trans_le hs.lower
  have deg : 0 < Module.finrank ℚ K := Module.finrank_pos

  -- Play all lanes.
  obtain ⟨β,y,r,U,k,task,see⟩ := c.lanes (fun n =>
    Lane.perturb c.G fuel hs hA hg vocab valid (input n)) (by positivity)
  choose tape cube result using task
  let prev := c.base ∘ r
  let Y t n := tape n false (r t)
  let Z t n := tape n true (r t)

  have played (v) (s : Station K T y v) (n : N) :
      s.u.Chord l ϖ soft m a b g (fun t => msg (prev (s.sym t)) n)
        (fun i t => X i (prev (s.sym t)) n)
        (fun t => Y (s.sym t) n) (fun t => Z (s.sym t) n) := by
    obtain ⟨root,mem⟩ := see n v s
    exact result n _ mem

  have routed v s n := (played v s n).routed hs
  refine ⟨β,y,prev,Y,Z,k.upgrade, ?_, ?_, ?_, ?_, ?_⟩

  · intro n
    refine tag_home (T := T) (fun v => ?_)
    let s := Station.home K T y v
    exact (routed v s n).tag (fun i => (s.post k.carry).tagged (tags i n))

  · intro t n; simpa [Y,Lane.targetWidth] using cube n false (r t)
  · intro t n; simpa [Z,Lane.targetWidth] using cube n true (r t)

  · intro mode
    refine Purchase.free (T := T) ?_
    intro v s σ anchor hσ funded n
    simp only [Design.sends,Test.add_pull,Test.sum_pull,Test.exact_pull] at funded
    refine (routed v s n).paid mode hσ.le _ _ ?_ ?_
    · intro f
      exact funded (g := msg ∘ prev) (by simp) (fun a => f (a n))
    · intro i
      exact funded (g := X i ∘ prev) (Test.mem_add.mpr (.inr
        (Test.mem_sum.mpr ⟨i, Finset.mem_univ i, by simp⟩))) (fun a => a n)

  · intro z hz tie installed
    constructor
    · apply vanish_of (K := K) (T := T)
      intro v s t t' blind
      exact funext fun n => (played v (s.post hz) n).tie s.u.zero
        (fun i => (s.vanish (tie i) s.u.zero).comp (fun a => a n)) blind
    · intro gone
      apply k.e_zero loc hz
      intro v s _ dec
      have both n := (played _ (s.post hz) n).collapse dec valid (v.comp ι)
        (fun i hi => by
          obtain ⟨c,hc,t⟩ := installed i hi n
          exact ⟨c,hc,s.tagged t⟩)
        (fun i => (s.vanish (tie i) dec.hue).comp (fun a => a n))
        ((s.vanish gone dec.hue).comp (fun a => a n))
      intro t t' blind
      exact inj (Prod.ext
        (funext fun n => (both n).1 blind)
        (funext fun i => funext fun n => (both n).2 i blind))

end OAI.NumberTheory.RankCircuits.Sharp
