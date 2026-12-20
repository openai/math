module

public import OAI.NumberTheory.RankCircuits.Sharp.Test.Seeding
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

/-- Seed gate, given consoles and local decoding. -/
lemma Games.seed (games : Games K T P) (ι : K →+* F)
    (fuel : Crown.Fuel ϖ) {D : ℝ} (hD : fuel.B ≤ D) (loc : Localized S ϖ) :
    SeedGate P ι D := by
  intro m L a hs b c fb fc ε hε h1 lo hi α N _ x X R inj tags w _ cx cr
  obtain ⟨g⟩ := games x
  let input (S : α → N → Fin L → 𝓞 K) (n : N) (i : Fin L) :=
    fun t => S (g.base t) n i
  have hl := hs.pos.trans_le hs.lower

  -- Play all lanes.
  obtain ⟨β,y,r,U,k,task,see⟩ := g.lanes (fun n : N =>
    fuel.seed g.G hs hε h1 hD (x := input X n) (p := input R n)
      (fun _ _ => cx _ _ _) (fun _ _ => cr _ _ _)) (mul_pos (by positivity) hε)
  choose tape cube result using task
  let prev := g.base ∘ r
  let Y t n := tape n (r t)

  have played (v) (s : Station K T y v) (n : N) :
      s.u.Seeded ϖ m ε (fun i t => X (prev (s.sym t)) n i)
        (fun i t => R (prev (s.sym t)) n i) (fun t => Y (s.sym t) n) := by
    obtain ⟨root,mem⟩ := see n v s
    exact result n _ mem

  have routed v s n := (played v s n).routed hs fb fc hε h1 lo hi
  refine ⟨β,y,prev,Y,k.upgrade, ?_, fun t n => cube n (r t), ?_, ?_⟩

  · intro n
    refine tag_home (T := T) (fun v => ?_)
    let s := Station.home K T y v
    exact (routed v s n).tag (fun i => (s.post k.carry).tagged (tags n i))

  · refine Purchase.free (T := T) ?_
    intro v s σ anchor hσ funded n
    refine (routed v s n).paid rfl hσ.le _ _ ?_ ?_
    · intro i
      exact funded (g := R ∘ prev) (by simp) (fun a => a n i)
    · intro i
      exact funded (g := X ∘ prev) (by simp) (fun a => a n i)

  · intro z hz tie gone
    apply k.e_zero loc hz
    intro v s _ dec
    have both n := (played _ (s.post hz) n).collapse dec
      (fun i => (s.vanish tie dec.hue).comp (fun a => a n i))
      ((s.vanish gone dec.hue).comp (fun a => a n))
    intro t t' blind
    exact inj (Prod.ext
      (funext fun n => funext fun i => (both n i).2 blind)
      (funext fun n => funext fun i => (both n i).1 blind))

end OAI.NumberTheory.RankCircuits.Sharp
