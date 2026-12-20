module

public import OAI.NumberTheory.RankCircuits.Sharp.Test.Routing
public import OAI.NumberTheory.RankCircuits.Sharp.Test.Frozen
public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Perturb

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open NumberField Encoder Real Spectrum

namespace Radio

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {S : Scene} {p : Nat.Primes} {α : Type} [Finite α]
  (u : Radio K S p α)

variable {ϖ : 𝓞 K} {soft : Bool} {m L : ℕ} {a g : ℝ} {b : Band}
    {d : Design K} {l : Layout L d}

/-- Per lane, abstract postcondition of the perturbation gate
localized at one radio. -/
def Chord (l : Layout L d) (ϖ : 𝓞 K) (soft : Bool) (m : ℕ)
    (a : ℝ) (b : Band) (g : ℝ)
    (msg : α → d.M) (x : d.I → α → 𝓞 K) (y z : α → 𝓞 K) :=
  Lane.Upshot l ϖ soft m a b g
    (fun v => u.hear (v ∘ msg)) (fun i => u.hear (x i)) (u.hear y) (u.hear z)

variable {u} {msg : α → d.M} {x : d.I → α → 𝓞 K} {y z : α → 𝓞 K}

lemma Chord.routed
    (h : u.Chord l ϖ soft m a b g msg x y z)
    (hs : Scale m L a) :
    u.Routed soft m L a b b (exp (-g))
      (fun v : d.M → 𝓞 K => v ∘ msg) d.band x y :=
  ⟨hs,(exp_pos _).le,fun _ o base sensor =>
    Lane.Upshot.track h o ⟨base,fun _ supply s near =>
      (Routed.routing (hs.pos.trans_le hs.lower) o.pos s.pos near supply).elim
        (sensor _ s)⟩⟩

lemma Chord.tie
    (h : u.Chord l ϖ soft m a b g msg x y z)
    (c : u.R.Hue) (tie : ∀ i, u.Frozen c (x i - d.goal i ∘ msg)) :
    u.Frozen c (y-z) :=
  (u.like ..).mp (Lane.Upshot.specialize h c (fun i => (u.like ..).mpr (tie i)))

variable {u : Radio K S two α} {r : ℕ}

/-- Decode sum of pure prefix and booster. -/
lemma Decoder.resolve (dec : u.Decoder ϖ r)
    (k : ℕ) (f : Fin L → α → 𝓞 K) (boost : α → 𝓞 K)
    (lift : ∀ j a b, (2:𝓞 K)^k ∣ f j a - f j b → f j a = f j b)
    (z : Fin L → u.R.A)
    (pure : ∀ j, Crown.Pure L (u.hear (f j)) (z j))
    (quiet : dec.hue.ink.On ((∑ j, (ϖ:K)^j.val • z j) + (2^(k*L):K) • u.hear boost)) :
    (∀ j, u.Frozen dec.hue (f j)) ∧ u.Frozen dec.hue boost := by
  let g := ∑ j, (ϖ:K)^j.val • z j
  let t := (2^(k*L):K) • u.hear boost
  have lg : dec.layers.Level 0 g :=
    Stage.Layers.Level.sum (fun j _ =>
      (dec.decoding.power j.val ((pure j).level _ _ (dec.level_zero _))).lower (Nat.zero_le _))
  have lt : dec.layers.Level (L*(k*r)) t := by
    rw [← mul_assoc,mul_comm L k]
    exact dec.level_two_pow (k*L) boost

  have paid : dec.layers.Level (L*(k*r)) g :=
    dec.decoding.transfer (Stage.Port.On.neg lt) lg (by
      rw [Stage.Hue.Like,sub_neg_eq_add]; exact quiet)
  have hf j : u.Frozen dec.hue (f j) :=
    (dec.frozen_quiet _).mpr (dec.quiet_of_digit k _
      (dec.decoding.recover pure (fun _ => dec.level_zero _) paid j) (lift j))
  have hg : dec.hue.ink.On g :=
    Stage.Port.On.sum (fun j _ =>
      ((pure j).quiet _ ((u.frozen_oa ..).mp (hf j))).smul dec.hue.ideal.scalar _)
  change dec.hue.ink.On (g+t) at quiet
  have ht : dec.hue.ink.On t := by simpa using quiet.sub hg
  refine ⟨hf,(u.frozen_oa ..).mpr ?_⟩
  have hb := ht.smul dec.hue.ideal.scalar ((2:K)^(k*L))⁻¹
  dsimp only [t] at hb
  rwa [inv_smul_smul₀ (pow_ne_zero _ (by norm_num : (2:K) ≠ 0))] at hb

/-- Tag band contains a strictly smaller band still spanning
more than one octave. -/
lemma octave (c : Band) (h : 2*c.a < c.b) :
    ∃ k : Band, k.Inside c ∧ 2*k.a < k.b := by
  obtain ⟨d,lo,hi⟩ := exists_between h
  obtain ⟨e,he,he'⟩ := exists_between (show c.a < d/2 by cash)
  have pos := c.pos.trans he
  exact ⟨⟨e,d,pos,by cash⟩,⟨he,hi⟩,show 2*e<d by cash⟩

variable [PrismAPI] {A B C : ℝ} {table : Responses K}

/-- Installed pad sensors force center comparisons too, enabling
recovery of the message and sensors. -/
lemma Chord.collapse (dec : u.Decoder ϖ r)
    (h : u.Chord l ϖ soft m a b g msg x y z)
    (valid : l.Valid ϖ soft m a b g A B C table)
    (v : FinEmb K two)
    (installed : ∀ i ∈ d.pad, ∃ c : Band, 2*c.a < c.b ∧
      u.Tagged v c 1 (d.goal i ∘ msg))
    (tie : ∀ i, u.Frozen dec.hue (x i - d.goal i ∘ msg))
    (gone : u.Frozen dec.hue z) :
    u.Frozen dec.hue msg ∧ ∀ i, u.Frozen dec.hue (x i) := by
  have pad (i) : u.Frozen dec.hue ((d.goal - d.center) i ∘ msg) := by
    by_cases hi : i ∈ d.pad
    · obtain ⟨c,big,hc⟩ := installed i hi
      obtain ⟨j,hj,big⟩ := octave c big
      rw [dec.frozen_quiet]
      refine dec.pad (d.center i ∘ msg) _ (fun s => valid.divisible i hi (msg s))
        (fun s => (valid.gap i (msg s)).imp_right And.right) v j big ?_
      rw [show d.center i ∘ msg + (d.goal - d.center) i ∘ msg = d.goal i ∘ msg by ext; simp]
      exact fun F => (u.tagged_iff ..).mp hc F j hj

    · have e s := (valid.gap i s).resolve_right (fun hh => hi hh.1)
      exact fun _ _ _ => (e _).trans (e _).symm

  have cmp i : dec.hue.Like (u.hear (x i)) (u.hear (d.center i ∘ msg)) :=
    ((u.like ..).mpr (tie i)).trans ((u.like ..).mpr (pad i))
  have hy : dec.hue.ink.On (u.hear y) :=
    ((u.like ..).mpr (h.tie dec.hue tie)).ink ((u.frozen_oa ..).mp gone)

  obtain ⟨front,pure,agreement⟩ := Lane.Upshot.decode h dec.hue cmp
  obtain ⟨hp,hb⟩ := dec.resolve l.k (fun j => l.p j ∘ msg) (l.r ∘ msg)
    (fun j s t => valid.lift j (msg s) (msg t)) front pure (agreement.symm.ink hy)

  have hm : u.Frozen dec.hue msg := fun _ _ blind =>
    valid.injective (Prod.ext (hb blind)
      (Prod.ext (funext (fun j => hp j blind)) (funext (fun i => pad i blind))))
  exact ⟨hm,fun i s t blind => by simpa [hm blind] using tie i blind⟩

end Radio

end OAI.NumberTheory.RankCircuits.Sharp
