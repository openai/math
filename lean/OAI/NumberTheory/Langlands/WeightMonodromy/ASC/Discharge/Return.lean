module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Flag
public import OAI.NumberTheory.Langlands.Degree.LovaszDefs
public import OAI.NumberTheory.Langlands.ScoreRealize
public import OAI.NumberTheory.Langlands.ScoreSpace

/-!
# A return inequality using passive compensation

Interface for ASC.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Discharge

open GaloisReciprocity

variable {S : Static} {X : Screen S} {I : Type} [Fintype I] {Y : I → Screen S}
  {A B : Alphabet}

/-- Grading safeguard: no positive gain in degree above any passive crisp
part. Only imposed along the specified dry port. -/
def Safe (D : Degree (X.Cut A)) (p : Port B A) : Prop :=
  ∀ (d : S.Cut B) (x : X.Cut A), X.st (S.push p d) ≤ x →
    D x ≤ D (X.st (S.push p d))

/-- The beams have the correct marginal on this screen. -/
def ExactRanks (b : ∀ i, Beam X (Y i)) (A : Alphabet) : Prop :=
  ∀ i (x : X.Cut A), rk ((b i).cut x) = rk x

/-- Pay for all beam gains, at unit rate t. -/
def Pays (D : Degree (X.Cut A)) (b : ∀ i, Beam X (Y i)) (t : ℝ) : Prop :=
  ∀ x y : X.Cut A,
    D x + D y + ↑(t * ∑ i, (b i).gain x y : ℝ) ≤ D (x ⊔ y) + D (x ⊓ y)

/-- For a proposed payoff (target G and measurements F), a quote
on U from building it up additively, paying a fee at every leaf. -/
inductive Quote (D : Degree (X.Cut A)) (b : ∀ i, Beam X (Y i)) (rate : ℝ)
    (G : X.Flag A) (F : ∀ i, (Y i).Flag A) : X.Flag A → ℝ → Prop
  | single {U : X.Flag A} {M fee v : ℝ}
      (hb : U.InRange (-M) M)
      (ht : ↑(-fee : ℝ) ≤ D.lovasz U + ↑(M * D.total : ℝ))
      (hv : v ≤ U.pair G + (∑ i, ((b i).flag U).pair (F i)) - rate * fee) :
      Quote D b rate G F U v
  | add {U V : X.Flag A} {v w : ℝ} :
      Quote D b rate G F U v → Quote D b rate G F V w →
      Quote D b rate G F (U+V) (v+w)

/-- Witness of passive compatibility and sum. -/
def Joint (Z : I → S.Flag B) (W : S.Flag B) : Prop :=
  ∃ (E : Grid (I → ℝ) (S.Cut B)) (a : I → (I → ℝ) → ℝ) (M : ℝ),
    (∀ i, E.Realizes (Z i) (a i)) ∧ E.Realizes W (fun ω => ∑ i, a i ω) ∧
    ∀ i ω, |a i ω| ≤ M

/-- Station measurement modified into passive form: static dry flag plus
a ramp. -/
def Local {Y : Screen S} (b : Beam X Y) (p : Port B A)
    (Z : S.Flag B) (T : Y.Flag A) : Prop :=
  ∃ (p₀ : Port finiteKit.unit A) (H : Y.Flag finiteKit.unit),
    T = Y.play (S.run p Z) + Y.run p₀ H ∧
    ∀ x : X.Cut A, (Y.run p₀ H).pair (Score.ind (b.cut x)) = 0

/-- Generic return theorem.
For any quote, if the station measurements can be turned passive
and their total then opposes the target, the quote cannot be positive.
Slack equals observed loss in payoff in turning passive (no matter
how that is achieved), plus product of lengths if opposition isn't exact.
-/
def API : Prop :=
  ∀ {S : Static} {X : Screen S} {I : Type} [Fintype I] {Y : I → Screen S}
    {A B : Alphabet}
    {D : Degree (X.Cut A)} {p : Port B A} {b : ∀ i, Beam X (Y i)}
    {t R : ℝ},
    0 < t → 0 < R → Safe D p → ExactRanks b A → Pays D b t →
    ∀ {G : X.Flag A} {F T : ∀ i, (Y i).Flag A} {Z : I → S.Flag B} {W : S.Flag B},
    (∀ i, (F i).InRange (-R) R) →
    (∀ i, (T i).InRange (-R) R) →
    Joint Z W →
    (∀ i, Local (b i) p (Z i) (T i)) →
    ∀ {U v}, Quote D b (2*R/t) G F U v →
      v ≤ dist U 0 * dist (G + X.play (S.run p W)) 0 +
        ∑ i, (((b i).flag U).pair (F i) - ((b i).flag U).pair (T i))

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Discharge
