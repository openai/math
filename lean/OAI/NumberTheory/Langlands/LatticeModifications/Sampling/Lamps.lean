module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Soundness
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Cast
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Stock

/-! # Prepared lamps -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level] {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {s₀ : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {P : Y.Spar}
    {d : ℕ} {H : Hasse s₀ d} {B : Set (Face H)} {N : Cone d}
    {ct : Y.Activation r C}
    {X : Type} [MulAction R.JAll X] {W : World C σ X}
    {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}
open Shape MulOpposite Filter _root_.Topology
open scoped Ultra

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
         [Good (pt R.k)] [ChartChow R.k]

variable {K : Registry H r}

structure Lamps (K : Registry H r) (P : Y.Spar) (Z : Set (Y.space F.ring)) (ξ : ℝ) where
  bank : Set (Face H)
  cone : Cone d
  desk : Desk P Z bank cone
  axles : Axled bank
  pulsed : Pulsed bank
  c : (i : K.ribbon.I) → Foil (K.lamp i) F
  lit (i) : (c i).Lit P Z
  shines (i) : (c i).Shines
  inBank (i) : (K.lamp i).face ∈ bank
  Ω : Set (Vec d ℝ)
  op : IsOpen Ω
  ne : Ω.Nonempty
  shell (i) : (c i).deck.Ω = Ω
  level w : w ∈ Ω → cone.Level d w
  shallow w : w ∈ Ω → ∃ s : ℝ, 0 ≤ s ∧ (∀ i, w i ≤ s) ∧ H.q * s ≤ ξ / 2

namespace Lamps
variable {ξ ε : ℝ} (L : Lamps K P Z ξ)

def stock : Stock D.plaques K.ribbon.I F.K d where
  plaque := K.ticket
  S i := (L.c i).deck
  p i := (K.lamp i).relay.q
  q := H.q

lemma cost (wt) : L.stock.cost wt = K.integral wt := by
  rw [Ledger.integral,Finset.mul_sum,Stock.cost]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [stock]
  rw [K.fee,Lantern.credit,(L.shines i).budget,div_pow]
  ring

/-- Casts index the seats. -/
structure Show (W : World C σ X) (cr : Y.Crest ct) (b : ℝ) where
  world : W.Valid
  compat : W.Compatible ct P
  correct : cr.Correct P
  cast : ∀ i, Cast (L.c i) W ct b

namespace Show

variable {L} {cr : Y.Crest ct} {b e : ℝ} (A : L.Show W cr b)

abbrev seat (i) := (A.cast i).seat

def Consonant (w : Vec d ℝ) (e : ℝ) (T : K.ribbon.I → Stock.Detect F.K d) : Prop :=
  ∀ i x y, (L.c i).deck.At w x → (L.c i).deck.At w y →
    (T i).Close x y → W.near e (A.seat i x) (A.seat i y)

end Show
end Lamps
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
