module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift.Offer
import OAI.NumberTheory.Langlands.Panel.PanelNormalize

/-!
# Absence of winning cards

End of the geometric and incidence interface; only arithmetic remains.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift

open ArithmeticGeometry.Langlands

open Real Word Incidence Incidence.Packets Packets.Smooth Panel RankMotion
open scoped Ac Classical
open _root_.NumberField

local notation "G" => AbsGal ℚ
variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable (c : Codec E K) (R : Rows G K)
variable {a b n k N : ℕ}
variable {L₀ L : GField} {l : L₀ ≤ L} {bad : Set (FinPlace ℚ)}
variable {η μ T r A B d ε : ℝ}

open _root_.Filter

def PrimeTie (bad : Set (FinPlace ℚ)) (L : GField) (g h : G) (q : FinPlace ℚ) :=
  q ∉ bad ∧ ∃ a : G, L.proj (a * q.aFrob * a⁻¹) = L.proj (h*g⁻¹)

def shore (η T : ℝ) :=
  Set.Icc (η*T - T ^ (0.7:ℝ)) (1 + η*T + T ^ (0.7:ℝ))

variable (χ : G → Fin k → K) (t : FinPlace ℚ → 𝓞 E)

structure Bridge (bad : Set (FinPlace ℚ)) (L : GField) (a n : ℕ) : Prop where
  place {g h q} : PrimeTie bad L g h q → red n (R.coeff (h*g⁻¹)) = c.red n (t q)
  spur {g h q} : PrimeTie bad L g h q →
    ∀ j, redVec a (χ h) j * (q.q: Word K a)^j.val = redVec a (χ g) j

structure Shallow (η T : ℝ) (a b n N : ℕ) (p : Nib E k) : Prop where
  room {x} : x ∈ band η T → ∀ m : Word K a,
    2*(‖p.p.write (stream c k (p.W x) m)‖+1)<N
  tiny {s} : s ∈ shore η T → |exp s * p.d| ≤ 1
  moves {s x} (q : FinPlace ℚ) :
    s ∈ shore η T → x ∈ band η T → |log q.q - s - x| ≤ exp (-(T^2)) →
    CheapWord c (c.red n (t q)) 0 (((b:ℝ)-a)*log c.base) ∧
    ∀ (m : Word K a) l,
      |stream c k (Int.fract (exp s)+exp s*p.d*p.W x) m l -
        stream c k ((q.q:ℝ)-⌊exp s⌋) m l| ≤ 1

structure Card (bad : Set (FinPlace ℚ)) (L₀ : GField)
    (η μ T r A B d ε D : ℝ) where
  a : ℕ
  b : ℕ
  n : ℕ
  N : ℕ
  mod_pos : N ≠ 0
  positive : 0 < r
  L : GField
  le : L₀ ≤ L
  level : Allowed bad D T L
  q : ℕ
  basis : Press R L₀ χ q
  bridge : Bridge c R χ t bad L a n
  ticket : Ticket c R η T a b n q (Nib.tolls c k) r A B d ε (Fin k)
    (ZMod N) (Cell (Slot E k) N)
  pen : Nib E k
  shallow : Shallow c t η T a b n N pen
  w : Walk
  budget : WalkBudget c R L₀ η T a n ε w
  offer : Offer k
  wins : Offer.Wins t pen η μ T w offer

def Absence : Prop :=
  ∀ {E K : Type} [Field E] [NumberField E] [NontriviallyNormedField K] [LocalFld K]
    [IsUltrametricDist K] (c : Codec E K) (R : Rows G K) [Nonempty R.ι]
    (k : ℕ) (A B d : ℝ),
    B < Fintype.card (R.ι ⊕ Fin k) * d →
    ∃ ε : ℝ, 0 < ε ∧ ∀ (bad : Set (FinPlace ℚ)) (L₀ : GField)
      (η μ D : ℝ), bad.Finite → 0 < η → η < 1/16 → 0 < μ →
      ∀ᶠ T in atTop, ∀ (r : ℝ) (χ : G → Fin k → K) (t : FinPlace ℚ → 𝓞 E),
        Card c R χ t bad L₀ η μ T r A B d ε D → False

/-! Derivation. -/

lemma tie {a b : Pins L} {i j q} (h : Link bad T a b i j q) :
    PrimeTie bad L (lift a i) (lift b j) q := by
  obtain ⟨g, e⟩ := h.frob
  refine ⟨h.good, g, ?_⟩
  conv_rhs => rw [map_mul, map_inv, proj_lift, proj_lift, ← e]
  group

variable {χ t c R} {D : ℝ}

private theorem near (u : Card c R χ t bad L₀ η μ T r A B d ε D)
    {C : Ac.{0}} [Abel C] [Measured C] {X : C}
    (P : Packet u.le bad η μ T X) :
    Near c R P u.b (Nib.tolls c k) χ (u.pen.pen c u.a u.n u.N) := by
  have : NeZero u.N := ⟨u.mod_pos⟩
  refine ⟨Nib.adds .., Nib.blind _ _, fun j y => ?_⟩
  let s := P.c - (P.high j).slope y
  let w := exp s
  have sh : s ∈ shore η T := by
    obtain ⟨l, r⟩ := P.center
    constructor <;> dsimp only [s] <;> linarith [abs_le.mp (P.slope_high j y)]
  refine ⟨u.pen.decode c (Int.fract w) (w*u.pen.d) ⌊w⌋
    (redVec u.a (χ (lift (P.high j).toPins y))), fun i q h => ?_⟩
  have lo := Offer.low P i
  obtain ⟨cheap, shift⟩ := u.shallow.moves q sh lo (by
    convert h.log using 2; unfold s offset; ring)
  have frac : |Int.fract w| ≤ 1 := by
    rw [abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  constructor
  · rw [pin, u.bridge.place (tie h)]
    exact cheap
  · refine Nib.near c _ frac (u.shallow.tiny sh) _ q.q _ _ (u.shallow.room lo) ?_ ?_
    · simpa using shift
    · simpa [pin] using u.bridge.spur (tie h)

theorem absence [BookAPI]
    (geo : ∀ {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
      {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
      {b B : ℝ} (A : ℝ), B < Fintype.card I * b → Barrier K I J b B A) (packet : Packets.Smooth.PacketTheorem)
    (walk : WalkTheorem) (pad : SparsePadding.{0}) : Absence := by
  intro E K _ _ _ _ _ c R _ k A B d gap
  obtain ⟨ε, pos, bad⟩ := geo (K := K) (J := R.ι) A gap
  refine ⟨ε, pos, fun S L₀ η μ D hS heta heta' hmu => ?_⟩
  filter_upwards [packet L₀ S D η μ hS heta heta' hmu] with T hu
  intro r χ t u
  have : NeZero u.N := ⟨u.mod_pos⟩
  let Ω := Total R (Fin k) (Cell (Slot E k) u.N) u.a u.n
  obtain ⟨M, ⟨P⟩⟩ := hu u.L u.le u.level (Ω × Book.Pad Ω) r u.positive
  let N : Normal Ω r := {
    M with
    panel := M.panel.left
    rate_eq := M.rate_eq }
  obtain ⟨step⟩ := Offer.step c R P u.wins (fun i j hp =>
    u.bridge.place (tie (P.link i j hp)))
  obtain ⟨far⟩ := roam (N := u.N) P u.ticket.ha u.budget walk step
  obtain ⟨test⟩ := trial (N := N) u.ticket u.basis _ (M.panel.sparse_left pad) (near u P) far
  exact bad test

end OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift
