module

public import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Laser

/-! # Firing the coupon -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Seed

open CategoryTheory.Langlands

open Filter FieldSetup Pin Real
variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {q : l.Quake}
    {s : Bool} {t : S.clock.Color} {m : Micro} {u : ℝ}

open scoped Classical
open Rates Turntable

structure Quality (m : Micro) (δ ε : ℝ) : Prop where
  wrap : m.Wrap δ
  half : δ ≤ 1/2
  loss : δ ≤ ε/6

variable {x : Chip} {L : Lathe S.clock x m} {g δ : ℝ} {n : ℕ}
  {τ : Type} {P : τ → SeedPatch q s}
  {B : Roller L P u δ}
variable [Fintype τ] {cost score ε : ℝ}

lemma Packet.bal {Q : Gears} {I : Type} [Fintype I] {wind k : ℝ}
    (h : Packet B Q I cost wind) (hw : 0 < wind)
    (wrap : m.Wrap δ) (hk : 1/8 * (L.kick Q * wind) ≤ k) :
    B.table.coupon.Balanced I k (u * saleLeak m) (slip m u) (toll m u) δ := by
  have kp := L.kick_pos Q
  refine B.table.balanced ((by positivity : 0 < (1:ℝ)/8 * (L.kick Q * wind)).trans_le hk)
    wrap (h.small.trans ?_) h.card
  linarith [mul_le_mul_of_nonneg_left hk (show 0 ≤ m.lg by positivity)]

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {D : Vox R p C} {f : Fleet R p}

structure Kiln (f : Fleet R p) (B : Roller L P u δ) (g : ℝ) (n : ℕ) (ε cost score : ℝ)
    (D : Vox R p C) where
  quality : Quality m δ ε
  st : Stand B g n
  laser : Laser f L q s u g n δ cost score D
  wrap : Wrapping L P (f.gears S.chassis) cost 1

variable [LocalCore C] [SemTensor C] [TailTensor C] [VelocityKit.{0}]
variable {V : Vocalist R p C} [HaveKinematics]

local notation "Q" => f.gears S.chassis


lemma Kiln.ink_array (K' : Kiln f B g n ε cost score V.vox)
    (hv : V.Valid) (hr : V.vox.RankLaw)
    (loss : ∀ i, B.loss i = 0)
    {bits} (A : Crew B g n L.t V.vox x bits) (scan : bits.scan)
    (lot : (1-δ)*bits.quota m score ≤ bits.lot m score)
    {T : Tape B (L.Lots Q)} (h : Engraved K'.laser T) :
    let area := ∑ i, (P i).area
    let d := (Q).seedDensity S.clock L.t x m
    let array := Finset.univ.image T.y
    (∀ y ∈ array, ∃ i, y ∈ (P i).room u L.v) ∧
    array.card ≤ budget L.v L.a cost * (area * d) ∧
    (let paint (h : ℝ) := array.sup fun y =>
      genTail (u*L.top) (u*h) (V.vox.chip x bits ((y.site s).songs L.t m) score)
     (1-ε) * (u * (L.top-L.b)) * (bits.quota m score * d * simplexVol L.v L.a * area)
        ≤ gap (paint L.top) (paint L.b)) := by
  have := hv.scalar
  have δp := K'.quality.wrap.pos
  have δle := K'.quality.half
  have pack := K'.wrap.packet B (I := L.Lots Q) (by simpa using K'.laser.card)
  have trial := h.trial K'.st hr K'.wrap.cheap K'.quality.wrap δle
  have stakes := (A.labor T K'.st pack.card).stakes hr
  have kp := L.kick_pos Q
  have bal := pack.bal (k := (1-δ)^2*L.kick Q) zero_lt_one K'.quality.wrap (by
    rw [mul_one]
    exact mul_le_mul_of_nonneg_right (by nlinarith) kp.le)
  have ub := mul_le_mul_of_nonneg_left L.high B.hu.le
  have gap := cash_chip x (fun i => ((T.y i).site s).songs L.t m) bits scan score
    trial stakes bal ub B.table.reach
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨_,(T.mark i).room⟩
  · refine (Nat.cast_le.mpr (Finset.card_image_le.trans_eq Finset.card_univ)).trans ?_
    simpa only [mul_one] using pack.counted
  simp only [Finset.sup_image]
  apply le_trans _ gap
  have target := B.target K'.wrap.tile (by linarith) K'.quality.loss
    (bits.quota_pos m score).le lot
  have pow : (1-δ)^4 ≤ (1-δ)^3 := pow_le_pow_of_le_one (by linarith) (by linarith) (by decide)
  replace target := target.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right pow (by positivity)) (bits.lot_pos m score).le)
  simp only [Roller.volume,loss,simplexVol_of_nonpos _ le_rfl,sub_zero,
    ← Finset.sum_mul, Lathe.density] at target
  linarith only [mul_le_mul_of_nonneg_right target (sub_nonneg.mpr ub)]

lemma Kiln.ink (K' : Kiln f B g n ε cost score V.vox)
    (hv : V.Valid) (hr : V.vox.RankLaw)
    (loss : ∀ i, B.loss i = 0)
    {bits} (A : Crew B g n L.t V.vox x bits) (scan : bits.scan)
    (lot : (1-δ)*bits.quota m score ≤ bits.lot m score) :
    V.vox.Inked Q x m bits P L.t score u L.v L.a L.b L.top ε (budget L.v L.a cost) := by
  obtain ⟨T,h⟩ := K'.laser.engrave K'.st
  exact ⟨_,K'.ink_array hv hr loss A scan lot h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Seed
