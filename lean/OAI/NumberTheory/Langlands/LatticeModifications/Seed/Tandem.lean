module

public import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Glider

/-! # Painted coupon -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Seed

open CategoryTheory.Langlands

open Filter FieldSetup Pin Real
variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {q : l.Quake}
    {s : Bool} {t : S.clock.Color} {m : Micro} {u : ℝ}

open scoped Classical
open Turntable Rates

variable {ι : Type*} {y : ℕ → S.QuakeShape}
  {U : UFrame ι} {r : Station ι l y} {A : Badges} {w : Port r A}
  {n : ℕ} {g δ ε cost τfee ear : ℝ}
  {L : Lathe S.clock (r.x w.lead) (w.m w.lead)}
  {τ : Type} [Fintype τ] {P : τ → SeedPatch w.q s}
  {B : Roller L P u δ}

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {D : Vox R p C} {f : Fleet R p}
variable [LocalCore C] [SemTensor C] [TailTensor C]

local notation "Q" => f.gears S.chassis
local notation "μ" => w.m w.lead

variable [VelocityKit.{0}] [HaveKinematics]
  {W : Reserve} {V : Vocalist R p C}

lemma Glider.painted (H : Glider f B g n ε cost τfee V.vox W)
    (hv : V.Valid) (hr : V.vox.RankLaw)
    {X : C} {extra : r.poses A w.i → Sb X} (he : 0 < ear) {e} (he' : (μ).Wrap e)
    (paint : r.Paint w.z P μ L.v u L.a L.top e B.loss extra ear)
    {b} (hb : budget L.v L.a (cost * τfee) * (∑ i, (P i).area) ≤ b) :
    r.Painted V.vox Q W w.z P L.v u L.a L.b L.top ε b B.loss extra ear := by
  have := hv.scalar
  have den := w.unit_sigma Q W
  unfold Port.spark at den
  rw [H.color] at den
  change _ = _ * (L.density Q * w.wind Q) at den
  unfold Station.Painted
  rw [den]
  have wp := w.wind_pos Q
  have qp := w.quota_pos W
  refine ⟨Finset.univ.image H.send,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨(H.allows i).2,_,H.room i⟩
  · apply le_trans (mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (Finset.card_image_le.trans_eq Finset.card_univ)).trans
        H.packet.counted) qp.le)
    linarith only [mul_le_mul_of_nonneg_right hb
      (mul_nonneg qp.le (mul_nonneg (L.density_pos Q).le wp.le))]
  simp only [Finset.sup_image]
  have wrap := H.kiln.quality.wrap
  have half := H.kiln.quality.half
  have dle : δ ≤ 1 := by linarith
  have ht := mul_pos B.hu L.bound.pos
  have lo := mul_le_mul_of_nonneg_left L.high B.hu.le
  let k := (1-δ)^2 * L.kick Q
  have bound : 1/8 * (L.kick Q * w.wind Q) ≤ (1-δ)*w.wind Q*k := by
    have p : (1/2:ℝ)^3 ≤ (1-δ)^3 := pow_le_pow_left₀ (by norm_num) (by linarith) _
    unfold k
    linarith only [mul_le_mul_of_nonneg_right p
      (mul_nonneg (L.kick_pos Q).le wp.le)]
  have bal := H.packet.bal wp wrap bound
  have trial : B.table.coupon.Trial
      (fun i => genRed (u*L.top) (w.solo V.vox (H.lead.y i)))
      (w.tail w.lead) k (u * saleLeak μ) := by
    unfold Port.solo
    rw [H.primary,H.color]
    exact H.engraved.trial H.kiln.st hr H.kiln.wrap.cheap wrap half
  refine le_trans ?_ (H.table.cash_port hv hr dle ht W H.wide
    H.lead.y H.tier trial (extra ∘ H.send) he.le (slip_pos _ B.hu).le (toll_pos _ B.hu).le
    (fun a _ i => H.rank a _ (H.allows i)) ?_ bal lo B.table.reach)
  · have target := B.target H.wrap.tile dle H.kiln.quality.loss qp.le H.lot
    unfold Roller.volume at target
    unfold k
    linarith only [mul_le_mul_of_nonneg_right target
      (mul_nonneg (sub_nonneg.mpr lo) (mul_nonneg he.le wp.le))]
  · intro i
    obtain ⟨_,hg,hx⟩ := H.ink he he' paint i
    obtain ⟨_,_,_,_,_,_,c,hb,ok⟩ := H.labor.split hr i hg hx
    exact ⟨_,_,_,_,_,_,c,H.bills i hb,ok⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Seed
