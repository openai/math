module

public import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Kiln
public import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Port.Layout

/-! # Carrying extra factors and passive scanners along the coupon stencil -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Seed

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
variable [SemTensor C]

local notation "Q" => f.gears S.chassis
local notation "μ" => w.m w.lead

/-- Resources for one station, shielding coupons against other tiles and
overpaying their price differential. -/
structure Glider (f : Fleet R p) (B : Roller L P u δ) (g : ℝ) (n : ℕ)
    (ε cost τfee : ℝ) (D : Vox R p C) (W : Reserve) where
  wide : A
  fast : w.m wide = μ
  side : w.side wide = s
  tight : (r.x wide).radius = none
  primary : w.side w.lead = s
  color : w.color w.lead = L.t
  kiln : Kiln f B g n ε cost (w.score w.lead) D
  table : w.Table D (f.gears S.chassis) n δ τfee
  crew : Crew B g n (w.color wide) D (r.x wide) (W.bits wide)
  wrap : Wrapping L P (f.gears S.chassis) (cost * τfee) (w.wind (f.gears S.chassis))
  lot : (1-δ)*r.quota W A w.i ≤ r.lot W A w.i
  rank (a : A) (x) : r.Allows A n w.i x →
    rk (w.cashHands D W a x) = w.salary W a

variable {W : Reserve}
namespace Glider
variable (H : Glider f B g n ε cost τfee D W)

abbrev Packs := L.Lots Q × H.table.Entries
abbrev Row := B.Group × H.Packs

lemma packet : Packet B Q H.Packs (cost * τfee) (w.wind Q) := by
  apply H.wrap.packet
  rw [Fintype.card_prod,Nat.cast_mul,mul_mul_mul_comm cost τfee]
  exact mul_le_mul H.kiln.laser.card H.table.card (by positivity)
    (mul_nonneg H.kiln.wrap.cheap.pos.le (L.kick_pos Q).le)


def lead := (H.kiln.laser.engrave H.kiln.st).choose

lemma engraved : Engraved H.kiln.laser H.lead :=
  (H.kiln.laser.engrave H.kiln.st).choose_spec

abbrev send := H.table.send H.lead.y

abbrev key (i : H.Row) := (i.1,i.2.1)
abbrev slot (i : H.Row) := i.1.1.1
abbrev z (i : H.Row) := H.lead.z (H.key i)
abbrev move (i : H.Row) := (H.send i).offset H.wide

lemma tier i : (H.lead.y i).Tier n := (H.lead.mark i).tier H.kiln.st

lemma pair i : (H.send i).pair w.z = H.lead.y (H.key i) := rfl

lemma allows i : r.Allows A n w.i (H.send i) :=
  H.table.allows H.kiln.st.ok _ (H.tier (H.key i))

lemma room i : (H.send i).pair w.z ∈ (P (H.slot i)).room u L.v :=
  (H.lead.mark (H.key i)).room

lemma mem i : H.lead.h (H.key i) * H.move i ∈ field S μ := by
  have le : (r.x H.wide).side (w.m H.wide) ≤ (μ).coldSide := by
    rw [H.fast]
    exact H.kiln.st.trim.badge _ H.tight
  have e : (r.x H.wide).style = none := by unfold Chip.style; rw [H.tight]; rfl
  have ha := (H.allows i).2 _ H.wide.property
  rw [e] at ha
  refine H.kiln.st.trim.room (Set.mul_mem_mul ?_
    (S.chart.cube_mono le ha))
  rw [H.engraved.addr]
  exact H.kiln.laser.list.mem _

def tape := H.lead.extend H.move H.mem

abbrev labor := H.crew.labor H.tape H.kiln.st H.packet.card

lemma stamp {e} (he : (μ).Wrap e) i :
    (P (H.slot i)).Stamp u L.v e ((H.send i).pair w.z) (H.z i) (H.tape.d i) :=
  H.lead.stamp (H.key i) he

lemma drag (i j : H.Row) (e : i.1.1 = j.1.1) :
    H.slot j = H.slot i ∧ (H.z i)⁻¹ * H.z j ∈ S.chart.cube (μ).paintSide :=
  ⟨congrArg Sigma.fst e.symm,
    (H.lead.mark _).drag (H.lead.mark _) H.kiln.st.trim e⟩

lemma bills (i : H.Row) {ℓ a e}
    (hb : Billed (u*L.top)
      (fun j => D.hands (r.x H.wide) (W.bits H.wide)
        (((H.tape.y j).site s).songs (w.color H.wide) μ))
      ((W.bits H.wide).wages μ) i ℓ a e) :
    Billed (u*L.top) (fun j => w.cashHands D W H.wide (H.send j))
      (w.salary W H.wide) i ℓ a e := by
  unfold Port.cashHands Port.salary
  have joints j : r.joints A w.i (H.send j) H.wide =
      ((H.tape.y j).site s).songs (w.color H.wide) (w.m H.wide) := by
    unfold send Port.Table.send
    rw [w.joints,H.side]
    rfl
  simp only [joints]
  unfold Port.handsLab
  rw [H.fast]
  exact hb

lemma ink [LocalCore C] {X : C} {extra : r.poses A w.i → Sb X} (he : 0 < ear) {e} (he' : (μ).Wrap e)
    (paint : r.Paint w.z P μ L.v u L.a L.top e B.loss extra ear)
    (i : H.Row) :
    ∃ g ∈ Set.Icc 0 (B.table.k i.1),
      Charge (u*L.top) (extra ∘ H.send) ear i (H.labor.rent i g)
        (H.labor.high i g) ((μ).coldTol u) := by
  obtain ⟨g,hg,h⟩ := paint H.packet.card H.send H.slot H.z H.tape.d (fun j => (H.allows j).2)
    (H.stamp he') i _ (B.table.mem i.1) (B.table.low i.1)
  refine ⟨g,hg,(charge he.le (mul_pos B.hu (exp_pos _)).le
    (H.labor.high_nn i hg.1) (by simp [Labor.high]) h).mono ?_ le_rfl le_rfl⟩
  intro j
  rw [Pi.sup_apply, Labor.rent]
  split
  · rename_i eq
    rw [ite_eq_left (H.drag i j eq)]
    exact le_sup_left
  · exact le_sup_right

end Glider
end OAI.NumberTheory.Langlands.LatticeModifications.Seed
