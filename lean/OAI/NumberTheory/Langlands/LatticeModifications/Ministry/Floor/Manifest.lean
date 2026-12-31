module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Cargo
public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Economy
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.YearProbe
import OAI.NumberTheory.Langlands.LatticeModifications.WorthBasic

/-!
# Stencil manifests

A stencil manifest packages the era sampling test using cargo fees
before and after a unary enlargement of the western fee.
This gives sampling and entailment at every marked expenditure.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter PIT Supply Custodian
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}
variable {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}


namespace Floor
variable (Q : Floor r h e)

abbrev SamplesPose (d : Bool) (a : s.Pair → ℝ)
    (t : ℕ → Stencil s.q.Pair s.q.Pair) : Prop :=
  Worth.Detects r Q.D Q.Z a ((Q.rawBook d).demands t)

structure Manifest (d : Bool) (a : s.Pair → ℝ) (b : e.P.O.Fee)
    (t : ℕ → Stencil s.q.Pair s.q.Pair) : Prop where
  west (j) : Q.Cargo d (t j).west
  east (j) : Q.Cargo (!d) (t j).east
  off (j) : 0 ≤ (t j).off
  small : SmallFee a
  source : Q.SamplesPose d a t
  shifted : Q.SamplesPose d (a + e.toll d b) (fun j => (t j).shift (localFee e b))

variable {Q} {d : Bool} {a : s.Pair → ℝ} {b : e.P.O.Fee}
  {t : ℕ → Stencil s.q.Pair s.q.Pair}

lemma Manifest.good (m : Q.Manifest d a b t) (j) : (t j).Good :=
  ⟨(m.west j).small, (m.east j).small, m.off j⟩

namespace SamplesPose

variable [PrintingKit]

lemma entail (q : Q.Basic) (h : Q.SamplesPose d a t) (x) :
    (Q.rawBook d).Entails r Q.D.epoch x a t := by
  intro A m z j
  apply tendsto_const_nhds.congr'
  have p := (PaidPage.wild_ord z).toPlainPage
  filter_upwards [h.entails j, (PrintingKit.claims q.printing).page p] with i hi pi
  exact (hi _ pi.1).symm

lemma sample (q : Q.Basic) (h : Q.SamplesPose d a t) (x) :
    (Q.rawBook d).Samples r Q.D.epoch x t a := by
  intro A m z ε he
  have p := (PaidPage.wild_ord z).toPlainPage
  have k := PrintingKit.claims q.printing
  obtain ⟨C, b⟩ := (k.width p (Station.attained_near z.width).tendsto).norm.isBoundedUnder_le
  obtain ⟨s, u⟩ := h.samples C he
  refine ⟨s, ?_⟩
  filter_upwards [u, k.page p, eventually_map.mp b] with i hi pi ci
  exact hi _ pi.1 ci

end SamplesPose

namespace Vetted

variable {allows : Province l → Prop}

lemma small_coupon (v : Q.Vetted allows) {j : ℝ} (hj : 0 < j) {f}
    (hf : e.O.Valid f) :
    ∀ᶠ nj in (atTop : Filter ℕ) ×ˢ 𝓝 j, ∀ a,
      SmallFee (e.coupon nj.1 a nj.2 f) := by
  have k := v.paid.eagle
  filter_upwards [k.coupon_nonneg hj hf.mem, tendsto_snd.eventually (lt_mem_nhds hj)]
    with nj nn hj a
  obtain ⟨c, c0, b⟩ := k.coupon_bounded hj.le hf.mem nj.1
  exact ⟨nn a, c, c0, b a⟩

lemma manifest_coupon (v : Q.Vetted allows) (w : Worth.Detector r Q.D e Q.Z allows)
    {j : ℝ} (hj : 0 < j) {f} (hf : e.O.Valid f) (d) (hb : e.P.O.Valid b) :
    ∀ᶠ nj in (atTop : Filter ℕ) ×ˢ 𝓝 j, ∀ a,
      ∃ t, Q.Manifest d (e.coupon nj.1 a nj.2 f) b t := by
  filter_upwards [v.small_coupon hj hf, w hj f hf d b hb] with nj s u a
  obtain ⟨t, x, y, z⟩ := u a
  exact ⟨t, fun j => v.cargo_of_salty d (x j).1, fun j => v.cargo_of_salty _ (x j).2.1,
    fun j => (x j).2.2, s a, y, z⟩


open Epic.Crate

private lemma samples_single
    (h : ∀ j x, (Q.rawBook d).demands t j x = a x) :
    Q.SamplesPose d a t where
  entails j := .of_forall fun _ _ _ => by
    rw [funext (h j), sup_idem]
    exact sub_self _
  samples _ _ he := ⟨{0}, .of_forall fun _ _ _ _ => by
    have g : a ≤ maxFee {0} ((Q.rawBook d).demands t) := fun x =>
      (le_maxFee_apply ..).mpr (.inr ⟨0, by simp, (h 0 x).ge⟩)
    dsimp only
    rw [sup_eq_left.mpr g]
    simpa only [Register.gain, sub_self] using he.le⟩

lemma manifest_pair (v : Q.Vetted allows) (d) {f g}
    (hf : e.P.O.Valid f) (hg : e.P.O.Valid g) (hb : e.P.O.Valid b) :
    ∃ t, Q.Manifest d (e.toll d f + e.toll (!d) g) b t := by
  have sf : SmallFee (e.toll d f) :=
    (v.cargo d hf).small.comp (fstSlot s d)
  have sg : SmallFee (e.toll (!d) g) :=
    (v.cargo (!d) hg).small.comp (fstSlot s (!d))
  have sb : SmallFee (e.toll d b) :=
    (v.cargo d hb).small.comp (fstSlot s d)
  refine ⟨fun _ => ⟨localFee e f, localFee e g, 0⟩, fun _ => v.cargo d hf,
    fun _ => v.cargo (!d) hg, fun _ => le_rfl, sf.add sg, ?_, ?_⟩
  · refine samples_single (fun _ x => ?_)
    change max 0 ((e.toll d f + e.toll (!d) g) x - 0) = _
    rw [sub_zero]
    exact max_eq_right ((sf.add sg).nonneg x)
  · refine samples_single (fun _ x => ?_)
    change max 0 ((e.toll d f + e.toll d b + e.toll (!d) g) x - 0) = _
    rw [add_right_comm, sub_zero]
    exact max_eq_right (((sf.add sg).add sb).nonneg x)

lemma manifest_toll (v : Q.Vetted allows) (d) {f}
    (hf : e.P.O.Valid f) (hb : e.P.O.Valid b) :
    ∃ t, Q.Manifest d (e.toll d f) b t := by
  simpa only [show e.toll (!d) 0 = 0 from rfl, add_zero] using v.manifest_pair d hf .zero hb

end Vetted
end Floor
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
