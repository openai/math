module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cambist.Pocket
public import OAI.NumberTheory.Langlands.LatticeModifications.Throne
public import OAI.NumberTheory.Langlands.LatticeModifications.BrocadeInvoice

/-!
# A yaw ray at an appointment bank
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cambist

open Set

open AG Supply Wall

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p}

section
variable {g : Rise l Unit} {κ : ℝ}

lemma region_add {x x' y y'} (h : g.Region κ x y) (h' : g.Region κ x' y') :
    g.Region κ (x+x') (y+y') := by
  refine ⟨h.1.add h'.1, add_nonneg h.2.1 h'.2.1, ?_⟩
  rw [map_add, add_div, add_smul, add_sub_add_comm]
  exact h.2.2.partialWidth.add_full h'.2.2

lemma region_smul {x y} (h : g.Region κ x y) {c : ℝ} (hc : 0 < c) :
    g.Region κ (c • x) (c * y) := by
  refine ⟨h.1.smul hc, ?_⟩
  rw [map_smul]
  exact h.2.smul hc

lemma region_sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {x : ι → S.clock.Pigment → ℝ} {y : ι → ℝ} (h : ∀ i ∈ s, g.Region κ (x i) (y i)) :
    g.Region κ (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using h i (by simp)
  | cons i s _ _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact region_add (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

/-- Every color in range backs the aperture. -/
def Spectrum (g : Rise l Unit) (κ : ℝ) (s : Schedule S.clock)
    (F : Face) (A : ℚ) : Prop :=
  ∀ c : F, g.Region κ (S.clock.ink (s.side c) (s.color c)) A

lemma Spectrum.region {s F A} (h : Spectrum g κ s F A) (hk : 0 < κ)
    {w : F → ℝ} (hw : 0 < w) {z : ℝ} (hz : 0 ≤ z)
    (hcap : z ≤ A * ∑ c, w c) :
    g.Region κ (s.paint F w) z := by
  have k : g.Region κ (s.paint F w) (A * ∑ c, w c) := by
    let t := Finset.univ.filter fun c => w c ≠ 0
    have ht : t.Nonempty := by
      obtain ⟨-,c,hc⟩ := Pi.lt_def.mp hw
      exact ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc.ne'⟩⟩
    have he (c) (_ : c ∈ Finset.univ) (hc : c ∉ t) : w c = 0 := by
      simpa [t] using hc
    change g.Region κ (∑ c, w c • S.clock.ink (s.side c) (s.color c)) _
    rw [mul_comm, Finset.sum_mul, ← Finset.sum_subset (Finset.subset_univ t),
      ← Finset.sum_subset (Finset.subset_univ t) (f := fun c => w c * A)]
    · exact region_sum ht (fun c hc =>
        region_smul (h c) (lt_of_le_of_ne (hw.le c) (Finset.mem_filter.mp hc).2.symm))
    · exact fun c hc hn => by rw [he c hc hn, zero_mul]
    · exact fun c hc hn => by rw [he c hc hn, zero_smul]
  exact ⟨k.1, k.2.of_le hk hz hcap⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma Spectrum.live {s F A} (h : Spectrum g κ s F A) (hk : 0 < κ)
    (hF : Nonempty F) {x z} (hz : XP.Live F A x z) :
    g.Region κ (s.paint F (pack F x)) z := by
  refine h.region hk (pack_pos hF hz.white) (Rat.cast_nonneg.mpr hz.nonneg) ?_
  simp only [pack_apply]
  have e : ∑ c : F, (x c : ℝ) = ∑ c ∈ F, (x c : ℝ) :=
    Finset.sum_attach F (fun c => (x c : ℝ))
  rw [e]
  exact_mod_cast hz.le

end

/-- Unary bank: diadem, crown and palette. -/
structure Bank (l : S.Scope p) where
  rise : Rise l Unit
  stamps : rise.Tags
  D : Diadem rise
  k : Crown D
  sched : Schedule S.clock

namespace Bank
variable (H : Bank l)

abbrev q := H.rise.solo H.stamps
abbrev table := H.k.table H.stamps

abbrev stage (F : Face) := H.table.plain F (H.sched.paint F)
abbrev counter (F : Face) := (H.stage F).book.q
abbrev price (F : Face) := (H.stage F).price

end Bank

variable {H : Bank l} {F : Face}

/-- A booth producing one coupon, at varying depths. -/
structure Mint (H : Bank l) where
  m : Brocade (H.rise.shape H.rise.base)
  stamp : m.Seal H.D.A.D
  U : Set H.D.A.D.Stone

structure Mint.Backed (v : Mint H) (F : Face) (A : ℚ) : Prop where
  coin : H.D.A.D.Coin v.U
  trade (n : ℕ+) : v.m.Trade H.D.A v.stamp n
  spectrum : Spectrum H.rise v.m.aperture H.sched F A

def Mint.coupon (v : Mint H) (n : ℕ+) := H.k.coupon v.m v.stamp n v.U

/-- Year ticket at one unary booth. -/
structure Rotor (H : Bank l) (F : Face) where
  X : H.D.Rig
  a : Axis (H.counter F X)

namespace Rotor
variable (w : Rotor H F)

abbrev Q := H.counter F w.X
abbrev ray := w.a.ray

def Spends (v : Mint H) (n : ℕ+) : Prop :=
  v.m.Prices v.stamp n v.U w.X w.a.fee

lemma full (X : H.D.Rig) : (H.counter F X).costs.Full := by
  have d := H.k.epoch.armed.policy.day X
  exact Costs.full_of_rows d.good d.rows.some

variable {v : Mint H} {A : ℚ}

lemma exists_spends (h : v.Backed F A) (n : ℕ+) :
    ∃ w : Rotor H F, w.Spends v n := by
  obtain ⟨X,e,he⟩ := (h.trade n).issue h.coin
  obtain ⟨a,rfl⟩ := Axis.exists_fee (full (F := F) X) ((h.trade n).eff he)
  exact ⟨⟨X,a⟩,he⟩

lemma L_eq (x) : w.Q.L x =
    w.X.farm.hrz (H.rise.cloth (H.sched.paint _ x)) := rfl

variable {w} {n : ℕ+}

lemma Spends.metered (hw : w.Spends v n) (h : v.Backed F A) :
    w.a.Metered n :=
  ⟨(h.trade n).eff hw, (h.trade n).below hw⟩

lemma Spends.pocket (hw : w.Spends v n) (h : v.Backed F A)
    (hne : Nonempty F) : w.a.Pocket A := by
  have eff {z} (hz : 0 ≤ z) : w.Q.ledger.eff (w.ray z) := by
    rw [eff_iff, ray, w.a.cost_ray]
    exact ((h.trade n).eff hw).smul hz
  refine ⟨eff, ?_⟩
  intro x z hz
  refine Pays.live ?_ hne hz.white (eff hz.nonneg)
  have hr := h.spectrum.live (h.trade n).pos hne hz
  rw [Pays, L_eq, w.a.cost_ray, ← Rat.cast_smul_eq_qsmul ℝ, map_smul]
  exact hr.2.fund (fun _ hx => H.k.epoch.armed.width _ hx) (h.trade n).pos
    ((h.trade n).fund hw)

/-- Provincial salary bill. -/
def bill (w : Rotor H F) (u : w.Q.Yaw) := (H.price F w.X).read (cost u)

set_option backward.isDefEq.respectTransparency.types false in
lemma bill_add (w : Rotor H F) (u u') :
    w.bill (u + u') = w.bill u + w.bill u' := by
  simp only [bill, cost_add, map_add]

lemma bill_coin (w : Rotor H F) (ho : H.rise.Ordinary) (t : ℚ) :
    w.bill (coin w.Q t) = fun _ => (t : ℝ) * H.D.A.depth := by
  change H.k.bill w.X _ = _
  erw [cost_coin, ← Rat.cast_smul_eq_qsmul ℝ, map_smul, H.k.bill_on _ (H.k.ordinary ho _),
    Crown.fee, H.k.B.fee_scalar]
  rfl

lemma Spends.bill (hw : w.Spends v n) (h : v.Backed F A) (ho : H.rise.Ordinary) (z : ℚ) :
    w.bill (w.ray z) = (z : ℝ) • v.coupon n := by
  change H.k.bill w.X (cost (w.a.ray z)) = _
  have hx := H.k.ordinary ho w.X
  erw [w.a.cost_ray, ← Rat.cast_smul_eq_qsmul ℝ, map_smul, H.k.bill_on _ hx,
    Mint.coupon, H.k.coupon_eq (h.trade n) hx hw]

end Rotor

open Filter

/-- The sweep horizon for one bill. -/
def horizon (H : Bank l) (n : ℕ+) : ℝ :=
  (n : ℕ) * H.D.A.depth

lemma horizon_pos (H : Bank l) (n : ℕ+) : 0 < horizon H n :=
  mul_pos (Nat.cast_pos.mpr n.prop) H.D.A.positive

def start (i : ℕ) : ℕ+ := ⟨i+1, Nat.succ_pos _⟩

lemma horizon_start (H : Bank l) :
    Tendsto (fun i => horizon H (start i)) atTop atTop := by
  have hs : Tendsto (fun i : ℕ => (start i : ℕ)) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_succ i) tendsto_id
  exact (tendsto_natCast_atTop_atTop.comp hs).atTop_mul_const H.D.A.positive

namespace Rotor

def bonus (w : Rotor H F) (n : ℕ+) (d : ℚ) := buffer w.Q n d

lemma bill_bonus (w : Rotor H F) (ho : H.rise.Ordinary) (n : ℕ+) (d : ℚ) :
    w.bill (w.bonus n d) = fun _ => (d : ℝ) * horizon H n := by
  rw [bonus,buffer,bill_coin _ ho,Rat.cast_mul,Rat.cast_natCast,mul_assoc]
  rfl

end Rotor

end OAI.NumberTheory.Langlands.LatticeModifications.Cambist
