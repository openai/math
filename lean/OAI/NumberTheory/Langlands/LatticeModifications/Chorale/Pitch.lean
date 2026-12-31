module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesMix
public import OAI.NumberTheory.Langlands.LatticeModifications.Chorale.Mic.Tab
import OAI.NumberTheory.Langlands.LatticeModifications.Chorale.Nozzle

/-!
# Monthly calibration
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Chorale

open Filter Set
open scoped Topology

set_option autoImplicit false

/-!
## Schedule

A resolution request every month; any fixed charge or hunt is eventually
requested while error tends to zero. Receipts will be issued at the
month × raw level, with grain normalization.
-/

section
open Crystal.Singer
open scoped Classical

universe u
variable {I : Type u} {U : UFrame I}
  {S : Type}

abbrev Month (S : Type) := ℕ × Finset (Charge S) × Finset (Hunt S)

def schedule (S : Type) : UFrame (Month S) := ⟨Ultrafilter.of atTop⟩

lemma schedule_ge (m₀ : Month S) : ∀ᶠ m in (schedule S).f, m₀ ≤ m :=
  (eventually_ge_atTop m₀).filter_mono (Ultrafilter.of_le _)

abbrev season (S : Type) (U : UFrame I) := (schedule S).prod U

namespace Month

def drill (m : Month S) : Drill S where
  ε := 1 / (↑(m.1+1) + 1)
  pos := by positivity
  lt := by
    rw [div_lt_one (by positivity)]
    simpa using (show (0:ℝ) < ↑(m.1+1) by positivity)
  checks := m.2.1

abbrev err (m : Month S) := m.drill.ε

def program (m : Month S) {G : ℝ} (hg : 0 < G) : Program S where
  toDrill := m.drill
  G := G
  g_pos := hg
  hunts := m.2.2

end Month

lemma checks (q : Charge S) : ∀ᶠ m in (schedule S).f, q ∈ m.drill.checks :=
  (schedule_ge (0,{q},∅)).mono fun _ h => h.2.1 (Finset.mem_singleton_self _)

lemma hunts {G : ℝ} (hg : 0 < G) (q : Hunt S) :
    ∀ᶠ m in (schedule S).f, q ∈ (m.program hg).hunts :=
  (schedule_ge (0,∅,{q})).mono fun _ h => h.2.2 (Finset.mem_singleton_self _)

lemma err_zero : Tendsto Month.err (schedule S).f (𝓝 0) := by
  have h : Tendsto (fun m => m.1 + 1) (schedule S).f atTop :=
    tendsto_atTop.2 fun n => (schedule_ge (n,∅,∅)).mono fun m hm =>
      hm.1.trans (Nat.le_add_right m.1 1)
  exact tendsto_one_div_add_atTop_nhds_zero_nat.comp h

lemma season_err_zero :
    Tendsto (fun p => p.1.err) (season S U).f (𝓝 0) :=
  err_zero.comp ((schedule S).prodFst U).tendsto

lemma err_small (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m in (schedule S).f, m.err * C ≤ ε := by
  have h : Tendsto (fun m => m.err * C) (schedule S).f (𝓝 0) := by
    simpa using (err_zero (S := S)).mul_const C
  exact (h.eventually (gt_mem_nhds he)).mono fun _ => le_of_lt

structure Issue (U : UFrame I) (ω : ℝ) (m : Month S) extends Roll I where
  g : I → ℝ
  factor : ℝ
  bounds : factor ∈ Icc 1 (1+m.err)
  count : toRoll.Count U g (factor * ω)

variable {ω : ℝ}

namespace Issue

variable {m : Month S} (r : Issue U ω m)

abbrev number (i : I) : ℝ := Fintype.card (r.L i)

def credit (i) := r.number i * r.g i

lemma credit_pos (hw : 0 < ω) : ∀ᶠ i in U.f, 0 < r.credit i :=
  r.count.eventually (lt_mem_nhds (mul_pos (one_pos.trans_le r.bounds.1) hw))

lemma number_pos (hw : 0 < ω) : ∀ᶠ i in U.f, 0 < r.number i :=
  (r.credit_pos hw).mono fun _ h => lt_of_le_of_ne (Nat.cast_nonneg _)
    (Ne.symm (left_ne_zero_of_mul h.ne'))

lemma labels (hw : 0 < ω) : ∀ᶠ i in U.f, Nonempty (r.L i) :=
  (r.number_pos hw).mono fun _ h => Fintype.card_pos_iff.mp (Nat.cast_pos.mp h)

end Issue

abbrev Series (S : Type) (U : UFrame I) (ω : ℝ) := ∀ m : Month S, Issue U ω m

namespace Series
variable (r : Series S U ω)

abbrev L (k : Month S × I) := (r k.1).L k.2

lemma credit :
    Tendsto (fun k => (r k.1).credit k.2) (season S U).f (𝓝 ω) := by
  have h : Tendsto (fun m => (r m).factor) (schedule S).f (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (err_zero (S := S)).const_add 1)
      (fun m => (r m).bounds.1) (fun m => (r m).bounds.2)
  exact (Fuses.prod (schedule S) U).tendsto (x := fun m => (r m).credit)
    (y := fun m => (r m).factor * ω) (.of_forall fun m => (r m).count)
    (by simpa using h.mul_const ω)

/-- `amount * credit`, sometimes also with a resolution-error multiplier. -/
lemma principal (a : ℝ) :
    Tendsto (fun k => a * (r k.1).credit k.2) (season S U).f (𝓝 (a * ω)) :=
  (r.credit).const_mul a

lemma gross (a : ℝ) :
    Tendsto (fun k => a * (r k.1).credit k.2 * (1+k.1.err))
      (season S U).f (𝓝 (a * ω)) := by
  simpa using (r.principal a).mul (season_err_zero.const_add 1)

end Series

variable {b x : ℝ} {c g : Month S × I → ℝ}

lemma fits_of_lower (hb : 0 < b) (hc : Tendsto c (season S U).f (𝓝 b))
    (K : ℝ) (h : ∀ᶠ m in (schedule S).f, ∀ᶠ i in U.f,
      b * x ≤ c (m,i) * g (m,i) + K * m.err) :
    Fits (season S U) (fun _ => x) g := by
  intro ε he
  have h0 : b * (x-ε) + K*0 < b*x := by
    simpa using mul_lt_mul_of_pos_left (sub_lt_self x he) hb
  have h1 := ((hc.mul_const (x-ε)).add (season_err_zero.const_mul K)).eventually (gt_mem_nhds h0)
  have h2 : ∀ᶠ k in (season S U).f, b*x ≤ c k * g k + K * k.1.err := h
  filter_upwards [hc.eventually (lt_mem_nhds hb), h1, h2] with k hk hlt hle
  exact sub_le_iff_le_add.mp (le_of_mul_le_mul_left (le_of_add_le_add_right
    (hlt.le.trans hle)) hk)

lemma fits_of_upper (hb : 0 < b) (hc : Tendsto c (season S U).f (𝓝 b))
    (h : ∀ m, ∀ᶠ i in U.f, c (m,i) * g (m,i) ≤ b * x + m.err) :
    Fits (season S U) g (fun _ => x) := by
  intro ε he
  have h0 : b * x < b * (x+ε) - 0 := by
    simpa using mul_lt_mul_of_pos_left (lt_add_of_pos_right x he) hb
  have h1 := ((hc.mul_const (x+ε)).sub season_err_zero).eventually (lt_mem_nhds h0)
  have h2 : ∀ᶠ k in (season S U).f, c k * g k ≤ b * x + k.1.err :=
    (UFrame.eventually_prod _).mpr (.of_forall h)
  filter_upwards [hc.eventually (lt_mem_nhds hb), h1, h2] with k hk hlt hle
  exact le_of_mul_le_mul_left (hle.trans (le_sub_iff_add_le.mp hlt.le)) hk

end

/-!
## Monthly calibration

Crown tests imply pitch tremolo.
-/

section
open Lucent Crystal Crystal.Singer
open scoped Ac

universe u
variable {I : Type u} {U : UFrame I}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)] [∀ i, TauDepth (C i)]
  [Serre.Available.{u}] {ι S : Type} [Fintype ι]
open scoped BigOperators Classical
variable {X : Mic U C ι S} {m : Month S} {ω : ℝ}

namespace Mic

lemma stamp_pay (r : Issue U ω m) {i} {t v : X.Raw} (D : ℝ) (c : r.L i → ℝ)
    (h : gap (t i) (v i) ≤ X.sound.width i *
      (X.sound.unit i * (X.amount * r.g i) * ((1+m.err) * D) * ∑ l, c l)) :
    X.stamp t v i ≤ X.amount * r.credit i * (1+m.err) * (D * (𝔼 l, c l)) := by
  rw [stamp, div_le_iff₀ (X.sound.scale_pos i)]
  refine h.trans ?_
  rw [← Fintype.card_mul_expect]
  unfold Issue.credit Issue.number Sound.scale
  exact le_of_eq (by ring)

variable [Fintype S]

lemma Pure.pay_raise (g : X.Pure) (hw : 0 < ω) {d : X.Cut} (hd : X.Fee d)
    {s : S → ℝ} (hs : 0 ≤ s) {A : Stencil ι} (fits : X.FitsStencil A) (P)
    {t v : X.Raw} (p : (X.voice A).Lift m.err s t)
    (hv : X.read v ≤ d ⊔ X.prior P) :
    ∀ᶠ i in U.f, X.amount * ω * (g.tune hw hd).raise P s ≤
      X.stamp t v i + ((X.spec s).μ.real univ + 1) * m.err := by
  rw [g.raise, sup_eq_left.mpr hs, mul_div_cancel₀ _ (mul_pos g.pos hw).ne']
  exact g.bill fits m.drill.pos m.drill.lt hs p (hd.1.trans le_sup_left) hv

variable [∀ i, (len (C i)).DepthBounded]

set_option backward.isDefEq.respectTransparency.types false in
lemma Pure.charge (g : X.Pure) (hw : 0 < ω) (r : Issue U ω m)
    {A : Stencil ι} (fits : X.FitsStencil A) {d : ℕ} {p : Pitches r.L S}
    (cal : (X.voice A).Cal d m.drill r.g p)
    (q : Charge S) (hq : q ∈ m.drill.checks) {P : Finset (S → ℝ)}
    (hp : ∀ s ∈ P, 0 ≤ s) (next : ∀ k, q.next k ∈ P) :
    ∀ᶠ i in U.f, X.amount * ω * (g.clear hw).raise P q.s ≤
      X.amount * r.credit i * (1+m.err) * (decay q.s * Singer.bill d p q.δ q.gaps q.ne i) +
      ((X.spec q.s).μ.real univ + 1) * m.err := by
  obtain ⟨t,a,lift,dock,cheap⟩ := cal q hq
  let v : X.Raw := fun i => (Finset.univ.sup fun k => a k i) ⊔ tail (X.sound.width i) (t i)
  have hv : X.read v ≤ X.free 0 ⊔ X.prior P := by
    change X.read ((fun i => Finset.univ.sup fun k => a k i) ⊔ _) ≤ _
    rw [read, Sound.sub_sup, sub_fsup]
    apply sup_le
    · refine Finset.sup_le fun k _ => le_sup_of_le_right (Finset.le_sup_of_le (next k) ?_)
      rw [sup_eq_left.mpr (hp _ (next k))]
      exact dock k
    · exact le_sup_of_le_left ((read_lower lift.dock).trans ((g.low_le _).trans
        (g.free_le_zero q.nonneg)))
  filter_upwards [g.pay_raise hw g.free_fee q.nonneg fits P lift hv, cheap] with i h hi
  refine h.trans (add_le_add (stamp_pay r _ _ ?_) le_rfl)
  have hh := (head_le_iff ..).mp hi (X.sound.width i)
  rw [max_eq_left (X.sound.width_pos i).le] at hh
  refine hh.trans (le_of_eq ?_)
  simp only [Charge.rate, ← Finset.mul_sum]
  simp only [mul_assoc]
  rfl

variable {d : ℕ}

lemma Pure.tremolo (g : X.Pure) (hw : 0 < ω) (r : Series S U ω)
    (p : ∀ m, Pitches (r m).L S)
    (A : Month S → Stencil ι) (fits : ∀ m, X.FitsStencil (A m))
    (cal : ∀ m, (X.voice (A m)).Cal d m.drill (r m).g (p m)) :
    Tremolo (L := r.L) (season S U) d (g.clear hw) (fun k => p k.1 k.2) where
  volume := g.fully hw
  billed := by
    intro δ hd G hG hg P hp s hs hn
    let q : Charge S := ⟨s,hs,δ,hd,G,hG,hg⟩
    exact fits_of_lower (mul_pos g.pos hw) (r.gross _) ((X.spec s).μ.real univ + 1)
      ((checks q).mono fun m hm => g.charge hw (r m) (fits m) (cal m) q hm hp hn)

end Mic

end

end OAI.NumberTheory.Langlands.LatticeModifications.Chorale
