module
public import OAI.NumberTheory.RankCircuits.XL.Patch.Witness

/-!
Motion at an illuminated bed.
-/

@[expose] public section
namespace OAI.NumberTheory.RankCircuits.XL.Patch

open Nat (Primes)
open Module (End)
open Gal North Iw Auto

noncomputable section
variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
variable {a : Anchor p}
variable {wheel : Kq p →* End ℤ_[p] H} {tr : GQ → End ℤ_[p] H}

variable {S R U : Finset Primes} {thin : Option Primes}
variable {V : Finset Primes → Submodule ℤ_[p] H}
variable {b : Gauges a S}

variable (wheel tr V) in
/-- Fixed auxiliary sequence and systems for a given collection of gauges. -/
structure Calendar (b : Gauges a S) (R : Finset Primes) where
  zone : Zone a S R
  spring : Spring a S R wheel tr V
  e : ℕ
  loss : Primes → ℕ → ℕ
  Q : ℕ → Finset Primes
  gs : ℕ → Fin e → GQ
  size (n) : (Q n).card = quota a S e
  power (n) : Anchor.Power b (Q n) (gs n)
  outside (n q) : q ∈ Q n → q ∉ S
  π (n : ℕ) : Season a S R wheel tr V loss (n+1) (Q n)

theorem Spring.calendar [Loom] (sp : Spring a S R wheel tr V)
    (z : Zone a S R) (b : Gauges a S) : Nonempty (Calendar wheel tr V b R) := by
  obtain ⟨e, h, rfl, hh⟩ := Loom.auxiliary z.prime a z.adequate S z.mem z.outside b
  choose Q size aux gs power using fun n : ℕ => hh (n+1) (Nat.succ_pos _)
  obtain ⟨loss, hl⟩ := sp.seasons
  exact ⟨⟨z, sp, e, loss, Q, gs, size, power,
    fun n _ hq => Finset.disjoint_left.mp (aux n).1 hq,
    fun n => (hl _ (Nat.succ_pos _) _ (aux n)).some⟩⟩

/-- Spectral safety of a marker: nonvanishing forces the chamber. -/
structure Bed.Safe (d : Bed b) (R U : Finset Primes) (thin : Option Primes) : Prop where
  sub : U ⊆ R
  mem : ∀ q, thin = some q → q ∈ U
  fit : ∀ Q Z, Allowed S R Q U thin Z → d.marker Z ≠ 0 → d.Fits (actual S Z)

open Filter

namespace Calendar
variable (K : Calendar wheel tr V b R)

/-- Visibility with uniformly bounded depth across auxiliary levels. -/
def Lit (U : Finset Primes) (thin : Option Primes) (d : Bed b) : Prop :=
  ∃ D, ∀ᶠ n in atTop, (K.π n).On U thin d.marker D

variable [Loom] [Gear] {d : Bed b}

/-- Start with visibility on the base level. -/
theorem light (hu : U ⊆ R) {Z : Packet a} (hz : Visible tr (V U) Z)
    (hm : d.marker Z ≠ 0) : K.Lit U none d := by
  classical
  obtain ⟨s, hs, detect⟩ := hz _ (norm_pos_iff.mpr hm)
  choose dep cool using Gear.cool a.three_le K.spring.spin
  refine ⟨s.sup dep, Eventually.of_forall ?_⟩
  intro n t
  obtain ⟨f, hf⟩ := d.script (insert Z t)
  have : ∃ x ∈ s, play tr f x ≠ 0 := by
    by_contra! h
    exact (detect f h).ne (congrArg _ (hf Z (Finset.mem_insert_self ..)))
  obtain ⟨x, hx, hne⟩ := this
  have ctl := (K.π n).control hu
  exact ⟨f, fun Z h => hf Z (Finset.mem_insert_of_mem h), x, ctl.sub (hs _ hx),
    ((cool x).mono (Finset.le_sup hx)).blow (K.π n).diamonds (ctl.fixed x (hs x hx)), hne⟩

namespace Lit
variable {K}
variable (lit : K.Lit U thin d) (safe : d.Safe R U thin)
include lit safe
variable {y : Site a S}

/-- Uniform motion to any solid site within the chosen chambers.
The additional sample lets us also land on an actual global packet. -/
private theorem move (solid : y.Solid) (fit : d.Fits y)
    {r : End ℤ_[p] H} {c F G} (pr : Primer a wheel tr (V U) r c F G)
    (s : Finset (Packet a))
    (sfit : ∀ Z ∈ s, d.Fits (actual S Z))
    (sur : ∀ Z ∈ s, ∀ q ∉ S, Z.Ur q)
    (N : ℕ) :
    ∃ T, ∀ᶠ n in atTop,
      ∃ x ∈ (K.π n).level U thin,
        Cool (K.π n).ops T x ∧ r x = 0 ∧ p.val ^ N • x ≠ 0 ∧
        Echo b tr y x ∧ ∀ Z ∈ s, y = actual S Z → Eigen tr (ownTr Z) x := by
  classical
  obtain ⟨D, on⟩ := lit
  let h := quota a S K.e
  obtain ⟨T, got⟩ := Season.harvest (loss := K.loss)
    K.spring safe.sub safe.mem pr h D (d.cost K.e (Control.coreBill G h) N)
  refine ⟨T, (on.and (eventually_ge_atTop T)).mono ?_⟩
  rintro n ⟨on, hn⟩
  obtain ⟨t, u, X, g, hu, hX⟩ := got (K.π n) d.marker
    (Nat.le_succ_of_le hn) (K.size n)
    (fun q h => K.zone.outside q (K.outside _ q h)) on
  let P : Plot b K.e := ⟨u ∪ s, y, solid, K.gs n⟩
  have fits : P.Fits d := by
    refine P.all fit ?_
    intro Z hz
    rcases Finset.mem_union.mp hz with hz|hz
    · exact safe.fit _ Z (hu Z hz).1 (hu Z hz).2
    · exact sfit Z hz
  have he : P.Exact := by
    refine P.exact_of_power (K.power n) ?_
    intro Z hz q hq
    rcases Finset.mem_union.mp hz with hz|hz
    · exact (hu Z hz).1.outside _ hq
    · exact sur Z hz q (fun h => hq (Finset.mem_union_left _ h))
  obtain ⟨x, hx, hN, w⟩ := Plot.witness K.zone.mem fits he (g.mono Finset.subset_union_left)
  exact ⟨x, (hX hx).1.1, (hX hx).1.2, (hX hx).2, hN, w.echo,
    fun _ hz => w.actual_eigen (Finset.mem_union_right _ hz)⟩

/-- Motion for continuing the walk. -/
theorem echoes (solid : y.Solid) (fit : d.Fits y) (N : ℕ) :
    ∃ T, ∀ᶠ n in atTop,
      ∃ x ∈ (K.π n).level U thin,
        Cool (K.π n).ops T x ∧ p.val ^ N • x ≠ 0 ∧ Echo b tr y x := by
  obtain ⟨_, _, _, _, pr⟩ := K.spring.primer safe.sub
  obtain ⟨T, h⟩ := lit.move safe solid fit pr ∅ (by simp) (by simp) N
  refine ⟨T, h.mono ?_⟩
  rintro n ⟨x, hx, hc, _, hN, e, _⟩
  exact ⟨x, hx, hc, hN, e⟩

/-- Motion for terminating the walk. -/
theorem sun {Y : Packet a} (solid : Y.Solid)
    (good : ∀ q ∉ S, Y.Ur q) (fit : d.Fits (actual S Y)) :
    Sun wheel tr (V U) Y := by
  obtain ⟨_, _, _, _, pr⟩ := K.spring.primer safe.sub
  refine pr.sun K.spring.spin solid (fun m => ?_)
  obtain ⟨_, h⟩ := lit.move safe (actual_solid solid) fit pr {Y}
    (by simpa) (by simpa) (m * 2 ^ quota a S K.e)
  obtain ⟨n, x, hx, _, hr, hN, _, e⟩ := h.exists
  let π := K.π n
  exact (π.control safe.sub).terminal pr π.diamonds π.comm_tr
    (π.main safe.sub).holds_diam solid (fun q h => good q (K.outside _ _ h))
    m ((π.facts safe.sub safe.mem).2 hx) hr
    (e Y (by simp) rfl) (by rwa [K.size])

end Lit
end Calendar
end
end OAI.NumberTheory.RankCircuits.XL.Patch
