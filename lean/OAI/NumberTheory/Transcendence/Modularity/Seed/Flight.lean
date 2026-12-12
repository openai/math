module

public import OAI.NumberTheory.Transcendence.Modularity.Seed.Normalize
public import OAI.NumberTheory.Transcendence.Modularity.Seed.Ports
public import OAI.NumberTheory.Transcendence.Modularity.Lower.Spec
public import OAI.NumberTheory.Transcendence.Modularity.Raise.Spec
public import OAI.NumberTheory.Transcendence.Modularity.Pat.Mazur
public import OAI.NumberTheory.Transcendence.Modularity.Pat.Counts

/-!
# Seed synthesis

Turn a normalized candidate with spliced seed into a setup for
modularity lifting. We work towards a based panel firing on the
residual system.

1. Launch by local compatibility and Pat congruence.
2. Lower all unready places (optional Iwahori probes). If stuck, Mazur
   implies that each such prime sees scalar residual Frobenius. They
   are 1 modulo p as they must exhibit Steinberg. Change *all* their
   probes to nontrivial diamond tests. This lands us in a good setup
   with a gap witness at each of those primes. Lowering then removes
   one of the probes, contradicting stuckness.
3. Raise where needed, with prescribed residual sign.

We give the final assembly step for NormalLift.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity.Seed
open Arith Arith.Local Filter Topology IsLocalRing
open Nat (Primes)

variable {p q : Primes}

open Pat

abbrev Slots := (q : Primes) → Probe q → Prop

structure Runs (ρ : Res p) (W : Slots) (P : Panel) : Prop where
  tame : P.Tame p
  fires : P.Fires ρ
  ok (q : Primes) : q ≠ p → W q (P q)

def Mission (ρ : Res p) (W : Slots) : Prop := ∃ P, Runs ρ W P

def Blocks (ρ : Res p) (W V : Slots) (P : Panel) : Prop :=
  ∀ q, q ≠ p → ¬V q (P q) → ∀ t, t.Good → W q t → V q t → ¬(P.set q t).Fires ρ

variable {ρ : Res p} {W V : Slots} {P : Panel}

lemma Mission.boost (h : Mission ρ W) (hc : ∀ᶠ q in cofinite, V q .sph)
    (step : ∀ P, Runs ρ W P → Blocks ρ W V P → ∀ q, q ≠ p → V q (P q)) :
    Mission ρ V := by
  let D (P : Panel) := {q | q ≠ p ∧ ¬V q (P q)}
  obtain ⟨P, hP, hmin⟩ := WellFounded.has_min
    (measure (fun P ↦ (D P).ncard)).wf {P | Runs ρ W P} h
  change Runs ρ W P at hP
  refine ⟨P, hP.tame, hP.fires, step P hP ?_⟩
  intro q ne bad t good hw hv fires
  have ok (l) (hl : l ≠ p) : W l (P.set q t l) := by
    obtain rfl|hne := eq_or_ne l q
    · simpa
    · rw [P.set_ne hne]; exact hP.ok l hl
  apply hmin (P.set q t) ⟨hP.tame.set good, fires, ok⟩
  change (D _).ncard < _
  have hn : q ∉ D (P.set q t) := fun he ↦ he.2 (by simpa)
  have hf : (D P).Finite := by
    have : ∀ᶠ l in cofinite, V l (P l) := by
      filter_upwards [hP.tame.ae, hc] with l eql hv
      rwa [eql]
    exact (eventually_cofinite.mp this).subset fun _ hl ↦ hl.2
  refine Set.ncard_lt_ncard ⟨?_, fun g ↦ hn (g ⟨ne, bad⟩)⟩ hf
  intro l hl
  refine ⟨hl.1, fun g ↦ hl.2 ?_⟩
  rwa [P.set_ne (ne_of_mem_of_not_mem hl hn)]

lemma sparse {T : Primes → Type*} (p : Primes) {W : (q : Primes) → T q → Prop}
    (d : (q : Primes) → T q)
    (hc : ∀ᶠ q in cofinite, W q (d q)) (h : ∀ q, q ≠ p → ∃ t, W q t) :
    ∃ t : (q : Primes) → T q, (∀ᶠ q in cofinite, t q = d q) ∧ (∀ q, q ≠ p → W q (t q)) := by
  have h' (q) : ∃ t, (W q (d q) → t = d q) ∧ (q ≠ p → W q t) := by
    obtain rfl | ne := eq_or_ne q p
    · exact ⟨_, fun _ ↦ rfl, fun g ↦ (g rfl).elim⟩
    by_cases good : W q (d q)
    · exact ⟨_, fun _ ↦ rfl, fun _ ↦ good⟩
    obtain ⟨t, ht⟩ := h q ne
    exact ⟨t, fun g ↦ (good g).elim, fun _ ↦ ht⟩
  choose t h1 h2 using h'
  exact ⟨t, hc.mono h1, h2⟩

def starts (x : GR GQ ℤ_[p]) : Slots := fun _ t ↦ t.Basic ∧ Launch x t

def clears (x : GR GQ ℤ_[p]) : Slots := fun _ ↦ Ready x

def lands (x : GR GQ ℤ_[p]) : Slots := fun _ ↦ Based x

variable {x : GR GQ ℤ_[p]} {a : Primes → ℤ}

lemma Splice.start [Weighted] [Packets] [GLq.Theory] [Domains] [FrobeniusDensity] [DelTwo]
    [Counts] {s f} (hs : Splice x s f) (hx : Normal x a) :
    Mission x.reduce (starts x) := by
  let W (q) (z : Probe q × Probe q) := z.1.Good ∧ z.1.Hits p ⟨0,0,f⟩ ∧
    Probe.Agree p z.1 z.2 ∧ starts x q z.2
  have h (q) (ne : q ≠ p) : ∃ z, W q z :=
    let ⟨u, t, h⟩ := hs.launch hx ne; ⟨(u, t), h⟩
  have hc : ∀ᶠ q in cofinite, W q (.sph, .sph) := by
    filter_upwards [f.good_cofinite, cofinite_based hx] with q good based
    exact ⟨Probe.sph_good, (Probe.sph_hits _).mpr good, .refl _, Probe.sph_basic,
      .inl (.inl based)⟩
  obtain ⟨z, hzc, hz⟩ := sparse p _ hc h
  let P : Panel := fun q ↦ (z q).1
  let P' : Panel := fun q ↦ (z q).2
  have hag q ne : Probe.Agree p (P q) (P' q) := (hz q ne).2.2.1
  have ht : P.Tame p :=
    ⟨hzc.mono fun _ e ↦ congrArg Prod.fst e, fun q ne ↦ (hz q ne).1⟩
  have ht' : P'.Tame p :=
    ⟨hzc.mono fun _ e ↦ congrArg Prod.snd e,
      fun q ne ↦ (hag q ne).good_iff.mp (ht.good q ne)⟩
  exact ⟨P', ht', (Panel.fires_iff_of_agree hx.good ht ht' hag).mp
      ⟨f, hs.residual hx.good, fun q ne ↦ (hz q ne).2.1⟩,
    fun q ne ↦ (hz q ne).2.2.2⟩

lemma fly [Raise] [Packets] [Domains] (hx : Normal x a)
    (h : Mission x.reduce (clears x)) :
    Mission x.reduce (lands x) := by
  apply h.boost (cofinite_based hx)
  intro P hruns hbl q ne
  by_contra bad
  obtain ⟨hsph, s, hs, ht, based⟩ := (hruns.ok q ne).resolve_left bad
  exact hbl q ne bad (.st s) hs (.inl based) based
    (Raise.raise ne hx.good hruns.tame hsph hruns.fires hs ht)

lemma tidy_basic (hb : ∀ q, q ≠ p → (P q).Basic) (m : ℕ) :
    (P.set p (.prin m)).Basic := by
  intro q
  obtain rfl | ne := eq_or_ne q p
  · simp
  · rw [P.set_ne ne]; exact hb q ne

lemma tidy_drop {m : ℕ} (ne : q ≠ p)
    (h : ((P.set p (.prin m)).set q .sph).Fires ρ) :
    (P.set q .sph).Fires ρ := by
  rwa [P.set_comm ne.symm, Panel.fires_set_self] at h

lemma exists_setup [Packets] (hx : Normal x a) (ht : P.Tame p) (hf : P.Fires x.reduce)
    (Extra : (q : Primes) → (RepO p q → Prop) → Prop)
    (he : ∀ q, q ≠ p → ∃ B, Edge x.reduce (P q) B ∧ Extra q B)
    (Away : Primes → Prop) (hc : ∀ᶠ q in cofinite, Away q) :
    ∃ S m B, Setup x.reduce S (P.set p (.prin m)) B ∧
      (∀ q, q ≠ p → Extra q (B q)) ∧ (∀ q ∉ S, Away q) := by
  obtain ⟨m, hm, occ⟩ := hf.exists_occurs
  let P' := P.set p (.prin m)
  have good : P'.Good p := ht.set_tidy (Probe.prin_tidy hm)
  choose! B hb ex using he
  have hc' : ∀ᶠ q in cofinite, Away q ∧ P' q = .sph ∧ (x.loc q).Unram ∧ q ≠ p :=
    hc.and (good.ae.and (hx.unram.and (eventually_cofinite_ne p)))
  let S := (eventually_cofinite.mp hc').toFinset
  have hS q (hq : q ∉ S) : Away q ∧ P' q = .sph ∧ (x.loc q).Unram ∧ q ≠ p :=
    of_not_not (fun bad ↦ hq ((eventually_cofinite.mp hc').mem_toFinset.mpr bad))
  have hp : p ∈ S := of_not_not fun g ↦ (hS p g).2.2.2 rfl
  refine ⟨S, m, B, ⟨hx.good, hp, fun q hq ↦ (hS q hq).2.2.1.map _, good,
    fun q hq ↦ (hS q hq).2.1, occ, fun q _ ne ↦ (hb q ne).domain, ?_⟩, ex,
    fun q hq ↦ (hS q hq).1⟩
  intro q _ ne e r _ hr hh
  rw [P.set_ne ne] at hh
  exact (hb q ne).compat hr hh

lemma endgame [Packets] (lift : Volume.Lift) (hx : Normal x a)
    (h : Mission x.reduce (lands x)) :
    WeaklyModular a := by
  obtain ⟨P, ht, hf, he⟩ := h
  obtain ⟨_, _, _, setup, ex, away⟩ := exists_setup hx ht hf
    (fun q B ↦ B (up (x.loc q))) he _ (hx.unram.and (hx.tr_frob.and hx.hasse))
  exact lift setup x a hx.toCandidate rfl (fun q hq ↦ (away q hq).1)
    (fun q hq ↦ (away q hq).2.1) (fun q hq ↦ (away q hq).2.2)
    (fun q _ ne ↦ ex q ne)

/-! ### On being stuck with unready probes -/

structure Stuck (x : GR GQ ℤ_[p]) (P : Panel) : Prop extends Runs x.reduce (starts x) P where
  good : x.reduce.Good
  blocks : Blocks x.reduce (starts x) (clears x) P

namespace Stuck

variable (h : Stuck x P)
include h

lemma basic (q : Primes) (ne : q ≠ p) : (P q).Basic := (h.ok q ne).1

lemma iw (ne : q ≠ p) (bad : ¬Ready x (P q)) :
    P q = .iw ∧ p.val ≠ 2 ∧ (x.reduce.loc q).Unram ∧ Ready x (Probe.sph (q := q)) :=
  (h.ok q ne).2.resolve_left bad

lemma nodrop (ne : q ≠ p) (bad : ¬Ready x (P q)) :
    ¬(P.set q .sph).Fires x.reduce :=
  let ready := (h.iw ne bad).2.2.2
  h.blocks q ne bad .sph Probe.sph_good ⟨Probe.sph_basic, .inl ready⟩ ready

variable [Packets] [GLq.Theory] [Weighted]

lemma spot [Mazur] (ne : q ≠ p) (bad : ¬Ready x (P q)) : ScalarSpot x.reduce q := by
  obtain ⟨hi, -, hu, -⟩ := h.iw ne bad
  obtain ⟨f, he, hh⟩ := h.fires
  have hit := hh q ne
  rw [hi] at hit
  have hb : ¬Entry.Good ⟨0,0,f⟩ q := fun hg ↦
    h.nodrop ne bad ⟨f, he, hh.set ((Probe.sph_hits _).mpr hg)⟩
  refine spot_of_iw h.good ne hu ?_ he hit hb
  by_contra hn
  obtain ⟨m, hm, occ⟩ := h.fires.exists_occurs
  have next := Mazur.lower h.good (h.tame.set_tidy (Probe.prin_tidy hm))
    (tidy_basic h.basic m) ne ((P.set_ne ne _).trans hi) hu hn occ
  exact h.nodrop ne bad (tidy_drop ne next.fires)

end Stuck

def Detour (x : GR GQ ℤ_[p]) (t u : Probe q) : Prop :=
  (Ready x t ∧ u = t) ∨
    (¬Ready x t ∧ ∃ χ, χ ≠ 1 ∧ χ ^ p.val = 1 ∧ u = .dia χ 1)

structure Reroute (x : GR GQ ℤ_[p]) (P P' : Panel) : Prop where
  mode (q : Primes) : q ≠ p → Detour x (P q) (P' q)
  tame : P'.Tame p
  agree (q : Primes) : q ≠ p → Probe.Agree p (P q) (P' q)
  basic (q : Primes) : q ≠ p → (P' q).Basic

variable [Packets] [GLq.Theory] [Weighted] [Domains] [Mazur]

lemma Stuck.reroute (h : Stuck x P) (hx : Normal x a) :
    ∃ P', Reroute x P P' := by
  have hc : ∀ᶠ q in cofinite, Detour x (P q) (P q) := by
    filter_upwards [h.tame.ae, cofinite_based hx] with q hq hb
    rw [hq]
    exact .inl ⟨.inl hb, rfl⟩
  have he q (ne : q ≠ p) : ∃ u, Detour x (P q) u := by
    by_cases hr : Ready x (P q)
    · exact ⟨_, .inl ⟨hr, rfl⟩⟩
    obtain ⟨χ, hχ, hp⟩ := (h.spot ne hr).character
    exact ⟨_, .inr ⟨hr, χ, hχ, hp, rfl⟩⟩
  obtain ⟨P', co, mode⟩ := sparse (W := fun q ↦ Detour x (P q)) p P hc he
  have agree q (ne : q ≠ p) : Probe.Agree p (P q) (P' q) := by
    rcases mode q ne with ⟨-, eq⟩|⟨bad, χ, -, hp, eq⟩
    · rw [eq]; exact .refl _
    rw [eq, (h.iw ne bad).1, ← Probe.dia_one_one]
    exact dia_agree (one_pow _) (one_pow _) hp (one_pow _)
  refine ⟨P', mode, ⟨(co.and h.tame.ae).mono (fun _ g ↦ g.1.trans g.2),
    fun q ne ↦ (agree q ne).good_iff.mp (h.tame.good q ne)⟩, agree, ?_⟩
  intro q ne
  rcases mode q ne with ⟨-, eq⟩|⟨-, χ, -, -, eq⟩
  · rw [eq]; exact h.basic q ne
  · rw [eq]; exact Probe.dia_basic _ _

lemma Stuck.edges (h : Stuck x P) {P' : Panel} (h' : Reroute x P P')
    (hf : P'.Fires x.reduce) (q : Primes) (ne : q ≠ p) :
    ∃ B, Edge x.reduce (P' q) B ∧ (¬Ready x (P q) → HasGap x.reduce B) := by
  rcases h'.mode q ne with ⟨hr, eq⟩|⟨bad, χ, hχ, -, eq⟩
  · rw [eq]
    obtain ⟨B, he⟩ := hr.edge ne
    exact ⟨B, he, fun g ↦ (g hr).elim⟩
  obtain ⟨f, he, hh⟩ := hf
  obtain ⟨r, hr⟩ := he.exists_attached h.good
  have hit := hh q ne
  rw [eq] at hit ⊢
  obtain ⟨B, edge, gap⟩ := edge_dia h.good (h.spot ne bad) (h.iw ne bad).2.1 hχ hr hit
  exact ⟨B, edge, fun _ ↦ gap⟩

variable [Counts]

lemma Stuck.unstuck (h : Stuck x P) (hx : Normal x a) (lower : Lower)
    (ne : q ≠ p) : Ready x (P q) := by
  by_contra bad
  obtain ⟨P', h'⟩ := h.reroute hx
  have hf := (Panel.fires_iff_of_agree h.good h.tame h'.tame h'.agree).mp h.fires
  obtain ⟨S, m, B, setup, gaps, support⟩ :=
    exists_setup hx h'.tame hf _ (h.edges h' hf) _ (eventually_cofinite_ne q)
  obtain ⟨-, χ, -, hp, eq⟩ := (h'.mode q ne).resolve_left (fun g ↦ bad g.1)
  have hq : q ∈ S := of_not_not fun g ↦ support q g rfl
  have drop := lower (h.iw ne bad).2.1 setup (tidy_basic h'.basic m) hq ne
    ((gaps q ne bad).gapWitness) (h.spot ne bad).two_lt χ hp ((P'.set_ne ne _).trans eq)
  refine h.nodrop ne bad ((Panel.fires_iff_of_agree h.good (h.tame.set Probe.sph_good)
    (h'.tame.set Probe.sph_good) ?_).mpr (tidy_drop ne drop))
  intro l hl
  obtain rfl|hl' := eq_or_ne l q
  · rw [Panel.set_self, Panel.set_self]; exact .refl _
  · rw [P.set_ne hl', P'.set_ne hl']; exact h'.agree _ hl

lemma clear_all (lower : Lower) (hx : Normal x a)
    (h : Mission x.reduce (starts x)) :
    Mission x.reduce (clears x) := by
  apply h.boost ((cofinite_based hx).mono fun _ hb ↦ .inl hb)
  intro P run bl q ne
  exact Stuck.unstuck ⟨run, hx.good, bl⟩ hx lower ne

theorem NormalLift.assemblyStep [Raise] [FrobeniusDensity] [DelTwo]
    (lower : Lower) (lift : Volume.Lift) : NormalLift where
  lift hx _ _ hs := endgame lift hx (fly hx (clear_all lower hx (hs.start hx)))

end OAI.NumberTheory.Transcendence.Modularity.Seed
