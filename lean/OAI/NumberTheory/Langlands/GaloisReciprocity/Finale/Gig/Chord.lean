module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Finale.Gig
public import OAI.NumberTheory.Langlands.PMeter.Read
import OAI.NumberTheory.Langlands.PartialTrim
import OAI.NumberTheory.Langlands.PMeter.Joint

/-!
# Finite meter of the table on the strong desk and on the wheel
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Finale
open ArithmeticIntersections Fwd Pose _root_.MeasureTheory Set Filter
open scoped Ac InnerProductSpace Topology

namespace Gig
variable (g : Gig)

section
variable {L M A : Type} [Lattice L] [BoundedOrder L] [Ranked L] [MetricSpace L] [RankMetric L]
  [Lattice M] [BoundedOrder M] [Ranked M] [MeasurableSpace A] [Finite A]

lemma finite_meter (ms : ∀ s : Set A, MeasurableSet s)
    (f : Set A → L) (bot : f ∅ = ⊥) (inf : ∀ x y, f (x ∩ y) = f x ⊓ f y)
    (sup : ∀ x y, f (x ∪ y) = f x ⊔ f y) :
    ∃ m : PMeter L A, ∀ s, m.cell s = f s := by
  have h := PMeter.make f bot (fun _ _ => inf _ _) (fun _ _ => sup _ _) ?_
  · exact ⟨_, fun s => h.choose_spec s (ms s)⟩
  · intro s _ h
    have hall : ∀ a : A, ∀ᶠ i in atTop, a ∈ (⋃ n, s n) → a ∈ s i := by
      intro a
      by_cases ha : a ∈ (⋃ n, s n)
      · obtain ⟨n,hn⟩ := mem_iUnion.mp ha
        exact (eventually_ge_atTop n).mono fun i hi _ => h hi hn
      · exact Eventually.of_forall fun _ h => (ha h).elim
    apply tendsto_const_nhds.congr'
    exact (eventually_all.mpr hall).mono fun i hi =>
      congrArg _ (Subset.antisymm (fun {a} => hi a) (subset_iUnion s i))

lemma finite_image (ms : ∀ s : Set A, MeasurableSet s)
    (m : PMeter M A) (f : M → L) (bot : f ⊥ = ⊥) (inf : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (sup : ∀ x y, f (x ⊔ y) = f x ⊔ f y) : m.Image f :=
  finite_meter ms _ (by rw [m.cell_empty, bot])
    (fun x y => by rw [m.cell_inter (ms x) (ms y), inf])
    (fun x y => by rw [m.cell_union (ms x) (ms y), sup])

end

lemma meter {P : Palette} (x : Table.Label P.Single g.A) :
    ∃ m : PMeter P.Single g.A, ∀ s, m.cell s = x.cell s :=
  finite_meter g.ms _ x.cell_empty x.cell_inter x.cell_union

def voice : PMeter g.D.S.Single g.A := (g.meter g.song.x).choose

lemma voice_cell (s) : g.voice.cell s = g.song.x.cell s := (g.meter g.song.x).choose_spec s

def σ := g.voice.measure

instance : IsProbabilityMeasure g.σ := by
  constructor
  rw [σ, g.voice.measure_apply MeasurableSet.univ, g.voice_cell, Table.Label.cell_univ,
    Palette.rk_top_one]
  simp

lemma σ_real (s) : g.σ.real s = rk (g.song.x.cell s) := by
  simp [σ, g.voice.measureReal_apply (g.ms s), g.voice_cell]

lemma σ_atom (a) : g.σ.real {a} = rk (g.song.x.atom a) := g.σ_real {a}

lemma σ_support : g.σ.support = univ := by
  apply eq_univ_of_forall
  intro a
  rw [Measure.mem_support_iff_forall]
  intro U hU
  have h : 0 < g.σ {a} := by
    rw [← ofReal_measureReal (μ := g.σ), g.σ_atom]
    exact ENNReal.ofReal_pos.mpr (g.song.pos a)
  exact h.trans_le (measure_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hU)))

variable (p : g.t.good) (j : ℤ)

def listen := Table.listen g.D g.song.x p j

def speaker : PMeter (g.D.wheel p).Single g.A := (g.meter (g.listen p j)).choose

lemma speaker_cell (s) : (g.speaker p j).cell s = g.D.read p j (g.song.x.cell s) :=
  (g.meter (g.listen p j)).choose_spec s

lemma speaker_carrier : (g.speaker p j).carrier = ⊤ := by
  rw [PMeter.carrier, g.speaker_cell, Table.Label.cell_univ]
  simp

lemma joint : (g.speaker p 0).Joint (g.speaker p j) := by
  apply PMeter.Commute.joint
  refine ⟨by rw [g.speaker_carrier, g.speaker_carrier], ?_⟩
  intro s _ t _
  rw [g.speaker_cell, g.speaker_cell, g.speaker_cell]
  exact g.song.loud.comm p j s t

def chord : PMeter (g.D.wheel p).Single (g.A × g.A) :=
  (g.speaker p 0).prod (g.speaker p j)

lemma chord_fst : (g.chord p j).fst = g.speaker p 0 := (g.joint p j).fst

lemma chord_snd : (g.chord p j).snd = g.speaker p j := (g.joint p j).snd

lemma chord_carrier : (g.chord p j).carrier = ⊤ := by
  rw [← PMeter.carrier_fst, g.chord_fst, g.speaker_carrier]

lemma chord_atom (a b) :
    (g.chord p j).cell {(a,b)} =
      g.D.read p 0 (g.song.x.atom a) ⊓ g.D.read p j (g.song.x.atom b) := by
  have h := (g.joint p j).cell_prod (g.ms {a}) (g.ms {b})
  rwa [singleton_prod_singleton, g.speaker_cell, g.speaker_cell] at h

instance : IsProbabilityMeasure (g.chord p j).measure := by
  constructor
  rw [PMeter.measure_apply _ MeasurableSet.univ, PMeter.cell_univ, g.chord_carrier,
    Palette.rk_top_one]
  simp

lemma chord_real (s) : (g.chord p j).measure.real s = rk ((g.chord p j).cell s) := by
  rw [PMeter.measureReal_apply _ ((toFinite s).measurableSet)]
  simp

lemma play (a b) (h : (g.chord p j).cell {(a,b)} ≠ ⊥) :
    g.c p j = g.song.k a b ∧ (j = 0 → a = b) := by
  rw [g.chord_atom] at h
  refine ⟨g.song.loud.play _ _ _ _ h, ?_⟩
  rintro rfl
  by_contra ne
  apply h
  have d : Disjoint (g.song.x.atom a) (g.song.x.atom b) :=
    g.song.x.atom_disjoint (mt mem_singleton_iff.mp (Ne.symm ne))
  rw [← (g.D.read p 0).app_inf, d.eq_bot]
  simp

lemma meas (s : Set (g.A × g.A)) : MeasurableSet s := (toFinite _).measurableSet

lemma chord_ind (P : (g.D.wheel p).Single → Prop) (bot : P ⊥)
    (sup : ∀ {x y}, P x → P y → P (x ⊔ y)) {s}
    (one : ∀ a b, (a,b) ∈ s → P ((g.chord p j).cell {(a,b)})) :
    P ((g.chord p j).cell s) := by
  induction s, toFinite s using Set.Finite.induction_on with
  | empty => rwa [PMeter.cell_empty]
  | @insert z s _ _ ih =>
    rw [← singleton_union, PMeter.cell_union _ (g.meas _) (g.meas _)]
    exact sup (one _ _ (mem_insert z s)) (ih fun a b h => one a b (mem_insert_of_mem _ h))

lemma chord_le {s y} (h : ∀ a b, (a,b) ∈ s →
    g.c p j = g.song.k a b → (j = 0 → a = b) → (g.chord p j).cell {(a,b)} ≤ y) :
    (g.chord p j).cell s ≤ y := by
  apply g.chord_ind p j (· ≤ y) bot_le (fun hx hy => sup_le hx hy)
  intro a b m
  by_cases e : (g.chord p j).cell {(a,b)} = ⊥
  · rw [e]; exact bot_le
  obtain ⟨c,d⟩ := g.play p j a b e
  exact h a b m c d

lemma muted : (g.chord p j).cell {z | g.K z.1 z.2 ∉ g.notes p j} = ⊥ :=
  bot_unique (g.chord_le p j fun a b h c d => (h ⟨(a,b),⟨c,d⟩,rfl⟩).elim)

lemma event (s) : g.D.IsEvent p ((g.chord p j).cell s) := by
  apply g.chord_ind p j _ .bot Desk.IsEvent.sup
  intro a b _
  rw [g.chord_atom]
  exact .inf (.read ..) (.read ..)

def beat : (g.D.wheel p).Single := (g.chord p 1).cell (diagonal g.A)
def pause : (g.D.wheel p).Single := (g.chord p 1).cell (diagonal g.A)ᶜ

lemma beat_eq : g.beat p = Table.beat g.D g.song.x p 1 := by
  unfold beat Table.beat
  apply le_antisymm
  · apply g.chord_le
    rintro a b (h : a = b) _ _
    subst b
    rw [g.chord_atom]
    exact le_iSup_of_le a le_rfl
  · refine iSup_le fun a => ?_
    rw [← g.chord_atom]
    exact PMeter.cell_mono _ (g.meas _) (g.meas _) (singleton_subset_iff.mpr rfl)

lemma beat_sync : Campus.Syncs g.song.D p (g.beat p) := by
  rw [g.beat_eq]
  exact fun E l r h _ _ => g.song.sync E l r h p 1

lemma beat_pause : IsCompl (g.beat p) (g.pause p) := by
  unfold beat pause
  constructor
  · exact PMeter.cell_disjoint_compl _ (g.meas _)
  · rw [codisjoint_iff, PMeter.cell_sup_compl _ (g.meas _), g.chord_carrier]

def off (q : Nat.Primes) : ℂ := g.gram.code (g.c q 1)

open scoped Classical

lemma K_rule {a b} (h : g.c p 1 = g.song.k a b) :
    g.K a b = if a = b then 1 else g.off p := by
  rw [K, g.gram.gram, off, h]

lemma K_symm (a b) : g.K a b = g.K b a := by
  rw [K, K, g.gram.gram, g.gram.gram, g.song.symm, eq_comm (a := a)]

lemma miss_one :
    (g.chord p 1).cell {z | g.K z.1 z.2 ≠ 1} ≤ g.pause p := by
  unfold pause
  apply PMeter.cell_mono _ (g.meas _) (g.meas _)
  rintro ⟨a,b⟩ h (e : a = b)
  exact h (g.gram.one_iff.mpr e)

lemma miss_off :
    (g.chord p 1).cell {z | g.K z.1 z.2 ≠ g.off p} ≤ g.beat p := by
  unfold beat
  apply g.chord_le
  rintro a b (m : g.K a b ≠ g.off p) c _
  have e : a = b := by
    by_contra ne
    exact m ((g.K_rule p c).trans (ite_eq_right ne))
  exact PMeter.cell_mono _ (g.meas _) (g.meas _) (singleton_subset_iff.mpr e)

end Gig

end OAI.NumberTheory.Langlands.GaloisReciprocity.Finale
