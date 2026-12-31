module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Tour
public import OAI.NumberTheory.Langlands.LatticeModifications.UnitExchange
import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Lab.Recovery

/-!
# Units through compact word variation

Using the unit with literal Gaussian mass factors, actual cube volumes
and finite thermal scanner speed (see `../Density`).
Budget comparison and lower bound comparison don't need convergence
of score (or any other compact parameter) on the filter itself:
they work through the whole `Tour`. Fastest may vary too.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots

open Filter
open scoped _root_.Topology

variable {I : Type}

/-- Changing from `unit`, `mass` to `u`, `m`, when quoting a budget
or a rank-rate lower bound. -/
structure Writes (q : Filter I) (rate unit mass u m : I → ℝ) : Prop where
  ratio : Tendsto (fun i => u i / unit i) q (𝓝 1)
  budget (K : ℝ) : ∃ K', ∀ᶠ i in q, ∀ n, n * mass i ≤ K * unit i → n * m i ≤ K' * u i
  lower (ε : ℝ) : 0 < ε → ∀ᶠ i in q, ∀ h ≥ 0, ∀ x,
    h * (rate i - ε / 2) ≤ x → h * (rate i - ε) ≤ (unit i / u i) * x

variable {q : Filter I}

theorem writes [q.NeBot] {r unit mass u m : I → ℝ}
    (h : ∀ U : UFrame I, U.f ≤ q →
      UnitExchange U.f unit mass u m ∧ ∃ v, Tendsto r U.f (𝓝 v)) :
    Writes q r unit mass u m where
  ratio := (tendsto_iff_ultrafilter ..).mpr fun U le => (h ⟨U⟩ le).1.unit_ratio
  budget K := by
    let P (k : ℕ) (i) := 0 ≤ u i ∧
      ∀ n, n * mass i ≤ K * unit i → n * m i ≤ k * u i
    have mono : Monotone P := by
      intro k k' le i hi
      exact ⟨hi.1, fun _ hx => (hi.2 _ hx).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast le) hi.1)⟩
    obtain ⟨k,hk⟩ := Lab.pin_budget (q := q) P mono fun U le => by
      have ex := (h U le).1
      obtain ⟨k,g⟩ := ex.budget K
      obtain ⟨n,hn⟩ := exists_nat_gt k
      refine ⟨n, ?_⟩
      filter_upwards [g,ex.symm.unit_pos] with i hi pos
      exact ⟨pos.le, fun _ hx => (hi _ hx).trans
        (mul_le_mul_of_nonneg_right hn.le pos.le)⟩
    exact ⟨k,hk.mono fun _ hi => hi.2⟩
  lower ε hε := mem_iff_ultrafilter.mpr fun U le => by
    obtain ⟨ex, v, hv⟩ := h ⟨U⟩ le
    have br := (hv.sub_const ε).eventually_lt
      (ex.symm.unit_ratio.mul (hv.sub_const (ε / 2))) (by linarith)
    filter_upwards [br, ex.unit_pos, ex.symm.unit_pos] with i hi p p' y hy x hx
    calc
      _ ≤ y * (unit i / u i * (r i - ε / 2)) :=
        mul_le_mul_of_nonneg_left hi.le hy
      _ ≤ _ := by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left hx (div_pos p p').le

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {U : UFrame I}

section

variable (r : Station I l y) (A : Badges)

def First (i : I) (f : ℕ → Badge) : Prop :=
  ∀ z ∈ A.slots, f z ∈ A.atSlot z ∧ ∀ b ∈ A.atSlot z, b ≠ f z →
    (r.x b).speed (r.micro i b) < (r.x (f z)).speed (r.micro i (f z))

def leader (i) := Classical.epsilon (First r A i)

def atSpeed (g : Gears) (L : Micro → ℝ) (i) :=
  r.finiteUnit g L A (leader r A i) i

variable {r A}

private lemma first {f} (h : r.ActualFastest U A f) :
    ∀ᶠ i in U.f, First r A i f ∧ First r A i (leader r A i) := by
  have : ∀ᶠ i in U.f, First r A i f := (eventually_all_finset _).mpr fun z hz =>
    (h z hz).2.mono fun _ hi => ⟨(h z hz).1,hi⟩
  exact this.mono fun _ hi => ⟨hi,Classical.epsilon_spec ⟨_,hi⟩⟩

lemma First.speed {i f} (h : First r A i f) (g L) :
    atSpeed r A g L i = r.finiteUnit g L A f i := by
  refine Finset.prod_congr rfl fun z hz => ?_
  have same : leader r A i z = f z := by
    have h' := Classical.epsilon_spec (p := First r A i) ⟨_,h⟩ z hz
    obtain ⟨m,t⟩ := h z hz
    exact not_ne_iff.mp fun n => (t _ h'.1 n).not_gt (h'.2 _ m n.symm)
  rw [same]
end

namespace Run

variable {w : Word l} {r : Run I w}

theorem Tour.fastest (h : r.Tour q) :
    ∀ᶠ i in q, First r.station w.a i (leader r.station w.a i) :=
  mem_iff_ultrafilter.mpr fun U le => by
    obtain ⟨_,v⟩ := h ⟨U⟩ le
    obtain ⟨_,f⟩ := v.station.exists_fastest
    exact (first f).mono fun _ hi => hi.2

variable {g : Gears} {L : Micro → ℝ}

local notation "nUnit" => r.station.unit g w.a
local notation "nMass" => (fun i => r.station.mass w.a i * Schedule.weight (r.s i) w.a)
local notation "lUnit" => atSpeed r.station w.a g L
local notation "lMass" => r.station.actualMass w.a

-- For example the recipe of ../Festival/SpecClosure: use `unit_spec` for `he`.
variable (he : ∀ {V : UFrame I} {s : Station I l w.shape} {f},
  s.Valid V w.a → s.ActualFastest V w.a f →
    Tendsto (fun i => s.finiteUnit g L w.a f i / s.unit g w.a i) V.f (𝓝 1))
include he

theorem Valid.exchange (h : r.Valid q) :
    UnitExchange q nUnit nMass lUnit lMass := by
  refine Station.exchange (fun _ le => (h.mono le).station) g ?_
  intro V le
  have s := (h.mono le).station
  obtain ⟨f,b⟩ := s.exists_fastest
  refine (he s b).congr' ?_
  filter_upwards [first b] with i hi
  rw [hi.1.speed]

theorem Tour.exchange (h : r.Tour q) (le : U.f ≤ q) :
    UnitExchange U.f nUnit nMass lUnit lMass ∧ ∃ v, Tendsto r.rate U.f (𝓝 v) := by
  obtain ⟨d,v⟩ := h U le
  exact ⟨v.exchange (r := r.atShift d) he, _, v.rate⟩

theorem Tour.bilingual [q.NeBot] (h : r.Tour q) :
    Writes q r.rate nUnit nMass lUnit lMass ∧ Writes q r.rate lUnit lMass nUnit nMass :=
  ⟨writes (fun _ le => h.exchange he le),
    writes fun _ le => ⟨(h.exchange he le).1.symm,(h.exchange he le).2⟩⟩

end Run

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
