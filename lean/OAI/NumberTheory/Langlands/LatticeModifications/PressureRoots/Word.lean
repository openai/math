module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Climb
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid

/-!
# Positive words and runs, for pressure

One or more separated microscopes (distinct chip exponents within
each microscope and slot). Fixed or converging
tags, scores and clocks. Merely requires standard tags (any, Teichmuller)
with valuations at exchanged legs distinct.
Slots may even have chips of just one order. Neutrality includes balanced shapes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
open Filter
open scoped Topology

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type}

structure Gallery (q : l.Quake) : Prop where
  neutral (s) : Neutral l.perm (q.shape.profile s).word
  tags : q.Standard
  orders : q.shape.Ordinary ∨ ∃ i j, q.shape.Adjacent i j ∧
    ‖(q.tag (.inl i)).α.coeff 0‖ ≠ ‖(q.tag (.inl j)).α.coeff 0‖

/-- Positive word (single-slot case via `Unary`). Badge indices
name chips and colors (their own q/exp fields don't affect width or
exponent here; use `x`). Need only slots used by `a`. -/
structure Word (l : S.Scope p) where
  a : Badges
  shape : ℕ → S.QuakeShape
  x : Badge → Chip
  s : Schedule S.clock
  v : Venue l shape
  nonempty : a.Nonempty
  strict : s.Strict p (fun z => (shape z).order) a
  gallery : ∀ z ∈ a.slots, Gallery (v.quake z)

/-- MS force:unary case. -/
def Word.Unary (w : Word l) := w.a.slots.card = 1

/-- Pre-limit values. -/
structure Run (I : Type) (w : Word l) where
  m : I → Badge → Micro
  s : I → Schedule S.clock
  v : I → Venue l w.shape

namespace Run

variable {w : Word l} (r : Run I w)

/-- Microscopic limit hypotheses. -/
structure Valid (q : Filter I) : Prop where
  flight : ∀ U : UFrame I, U.f ≤ q → Flight U w.a w.x r.m
  depth : ∀ z ∈ w.a.slots, ∀ j d,
    ∀ᶠ i in q, ((r.v i).tag z j).α - (w.v.tag z j).α ∈ Tags.integralDepth p _ d
  side : ∀ b ∈ w.a, ∀ᶠ i in q, (r.s i).side b.col = w.s.side b.col
  color : ∀ b ∈ w.a, Tendsto (fun i => (r.s i).color b.col) q (𝓝 (w.s.color b.col))
  reference : ∀ b ∈ w.a,
    Tendsto (fun i => (r.s i).reference b.slot) q (𝓝 (w.s.reference b.slot))
  score : ∀ b ∈ w.a, Tendsto (fun i => (r.s i).score b) q (𝓝 (w.s.score b))

def station : Station I l w.shape where
  x := w.x
  lens i := ⟨fun b => r.m i b.1, fun _ => 0⟩
  s := r.s
  s0 := w.s
  v := r.v
  v0 := w.v

def steady (w : Word l) (m : I → Badge → Micro) : Run I w :=
  ⟨m, fun _ => w.s, fun _ => w.v⟩

def fixed (w : Word l) (m : I → Micro) : Run I w :=
  steady w fun i _ => m i

lemma steady_valid {m : I → Badge → Micro} {q : Filter I}
    (h : ∀ U : UFrame I, U.f ≤ q → Flight U w.a w.x m) :
    (steady w m).Valid q where
  flight := h
  depth := by intros; exact .of_forall fun _ => by simp [steady]
  side _ _ := .of_forall fun _ => rfl
  color _ _ := tendsto_const_nhds
  reference _ _ := tendsto_const_nhds
  score _ _ := tendsto_const_nhds

lemma fixed_valid {m : I → Micro} {q : Filter I}
    (distinct : ∀ {b c}, b ∈ w.a → c ∈ w.a →
      b.slot = c.slot → b ≠ c → (w.x b).expo ≠ (w.x c).expo)
    (margin :
      ∀ ⦃z b⦄, b ∈ w.a.atSlot z →
        (∀ c ∈ w.a.atSlot z, b ≠ c → (w.x b).expo < (w.x c).expo) →
        ∀ c ∈ w.a.atSlot z, b ≠ c →
          Tendsto (fun i => (w.x b).side (m i) /
            ((w.x c).side (m i) * (w.x c).eta (m i))) q (𝓝 0))
    (large : Tendsto (fun i => (m i).M) q atTop) :
    (fixed w m).Valid q := by
  apply steady_valid
  have h : Climb q (fun _ : Unit => m) :=
    ⟨fun _ => large, fun {a b} lt => False.elim ((ne_of_lt lt) (Subsingleton.elim ..))⟩
  refine h.flight (g := fun _ => ()) ?_ ?_
  · intro b c hb hc eq ne _
    exact distinct hb hc eq ne
  · intro z b hb f
    exact margin hb fun c hc ne => ((f c hc ne).resolve_left (lt_irrefl ())).2

lemma Valid.large {r : Run I w} {q : Filter I} (h : r.Valid q)
    {b} (hb : b ∈ w.a) :
    Tendsto (fun i => (r.m i b).M) q atTop := by
  intro _ hs
  apply mem_map.mpr
  exact mem_iff_ultrafilter.mpr fun u le => ((h.flight ⟨u⟩ le).big b hb) hs

lemma Valid.mono {r : Run I w} {q q' : Filter I} (h : r.Valid q) (le : q' ≤ q) :
    r.Valid q' where
  flight U lt := h.flight U (lt.trans le)
  depth z hz j d := (h.depth z hz j d).filter_mono le
  side b hb := (h.side b hb).filter_mono le
  color b hb := (h.color b hb).mono_left le
  reference b hb := (h.reference b hb).mono_left le
  score b hb := (h.score b hb).mono_left le

end Run

lemma Gallery.legal {q : l.Quake} (h : Gallery q) : q.Legal where
  neutral := h.neutral
  orders := by
    rcases h.orders with g|⟨i,j,a,n⟩
    · exact Or.inl g
    refine Or.inr ⟨i,j,a,fun e => n ?_⟩
    have smaller {x y : unitBall (Tilt p (Cp p))} (d : x ∣ y) : ‖y‖ ≤ ‖x‖ := by
      obtain ⟨z,rfl⟩ := d
      exact (norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) z.prop)
    obtain ⟨d,g⟩ := (e.map WittVector.constantCoeff).dvd_dvd
    exact le_antisymm (smaller g) (smaller d)


namespace Run.Valid

variable {w : Word l} {r : Run I w} {U : UFrame I} (h : r.Valid U.f)
include h

lemma station : r.station.Valid U w.a where
  legal z hz := (w.gallery z hz).legal
  standard z hz := (w.gallery z hz).tags
  v := h.depth
  strict := w.strict
  s := ⟨h.side, h.color, h.reference, h.score⟩
  flight := h.flight U le_rfl

lemma ci : U.CI := by
  obtain ⟨b,hb⟩ := w.nonempty
  exact BigMicro.ci (m := fun i => r.m i b) (h.large hb)

end Run.Valid

lemma Word.running (w : Word l) :
    ∃ r : Run ℕ w, r.Valid atTop := by
  obtain ⟨_,_,d,h,s⟩ := exists_climb w.a w.x
  exact ⟨_, Run.steady_valid (h.flight d s)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
