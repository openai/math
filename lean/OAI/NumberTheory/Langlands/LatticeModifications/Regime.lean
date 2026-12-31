module

public import OAI.NumberTheory.Langlands.LatticeModifications.Schedule
public import OAI.NumberTheory.Langlands.LatticeModifications.Faster

/-!
# Microscopic regimes at fixed word

Numerical speed and calibration assumptions.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {I J : Type*} {Leg : Type} {c : ClockData Leg}

open Filter
open scoped Topology

/-- Fastest chip per slot has strictly finer displacement cube. -/
structure Royal (U : UFrame I) (A : Badges) (x : Badge → Chip) (m : I → Badge → Micro) :
    Prop where
  ratio : ∀ {z f}, FastestChip U (A.atSlot z) x (Function.swap m) f →
    ∀ {b}, b ∈ A.atSlot z → b ≠ f →
      Slimmer U (x f) (fun i => m i f) (x b) (fun i => m i b)

/-- Valid speeds for a fixed word in a microscopic regime. -/
structure Flight (U : UFrame I) (A : Badges) (x : Badge → Chip) (m : I → Badge → Micro) : Prop where
  big : ∀ b ∈ A, BigMicro U (fun i => m i b)
  compare : ∀ a ∈ A, ∀ b ∈ A, a.slot = b.slot → a ≠ b →
    FasterChip U (x a) (fun i => m i a) (x b) (fun i => m i b) ∨
    FasterChip U (x b) (fun i => m i b) (x a) (fun i => m i a)
  royal : Royal U A x m

/-- Convergence of schedule parameters on one word. -/
structure Schedule.Limit (U : UFrame I) (A : Badges)
    (s : I → Schedule c) (t : Schedule c) : Prop where
  side : ∀ b ∈ A, ∀ᶠ i in U.f, (s i).side b.col = t.side b.col
  color : ∀ b ∈ A, Tendsto (fun i => (s i).color b.col) U.f (𝓝 (t.color b.col))
  reference : ∀ b ∈ A, Tendsto (fun i => (s i).reference b.slot) U.f (𝓝 (t.reference b.slot))
  score : ∀ b ∈ A, Tendsto (fun i => (s i).score b) U.f (𝓝 (t.score b))

variable {U : UFrame I} {V : UFrame J} {A B : Badges}
  {x : Badge → Chip} {m : I → Badge → Micro}
  {s : I → Schedule c} {t : Schedule c}

lemma Flight.fastest (hf : Flight U A x m) {z : ℕ} (hz : z ∈ A.slots) :
    ∃ b, FastestChip U (A.atSlot z) x (Function.swap m) b := by
  obtain ⟨b, hb, hz⟩ := Finset.mem_image.mp hz
  apply exists_fastestChip ⟨b, by simp [hb, hz]⟩
  simp only [Badges.mem_atSlot]
  rintro a ⟨ha, ea⟩ b ⟨hb, eb⟩
  exact hf.compare _ ha _ hb (ea.trans eb.symm)

lemma Royal.canonical (big : ∀ b ∈ A, BigMicro U (fun i => m i b))
    (can : ∀ b ∈ A, (x b).radius = none) : Royal U A x m where
  ratio hf _ hb ne := (hf.2 _ hb ne).slimmer
    (big _ (Badges.mem_atSlot.mp hb).1)
    (can _ (Badges.mem_atSlot.mp hf.1).1)

lemma Royal.singleton (a : Badge) : Royal U {a} x m where
  ratio hf _ hb ne := False.elim <| ne <|
    (Finset.mem_singleton.mp (Badges.mem_atSlot.mp hb).1).trans
      (Finset.mem_singleton.mp (Badges.mem_atSlot.mp hf.1).1).symm

lemma Royal.region (hr : Royal U A x m)
    (eq : ∀ z ∈ B.slots, B.atSlot z = A.atSlot z) : Royal U B x m where
  ratio := by
    intro z f hf
    have sz := Badges.mem_atSlot.mp hf.1
    rw [eq z (Finset.mem_image.mpr ⟨f, sz⟩)] at hf ⊢
    intro b
    exact hr.ratio hf

lemma Flight.restrict (hf : Flight U A x m) (h : B ⊆ A) (r : Royal U B x m) : Flight U B x m where
  big _ hb := hf.big _ (h hb)
  compare _ ha _ hb := hf.compare _ (h ha) _ (h hb)
  royal := r

lemma Flight.singleton (hf : Flight U A x m) {b : Badge} (hb : b ∈ A) :
    Flight U {b} x m :=
  hf.restrict (Finset.singleton_subset_iff.mpr hb) (.singleton _)

lemma Flight.region (hf : Flight U A x m) (sub : B ⊆ A)
    (eq : ∀ z ∈ B.slots, B.atSlot z = A.atSlot z) : Flight U B x m :=
  hf.restrict sub (hf.royal.region eq)

lemma Flight.mono (hf : Flight U A x m) (h : B ⊆ A)
    (can : ∀ b, (x b).radius = none := by intro; rfl) : Flight U B x m :=
  hf.restrict h (.canonical (fun b hb => hf.big b (h hb)) (fun b _ => can b))

lemma Flight.reindex (hf : Flight U A x m) (r : V.Reindex U) : Flight V A x (m ∘ r) where
  big _ hb := (hf.big _ hb).reindex r
  compare _ ha _ hb hs hn :=
    (hf.compare _ ha _ hb hs hn).imp (fun h => h.reindex r) (fun h => h.reindex r)
  royal := ⟨by
    intro z f fastest b hb ne
    have sz := Badges.mem_atSlot.mp hb
    obtain ⟨g, fg⟩ := hf.fastest (z := z) (Finset.mem_image.mpr ⟨b, sz⟩)
    obtain rfl := fastest.unique (fg.reindex r)
    exact (hf.royal.ratio fg hb ne).reindex r⟩

lemma Schedule.Limit.mono (hs : Limit U A s t) (h : B ⊆ A) : Limit U B s t where
  side _ hb := hs.side _ (h hb)
  color _ hb := hs.color _ (h hb)
  reference _ hb := hs.reference _ (h hb)
  score _ hb := hs.score _ (h hb)

lemma Schedule.Limit.reindex (hs : Limit U A s t) (r : V.Reindex U) : Limit V A (s ∘ r) t where
  side _ hb := r.tendsto.eventually (hs.side _ hb)
  color _ hb := (hs.color _ hb).comp r.tendsto
  reference _ hb := (hs.reference _ hb).comp r.tendsto
  score _ hb := (hs.score _ hb).comp r.tendsto

end OAI.NumberTheory.Langlands.LatticeModifications
