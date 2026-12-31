module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Duty.Ramp

/-! # Making combs by finite binary tests -/

@[expose] public section

noncomputable section
open Filter Set Topology
open scoped Classical

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold.Duty

variable {S X Y A Λ : Type*} [Lattice Λ] [Ranked Λ]
  {D : Duty S A Λ}

/-- Root depth over a plaque: wall fee over an address set. -/
def wall {L : Type*} (E : X → ℝ) (addr : X → L) (u : Set L) : X → ℝ :=
  fun z ↦ if addr z ∈ u then E z else 0

lemma Meter.wall (E : X → ℝ) (hm : Meter E) {L : Type*} (addr : X → L) (u : Set L) :
    Meter (Duty.wall E addr u) where
  flat := hm.flat.pick (.const 0) fun _ ↦ by unfold Duty.wall; split <;> simp
  nn z := by unfold Duty.wall; split <;> simp [hm.nn]

variable {L : Type*}

def paneCost (D : Duty S A Λ) (x : S → X) (E : X → ℝ) (addr : X → L) (d : ℝ)
    (u : Set L) :=
  D.cost (fee (wall E addr u) d ∘ x)

def Tiled (D : Duty S A Λ) (x : S → X) (E : X → ℝ) (addr : X → L) (d : ℝ)
    (G : Set L → Prop) (u : Set L) : Prop :=
  G u ∧ ∀ v, G v → v ⊆ u → D.paneCost x E addr d u =
    D.paneCost x E addr d v + D.paneCost x E addr d (u \ v)

/-- Label deciding a finite family. -/
structure Readout {ι : Type*} (G : Set L → Prop) (t : ι → Set L) where
  n : ℕ
  label : L → Fin (n+1)
  hit : Fin (n+1) → ι → Prop
  reads (z : L) (i : ι) : z ∈ t i ↔ hit (label z) i
  small (u) : G u → ∀ j, G (u ∩ {z | label z = j})

variable {ι : Type*} {G : Set L → Prop}

lemma readout [Finite ι] (diff : ∀ u v, G u → G v → G (u \ v))
    (t : ι → Set L) (ht : ∀ i, G (t i)) :
    Nonempty (Readout G t) := by
  let := Fintype.ofFinite ι
  obtain ⟨n,e⟩ : ∃ n, Fintype.card (Set ι) = n+1 := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_pos (α := Set ι)).ne'
  let lab := Fintype.equivFinOfCardEq e
  refine ⟨⟨n, fun z ↦ lab {i | z ∈ t i}, fun j i ↦ i ∈ lab.symm j,
    fun z i ↦ by simp, ?_⟩⟩
  intro u hu j
  have cut (s : Set ι) : G (u ∩ {z | ∀ i ∈ s, z ∈ t i ↔ i ∈ lab.symm j}) := by
    induction s, s.toFinite using Set.Finite.induction_on with
    | empty => simpa
    | @insert i s _ _ ih =>
      by_cases hi : i ∈ lab.symm j
      · convert diff _ _ ih (diff _ _ ih (ht i)) using 1
        ext
        simp [hi]; tauto
      · convert diff _ _ ih (ht i) using 1
        ext
        simp [hi]; tauto
  convert cut univ using 1
  ext
  simp [← lab.eq_symm_apply, Set.ext_iff]

variable {x : S → X} {E : X → ℝ} {addr : X → L} {d : ℝ} {u : Set L}

lemma Tiled.splits (h : D.Tiled x E addr d G u) {T : ι → Set L} (r : Readout G T) :
    D.Splits 0 (fee (wall E addr u) d ∘ x) ((r.label ∘ addr) ∘ x) := by
  intro i
  let v := u ∩ {z | r.label z = i}
  have add := h.2 v (r.small u h.1 i) inter_subset_left
  rw [show toggle (0 : S → ℝ) (fee (wall E addr u) d ∘ x)
    ((r.label ∘ addr) ∘ x) {i} = fee (wall E addr (u \ v)) d ∘ x by
      ext s
      by_cases a : addr (x s) ∈ u <;> by_cases b : r.label (addr (x s)) = i <;>
        simp [v,toggle,fee,wall,a,b]]
  rw [show toggle (0 : S → ℝ) (fee (wall E addr u) d ∘ x)
    ((r.label ∘ addr) ∘ x) {i}ᶜ = fee (wall E addr v) d ∘ x by
      ext s
      by_cases a : addr (x s) ∈ u <;> by_cases b : r.label (addr (x s)) = i <;>
        simp [v,toggle,fee,wall,a,b]]
  unfold paneCost cost at add
  linarith

variable {y : S → Y} {addr' : Y → L} {F : Y → ℝ} {v : ℝ} {w : Set L}
  {p q Ω : A} {θ : ℝ}

structure Shuttle (D : Duty S A Λ) (x : S → X) (y : S → Y)
    (E : X → ℝ) (F : Y → ℝ) (addr : X → L) (addr' : Y → L)
    (θ : ℝ) (J : A → L → L → Prop) : Prop where
  pos : 0 < θ
  left : Meter E
  right : Meter F
  transfer (p t) : 0 < t → ∀ s, s ∈ D.fits p t → θ*t < E (x s) →
    θ*t ≤ F (y s) ∧ J p (addr (x s)) (addr' (y s))

variable {J : A → L → L → Prop} (sh : D.Shuttle x y E F addr addr' θ J)

private lemma wall_big (ht : 0 < θ) {t : ℝ} (pt : 0 < t) {z : X}
    (h : θ*t < wall E addr u z) :
    addr z ∈ u ∧ θ*t < E z := by
  unfold wall at h
  split at h
  · exact ⟨‹_›,h⟩
  · exact (not_lt_of_ge (mul_pos ht pt).le h).elim

include sh

omit [Lattice Λ] [Ranked Λ] in
lemma Shuttle.weir (link : ∀ a ∈ u, ∀ b, J Ω a b → b ∈ w) :
    D.Weir x y Ω (wall E addr u) (wall F addr' w) θ where
  pos := sh.pos
  left := sh.left.wall ..
  right := sh.right.wall ..
  transfer t pt := by
    intro s f e
    obtain ⟨m,h⟩ := wall_big sh.pos pt e
    obtain ⟨le,j⟩ := sh.transfer Ω t pt s f h
    simpa [wall,link _ m _ j] using le

lemma Shuttle.comb (left : D.Tiled x E addr d G u) (right : D.Tiled y F addr' v G w)
    (diff : ∀ u v, G u → G v → G (u \ v))
    [Finite ι] (l r : ι → Set L) (hl : ∀ i, G (l i)) (hr : ∀ i, G (r i))
    (cover : ∀ a ∈ u, ∃ i, a ∈ l i)
    (yes : ∀ i a, a ∈ u → a ∈ l i → ∀ b, J p a b → b ∈ r i)
    (no : ∀ i a, a ∈ u → a ∈ l i → ∀ b, J q a b → b ∉ r i) :
    Nonempty (D.Comb x y (wall E addr u) (wall F addr' w) θ d v p q) := by
  obtain ⟨m⟩ := readout diff l hl
  obtain ⟨n⟩ := readout diff r hr
  refine ⟨⟨_,_,_,_,left.splits m,right.splits n,?_⟩⟩
  intro i j
  by_cases h : ∀ k, m.hit i k → n.hit j k
  · refine ⟨q, .inr rfl, fun t pt ↦ ?_⟩
    rintro s f e ⟨rfl,rfl⟩
    have hs := sh.transfer q t pt s
    obtain ⟨a,b⟩ := wall_big sh.pos pt e
    obtain ⟨k,z⟩ := cover _ a
    exact no _ _ a z _ (hs f b).2 ((n.reads ..).mpr (h k ((m.reads ..).mp z)))
  · refine ⟨p, .inl rfl, fun t pt ↦ ?_⟩
    rintro s f e ⟨rfl,rfl⟩
    have hs := sh.transfer p t pt s
    obtain ⟨a,b⟩ := wall_big sh.pos pt e
    exact h (fun k z ↦ (n.reads ..).mp (yes _ _ a ((m.reads ..).mpr z) _ (hs f b).2))

end OAI.NumberTheory.Langlands.LatticeModifications.Gold.Duty
