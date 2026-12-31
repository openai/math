module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Vertical.Arena
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.DiagramAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Vertical.Cut.View
import OAI.NumberTheory.Langlands.Grading.Copies

/-!
# Lifting the festival

Any family of high surveys supported on the full vertices can give a lift.
For single shifts use one active place; for strips many places clustered above
one coarse place. Here we isolate what is needed: any mixed schedule works
provided the shifts agree to the prescribed precisions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

theorem Layout.Refines.square {C : Ac} [Abel C] {X : C} {ℓ : Length C ℝ}
    {ι κ ι' κ' : Type*} {L : Layout X ι} {M : Layout X κ}
    {f : ι → κ} {ε} (h : L.Refines ℓ M f ε) {p : ι → ι'} {q : κ → κ'} {g : ι' → κ'}
    (he : ∀ i, g (p i) = q (f i)) :
    (L.map p).Refines ℓ (M.map q) g ε := by
  change L.Refines ℓ _ (g ∘ p) _
  rw [show g ∘ p = q ∘ f from funext he]
  exact h.map q

namespace WeightMonodromy.Vertical

open Season Restr Incidence

variable {G L K V J A : Type} [Group G] [Group L] [Group K]
  [Finite L] [Fintype J] [Fintype A]
  {C : Ac} [Abel C] [Measured C] {D : Diagram C J A L} {W : World J A L}

structure Menu (z : Desk D W) (n : ℕ) (d : Deck G L K) (s : ℝ)
    (a : Atlas L (Sb z.X)) where
  atSide (y g) : Survey z (high d n s y g).Vert

  hosted {y} (hy : y ∈ window n) (g : G) :
    Hosted (len C) (a.high (high d n s y g))
      ((atSide y g).split.map Prod.snd).layout (scale n).ε

variable {b : Board G V} {k : ℕ} {c : ℝ} {n : ℕ}
  {P : Route J L} {d : Deck G L K} {s : V → ℝ}
  {z : Desk D W} {a : Atlas L (Sb z.X)} {v : V}

namespace Menu

variable (F : Festival b k c n P d s (len C) a) (hv : v ∈ b.tests)
    (m : Menu z n d (s v) a) (C' : Cut z)
include hv

theorem aligned {y} (hy : y ∈ window n) (g : G) :
    (((m.atSide y g).split.map Prod.snd).map d.tag).layout.Aligns
      (len C) (F.scene.high v y g).layout (δ n) :=
  F.high_align hv hy (m.hosted hy g)

/-- Lift at any cut. -/
def up (hv : v ∈ b.tests) : Lift F.scene v where
  height := C'.n
  grade := C'.grade
  view y g := ((C'.view (m.atSide y g)).map Prod.snd).map d.tag
  copies {y} hy g := by
    have h := ((C'.copies (m.atSide y g)).map Prod.snd).map d.tag
    exact (h.aligns_left (m.aligned F hv hy g)).mono
      (by linarith only [F.season.err_lower, δ_pos n])

theorem match_of_slides (ψ : G)
    (hs : ∀ j : ℕ, 0 < j → ∀ {y : ℝ}, y ∈ window n → y + j * b.logQ v ∈ window n →
      ∀ g, C'.Slides (m.atSide y g) (m.atSide (y + j*b.logQ v) (ψ^j*g))
        (fun _ i => d.slide i (ψ^j) (ψ^j) rfl (j*b.logQ v)) (δ n)) :
    (m.up F C' hv).Match ψ := by
  intro j y hy hy' g
  rcases j.eq_zero_or_pos with rfl|hj
  · simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero, one_mul]
    exact .refl (Real.exp_nonneg _)
  let p : J × (high d n (s v) y g).Vert → d.Tag := d.tag ∘ Prod.snd
  let q : J × (high d n (s v) (y + j*b.logQ v) (ψ^j*g)).Vert → d.Tag :=
    d.tag ∘ Prod.snd
  refine ((hs j hj hy hy' g).refines.square (p := p) (q := q) (g := id)
    (fun i => by simp [p, q, Deck.tag_slide])).aligns.mono ?_
  rw [F.length, mul_one]
  linarith only [F.season.err_lower, δ_pos n]

theorem strips_of_slides (ψ : G) (σ : J → G)
    (hc : ∀ i, IsConj ψ (σ i))
    (hp : ∀ i, b.congr (chunk n) (σ i) ψ)
    (he : ∀ i, d.key (σ i) = d.key ψ)
    (hcongr : ∀ g h, d.lab g = d.lab h → b.congr n g h)
    (hs : ∀ g, C'.Slides (m.atSide (early n) g)
      (m.atSide (early n + b.logQ v) (ψ*g))
      (fun i j => d.slide j (σ i) ψ (he i) (b.logQ v)) (δ n))
    (ha : ∀ g, ∃ ε, (m.atSide (10 * early n) g).Anchor ε ∧
      56 * (C'.n * ε) ≤ δ n) :
    Nonempty (Strips F.scene v ψ) := by
  let T y g := C'.view (m.atSide y g)
  refine ⟨{
    toLift := m.up F C' hv
    J := J
    place := (T 0 1).map Prod.fst
    σ := σ
    conj := hc
    approx := hp
    both y g := (T y g).map (Prod.map id d.tag)
    fst _ g := C'.map_fst _ _
    snd _ _ := rfl
    shift := ?_
    anchor := ?_
  }⟩
  · intro g
    let f i := d.turn (σ i) ψ g (he i)
    refine ⟨f, fun i j => hcongr _ _ ?_, ?_⟩
    · exact d.lab_turn ..
    · refine ((hs g).refines.square
        (p := Prod.map id d.tag) (q := Prod.map id d.tag)
        (g := fun p => (p.1, f p.1 p.2)) ?_).mono ?_
      · rintro ⟨i,j⟩; simp [f, Deck.tag_slide]
      · rw [F.length, mul_one]
        linarith only [F.season.err_lower, δ_pos n]
  · intro g
    obtain ⟨_, hg, hg'⟩ := ha g
    exact (((C'.anchor hg).map d.tag).trans
      (m.aligned F hv F.season.window_far g)).mono
      (by linarith only [hg', F.season.err_lower, δ_pos n])

end Menu
end WeightMonodromy.Vertical
end OAI.NumberTheory.Langlands

/-!
# Vertical site

Combine an arena with a restriction diagram. Every ticket sets up a survey
desk in the same box.
-/


namespace OAI.NumberTheory.Langlands.WeightMonodromy.Vertical

open Season Incidence Restr

variable {G L K V J A : Type} [Group G] [Group L] [Group K]
  [Finite L] [Fintype J] [Fintype A]
  {C : Ac} [Abel C] [Measured C]

structure Site (b : Board G V) (k : ℕ) (c : ℝ) (n : ℕ) (P : Route J L)
    (d : Deck G L K) (s : V → ℝ) (D : Diagram C J A L) (W : World J A L) where
  Reg : Finset L → Prop
  arena : Arena b k c n P d s Reg
  valid : D.Valid W
  broad : 1 / 16 ≤ W.span
  works : Works D W id P Reg
  x : A → ℝ
  a : J → ℝ
  width : width x = P.H
  degree : W.degree a = P.d

variable {b : Board G V} {k : ℕ} {c : ℝ} {n : ℕ} {P : Route J L}
  {d : Deck G L K} {s : V → ℝ} {Reg : Finset L → Prop}
  {D : Diagram C J A L} {W : World J A L}
  (s₀ : Site b k c n P d s D W)


section

open Classical Finset

/-- Spend total degree with constant depth over a specified set. -/
def bill (P : Route J L) (S : Finset J) (i : J) : ℝ :=
  if i ∈ S then P.d / (∑ i ∈ S, P.n i) else 0

omit [Group L] [Finite L] [Fintype A] in
theorem dot_bill (h : W.n = P.n) {S} (hp : 0 < ∑ i ∈ S, P.n i) :
    W.dot (bill P S) = P.d := by
  simp only [World.dot, h, bill, mul_ite, mul_zero, ← sum_filter, filter_mem_eq_inter,
    univ_inter, ← sum_mul]
  field_simp

omit [Group L] [Finite L] [Fintype J] in
theorem bill_nonneg (hp : P.Good) (S : Finset J) : 0 ≤ bill P S := by
  intro i
  simp only [bill, Pi.zero_apply]
  split
  · exact div_nonneg hp.d_pos.le (sum_nonneg fun j _ => (hp.npos j).le)
  · exact le_rfl

theorem Arena.exists_site [Nonempty A] (h : Arena b k c n P d s Reg)
    (hv : D.Valid W) (hb : 1/16 ≤ W.span) (hw : Works D W id P Reg) :
    Nonempty (Site b k c n P d s D W) := by
  obtain ⟨j⟩ := ‹Nonempty A›
  obtain ⟨v, hv'⟩ := h.tests
  obtain ⟨r, _⟩ := h.single hv' _ (.refl _)
  refine ⟨⟨_, h, hv, hb, hw, fun i => if i = j then P.H else 0,
    -bill P r.S, by simp [Restr.width], ?_⟩⟩
  have : W.dot (bill P r.S) = P.d :=
    dot_bill hw.routed.weights.symm ((Real.exp_pos _).trans_le r.size)
  simpa [World.degree, World.dot] using this

end

namespace Site

abbrev X := D.box s₀.x s₀.a

def charts : Atlas L (Sb s₀.X) := atlas D W id P s₀.x s₀.a P.taps P.taps

include s₀ in
theorem good : P.Good := s₀.works.toGood

theorem incidence : IncidenceLaw P (len C).sb s₀.charts s₀.Reg :=
  s₀.works.incidence s₀.width s₀.degree s₀.works.taps le_rfl s₀.works.taps le_rfl

theorem width_nonneg : 0 ≤ Restr.width s₀.x := s₀.width.symm ▸ s₀.good.H_pos.le

theorem length : len C s₀.X = 1 := by
  rw [X, s₀.valid.len_box s₀.width_nonneg, s₀.width, s₀.degree]
  simpa [s₀.good.d_pos.le] using! s₀.arena.vol

variable {s' a : ℝ} (r : Ticket P d s' a)

omit [Fintype J] [Finite L] in
theorem ticket_mem {i} (hi : 0 < bill P r.S i) : i ∈ r.S := by
  by_contra hn
  simp [bill, hn] at hi

def desk : Desk D W where
  x := s₀.x
  a := s₀.a
  d := bill P r.S
  valid := s₀.valid
  width := s₀.width_nonneg
  degree := s₀.degree.symm ▸ s₀.good.d_pos.le
  nonneg := bill_nonneg s₀.good _
  dot := (dot_bill s₀.works.routed.weights.symm
    ((Real.exp_pos _).trans_le r.size)).trans s₀.degree.symm
  ordinary hi := s₀.works.routed.ordinary (r.active _ (ticket_mem r hi)).1

def cut (m : ℕ) (hm : 0 < m) : Cut (s₀.desk r) where
  e := bill P {r.spare}
  n := m
  pos := hm
  nonneg := bill_nonneg s₀.good _
  dot := (dot_bill s₀.works.routed.weights.symm
    (by simpa using s₀.good.npos r.spare)).trans s₀.degree.symm
  spare {i} hi := by
    have hne : i ≠ r.spare := fun he => r.free (he ▸ ticket_mem r hi)
    simp [bill, hne]

theorem depth_one (hs : P.d ≤ ∑ i ∈ r.S, P.n i) (i) :
    (s₀.desk r).d i ≤ 1 := by
  simp only [desk, bill]
  split
  · exact div_le_one_of_le₀ hs (s₀.good.d_pos.le.trans hs)
  · exact zero_le_one

theorem depth (i) : (s₀.desk r).d i ≤ Real.exp (2 * P.R) := by
  simp only [desk, bill]
  split
  · calc
      _ ≤ Real.exp P.R / Real.exp (-P.R) := by
        gcongr
        · exact s₀.good.d_max
        · exact r.size
      _ = _ := by rw [← Real.exp_sub, sub_neg_eq_add, two_mul]
  · exact (Real.exp_pos _).le

theorem le_taps : (s₀.desk r).d ≤ P.taps := by
  intro i
  simp only [Route.taps]
  split
  · exact (s₀.depth r i).trans (Real.exp_le_exp.mpr (by linarith [s₀.good.R_pos]))
  · rename_i h
    exact le_of_not_gt fun hi => h (r.active _ (ticket_mem r hi)).1

/-- Property at a positive-depth place, reformulated entirely on W. -/
theorem active {i} (hi : 0 < (s₀.desk r).d i) :
    1/2 ≤ W.L i ∧ ∃ φ : L,
      W.frob i = Equiv.mulLeft φ ∧ s' = orderOf (d.base φ) * W.L i ∧
        ∃ j : ℕ, 0 < j ∧ a = j * W.L i ∧ d.lab (r.σ i) = φ ^ j := by
  obtain ⟨hh, hr⟩ := r.active _ (ticket_mem r hi)
  have hf : W.frob i = P.frob i := Equiv.ext (s₀.works.routed.frob _ hh)
  rw [hf, ← s₀.works.routed.logs _ hh]
  exact hr

theorem thin_many {v} (hv : v ∈ b.tests) (t : Ticket P d (s v) (b.logQ v))
    (hs : P.d ≤ ∑ i ∈ t.S, P.n i) (g h : G) {i} (hi : 0 < (s₀.desk t).d i) :
    (layers n : ℝ)⁻¹ * (s₀.desk t).d i ≤
      δ n * (high d n (s v) (early n) g).highOrd P.H *
        (Real.exp (high d n (s v) (early n + b.logQ v) h).I.lo * W.L i) := by
  let : Finite K := Finite.of_surjective _ d.onto
  refine s₀.arena.season.thin ?_ (s₀.active t hi).1 ?_ (s₀.depth_one t hs _)
  · rw [high, Deck.lo]
    linarith [(s₀.arena.span hv).2, (s₀.arena.step hv).2]
  · rw [s₀.arena.eq_scale]
    exact (s₀.arena.season.order_band d s₀.arena.small (s₀.arena.span hv) _ _).1

theorem thin_any {v} (hv : v ∈ b.tests) (t : Ticket P d (s v) (b.logQ v)) :
    ∃ m : ℕ, 0 < m ∧ ∀ y y', y' ∈ window n → ∀ (g h : G) {i}, 0 < (s₀.desk t).d i →
      (m : ℝ)⁻¹ * (s₀.desk t).d i ≤
        δ n * (high d n (s v) y g).highOrd P.H *
          (Real.exp (high d n (s v) y' h).I.lo * W.L i) := by
  let : Finite K := Finite.of_surjective _ d.onto
  have he := E_pos n
  have hδ := δ_pos n
  let z := δ n * (E n)^3 * (Real.exp (-P.R) * (1/2))
  have hz : 0 < z := by unfold z; positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.exp (2 * P.R) / z)
  have hp : 0 < (m : ℝ) := lt_trans (by positivity) hm
  refine ⟨m, by exact_mod_cast hp, fun y y' hy' g h i hi => ?_⟩
  calc
    _ ≤ z := by
      rw [inv_mul_le_iff₀ hp]
      exact (s₀.depth t i).trans ((div_le_iff₀ hz).mp hm.le)
    _ ≤ _ := by
      have hlo := (s₀.arena.high_fit hv hy' h).lo
      have hord : E n ^ 3 ≤ (high d n (s v) y g).highOrd P.H := by
        rw [s₀.arena.eq_scale]
        exact (s₀.arena.season.order_band d s₀.arena.small (s₀.arena.span hv) _ _).1
      have := le_trans (pow_nonneg he.le _) hord
      unfold z
      gcongr
      exact (s₀.active t hi).1

end Site
end OAI.NumberTheory.Langlands.WeightMonodromy.Vertical
