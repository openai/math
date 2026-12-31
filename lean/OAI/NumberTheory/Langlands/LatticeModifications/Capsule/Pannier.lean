module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.WindowSup
public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Inbox

/-!
Common format for a sparse sample of offers. `bid` is the sup of
window bills, at word-dependent fee. Constant height equal to window
gives ordinary rank.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Capsule
open Ordinary Filter Topology
open scoped Ac

variable [GenericKit.{0}]
variable {I : Type} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)] {X : I → Type}
variable (c : Capsule C X) (U : UFrame I) (t : ℕ → ∀ i, X i → Prop) (r : ℝ) (d : I → ℝ)

structure Pannier (Y : Type*) where
  n : ℕ
  x : Fin n → Y

namespace Pannier

open CategoryTheory.Langlands

instance {Y : Type*} : Nonempty (Pannier Y) := ⟨⟨0,Fin.elim0⟩⟩

def Good (p s : ℝ) (B : ℝ) {Y : Type*} (P : Y → Prop) (l : Pannier Y) : Prop :=
  (∀ j, P (l.x j)) ∧ l.n * p ≤ B * s

def join {Y : Type*} {β : Type*} [SemilatticeSup β] [OrderBot β]
    (l : Pannier Y) (f : Y → β) : β :=
  Finset.univ.sup (fun j => f (l.x j))

section
variable {Y : Type*} {D : Ac.{0}} [Abel D] [TauDepth D] [Measured D] [LengthComplete D]
variable {A : FB D} (l : Pannier Y) (cut : Y → Sb (gen D A))

def bid (d : ℝ) (a : Y → ℝ) : Sb (win d A) :=
  l.join (fun y => genTail d (a y) (cut y))

lemma bid_max (d : ℝ) : l.bid cut d (fun _ => d) = l.join (fun y => genRed d (cut y)) := by
  unfold bid
  simp only [genTail_of_ge le_rfl]

lemma bid_max_le {d : ℝ} (hd : 0 ≤ d) : rk (l.bid cut d (fun _ => d)) ≤ d * rk (l.join cut) := by
  rw [bid_max]
  exact _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.rk_sup_genRed_le _ _ hd

lemma bid_max_limit :
    Tendsto (fun d => rk (l.bid cut d (fun _ => d)) / d) atTop (𝓝 (rk (l.join cut))) := by
  simp_rw [bid_max]
  exact _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.tendsto_rk_sup_genRed _ _

end
end Pannier

abbrev admissiblePan (n : ℕ) (B : ℝ) (i : I) :=
  Pannier.Good (c.mass i) (c.unit i) B (t n i)

lemma upper_pannier :
    Upper U c.mass c.unit r (c.inbox t) ↔
      ∀ n, ∀ B > 0, ∀ ε > 0, ∀ᶠ i in U.f, ∀ l, c.admissiblePan t n B i l →
        rk (l.join (c.cut i)) ≤ (r+ε)*c.unit i := by
  refine ⟨fun h n B hB ε he => (h n B hB ε he).mono fun i hi l hl =>
    hi _ _ (fun j => ⟨_,hl.1 j,rfl⟩) hl.2, ?_⟩
  intro h n B hB ε he
  filter_upwards [h n B hB ε he] with i hi N R hR budget
  choose x hx eq using hR
  obtain rfl := funext eq
  exact hi ⟨N,x⟩ ⟨hx,budget⟩

lemma lower_pannier :
    Lower U c.mass c.unit r (c.inbox t) ↔
      ∀ ε > 0, ∃ n, ∃ B > 0, ∀ᶠ i in U.f, ∃ l, c.admissiblePan t n B i l ∧
        (r-ε)*c.unit i ≤ rk (l.join (c.cut i)) := by
  constructor
  · intro h ε he
    obtain ⟨n,B,hB,h⟩ := h ε he
    refine ⟨n,B,hB,h.mono ?_⟩
    rintro i ⟨N,R,hR,budget,s⟩
    choose x hx eq using hR
    obtain rfl := funext eq
    exact ⟨⟨N,x⟩, ⟨hx,budget⟩, s⟩
  · intro h ε he
    obtain ⟨n,B,hB,h⟩ := h ε he
    refine ⟨n,B,hB,h.mono ?_⟩
    rintro i ⟨l,hl,s⟩
    exact ⟨_,_, (fun j => ⟨_,hl.1 j,rfl⟩), hl.2, s⟩

lemma upper_width
    (h : ∀ n, ∀ B > 0, ∀ ε > 0, ∀ (l : ∀ i, Pannier (X i)) (d : I → ℝ),
      (∀ᶠ i in U.f, c.admissiblePan t n B i (l i)) → (∀ i, 1 ≤ d i) →
      ∀ᶠ i in U.f, rk ((l i).bid (c.cut i) (d i) (fun _ => d i)) / d i ≤ (r+ε)*c.unit i) :
    Upper U c.mass c.unit r (c.inbox t) := by
  rw [upper_pannier]
  intro n B hB ε he
  apply U.eventually_forall.mpr
  intro l
  rcases U.ultra.eventually_or.mp
    (Eventually.of_forall (fun i => em (c.admissiblePan t n B i (l i)))) with a|b
  · have : Nonempty {d : ℝ // 1 ≤ d} := ⟨1,le_rfl⟩
    have all : ∀ᶠ i in U.f, ∀ d : {d : ℝ // 1 ≤ d},
        rk ((l i).bid (c.cut i) d.val (fun _ => d.val)) / d.val ≤ (r+ε)*c.unit i :=
      U.eventually_forall.mpr fun d =>
        h n B hB ε he l (fun i => (d i).val) a (fun i => (d i).prop)
    exact all.mono fun i hi _ => le_of_tendsto ((l i).bid_max_limit (c.cut i))
      ((eventually_ge_atTop (1:ℝ)).mono fun d hd => hi ⟨_,hd⟩)
  · exact b.mono fun _ h k => (h k).elim

end OAI.NumberTheory.Langlands.LatticeModifications.Capsule
