module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Turnstile
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Reports
import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Cash.Light
import Mathlib.Tactic.Linarith

/-!
# Coin microscope

Once a coin has been turned, its horizontal price on the ordinary wires is
that of a fixed reader. Pointwise comparison and economic tests imply the
required estimates of coin effects (including the strip iso-price test).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Annual
open PIT Supply Filter
open scoped Ac Topology

variable {I σ H : Type} [AddCommGroup H] {M : Machine I}
variable {s : Station I} {p : Lamps M} {O : Orchard σ} {q : Annual s p O H}
variable {A B Y : I → Tokens} {m : I → Marker} {h j : H} {a b : O.Fee}

section
variable {C : Ac} [Abel C] [Measured C] {X Z : C}

private lemma mono_cost (A B : Sb X) (d : Sb Z) (f : Mor X Z) :
    gap (A ⊓ f.pull d) B + gap (f.push A) d ≤ gap A B + gap (f.push B) d := by
  rw [Mor.gap_gc,Mor.gap_gc]
  have l := gap_mono_left (inf_le_right (a := A) (b := B)) (f.pull d)
  rw [gap,gap] at l
  rw [gap,gap,gap,gap,inf_right_comm]
  linarith

private lemma epi_cost (X C D : Sb Z) :
    gap C (X ⊔ D) + gap X D ≤ gap C D + gap X C := by
  have l := gap_anti_right (le_sup_left (a := C) (b := D)) X
  simp only [gap_eq] at *
  rw [sup_left_comm]
  linarith
end

private lemma closes {U : UFrame I} {c : Cash U} {x y z t : I → ℝ} {r u : ℝ}
    (nn : ∀ i, 0 ≤ x i)
    (k : ∀ᶠ i in U.f, x i + y i ≤ z i + t i)
    (lo : c.min u y) (hi : c.pays z r) (l : r ≤ u)
    (sm : c.pays t 0) : c.pays x 0 := by
  have add := Tendsto.add hi sm
  rw [add_zero] at add
  rw [Cash.pays,tendsto_order]
  refine ⟨fun b h => c.pos.mono fun i p => h.trans_le (div_nonneg (nn i) p.le), ?_⟩
  intro b h
  filter_upwards [c.pos,k,lo _ (half_pos h),add.eventually (gt_mem_nhds
    (lt_add_of_pos_right r (half_pos h)))] with i p g e q
  have v := div_le_div_of_nonneg_right g p.le
  rw [add_div,add_div] at v
  change _ < r + b/2 at q
  linarith

lemma incl_gap {X : Battery M} {F L : ∀ i, (p i).Cut (X i)} :
    q.Incl m F L ↔ (q.cash m).pays (fun i => gap (F i) (L i)) 0 := by
  simp only [gap_eq]; exact Iff.rfl

abbrev walkCost (q : Annual s p O H) (g : Coins M Y) (h j : H) (A B) (a c : O.Fee) (i : I) :=
  gap ((stages p g i (A i) (B i)).push (q.shelf h A a i)) (q.shelf (h+j) B c i)

variable {g : Coins M Y} {x : Button M Y}

structure Spent (q : Annual s p O H) (g : Coins M Y) (j : H) (b : O.Fee)
    (h : H) (A B : I → Tokens) (m : I → Marker) : Prop where
  pays (a : O.Fee) : O.Valid a → O.Valid (a+b) →
    (q.cash m).pays (q.walkCost g h j A B a (a+b)) 0
  high (a : O.Fee) : O.Live (q.z h A) a → O.Live (q.z (h+j) B) (a+b) →
    (q.cash m).min (q.W * O.gross (q.z h A)) (q.walkCost g h j A B a (addC (a+b) q.W))

theorem Ready.length_gap (r : q.Ready) (z : q.Post h A m) (l : O.Live (q.z h A) a) :
    (q.cash m).pays (fun i => gap (q.shelf h A a i) (q.shelf h A (addC a q.W) i))
      (q.W * O.gross (q.z h A)) := by
  simp only [gap_eq]
  exact r.lengths z l r.window

lemma spent_mic (r : q.Ready) (w : q.Spent g j b h A B m)
    (z : q.Post h A m) (z' : q.Post (h+j) B m) : q.CoinMic g j b h A B m where
  carry _ ha hb :=
    ble_of_incl (X := q.wire B) r.toValid (incl_gap.mpr (w.pays _ ha hb))
  mono a ha hb := by
    apply ble_of_incl (X := q.wire A) r.toValid
    rw [incl_gap]
    have e : addC a q.W + b = addC (a+b) q.W := add_right_comm ..
    have k := w.pays _ (ha.valid.shift r.sound r.window.le)
      (e.symm ▸ hb.valid.shift r.sound r.window.le)
    rw [e] at k
    exact closes (fun _ => gap_nonneg ..) (.of_forall fun _ => mono_cost ..)
      (w.high _ ha hb) (r.length_gap z ha) le_rfl k
  epi a ha hb le := by
    apply ble_of_incl (X := q.wire B) r.toValid
    rw [incl_gap]
    exact closes (fun _ => gap_nonneg ..) (.of_forall fun _ => epi_cost ..)
      (w.high _ ha hb) (r.length_gap z' hb) (mul_le_mul_of_nonneg_left le r.window.le)
      (w.pays _ ha.valid hb.valid)

lemma from_seal (r : q.Ready) (z : q.Post h A m) (z' : q.Post (h+j) B m)
    (sec : ∀ᶠ i in s.U.f, Lamp.Seal (q.lit i) (g i) (x i))
    (e : q.Clears x j b h A B m) : q.Spent g j b h A B m := by
  have id (a c) (ha : O.Valid a) (hc : O.Valid c) :
      q.walkCost g h j A B a c =ᶠ[s.U.f] q.cost x j h A B a c := by
    filter_upwards [(r.stock _ _ _ z).free _ ha, (r.stock _ _ _ z').free _ hc,sec]
      with i f f' k
    exact k f f' ((M.book i).mul (A i) _ (B i))
  constructor
  · intro a ha hb
    apply (e.carry _ ha hb).congr'
    filter_upwards [id _ _ ha hb] with i t
    rw [t]
  · intro a ha hb ε d
    filter_upwards [id _ _ ha.valid (hb.valid.shift r.sound r.window.le),
      e.mono _ ha hb q.W r.window ε d] with i t k
    rwa [t]

theorem Ready.mic (r : q.Ready) {D E : Battery M}
    {t : ∀ i, Mor (D i) (M.V i (Y i) ⊗ₒ E i)}
    (fl : ∀ᶠ i in s.U.f, (q.G i).Floats (E i))
    (turn : ∀ᶠ i in s.U.f, TurnedVia (g i) (t i))
    (trusted : ∀ x : Button M Y, (∀ᶠ i in s.U.f, (q.G i).Reads (E i) (t i) (x i)) →
      q.Earns x j b)
    (z : q.Post h A m) (z' : q.Post (h+j) B m) (l : Later s A Y B m) :
    q.CoinMic g j b h A B m := by
  have : ∀ i, Nonempty (Spigot (M.V i (Y i))) := fun i => ⟨⟨M.V i (Y i),0⟩⟩
  have w : ∀ᶠ i in s.U.f, ∃ x, (q.G i).Reads (E i) (t i) x ∧ Lamp.Seal (q.lit i) (g i) x := by
    filter_upwards [r.good,fl,turn] with i h a b using Lamp.issue_seal h.rich (q.lit i) b a
  obtain ⟨x,k⟩ := s.U.eventually_exists.mp w
  have e := (trusted x (k.mono fun _ h => h.1)).clears _ _ _ _ z z' l
  exact spent_mic r (from_seal r z z' (k.mono fun _ h => h.2) e) z z'

/-! ## Additional ledger result: height bound -/

section
variable {P Q R : Plate p}

lemma Goes.trans (a : q.Goes A m P Q) (b : q.Goes A m Q R) : q.Goes A m P R :=
  incl_gap.mpr (Cash.Light.trans (incl_gap.mp a) (incl_gap.mp b))

lemma Goes.push (a : q.Goes A m P Q) (d : Scalars p) : q.Goes A m (P.push d) (Q.push d) :=
  incl_gap.mpr (Cash.Light.push (incl_gap.mp a) (fun i => (d i).app _))

def blizzard (p : Lamps M) (n : ℕ) := blanket p (fun _ => n)

lemma blizzard_zero : blizzard p 0 = ⊤ := by
  funext i A
  change (aid _).range = ⊤
  simp

lemma blizzard_succ (n) : blizzard p (n+1) = (blizzard p n).push p.τ := by
  funext i A
  exact Mor.range_seq _ _

theorem Ready.snowed (r : q.Ready) (w : q.Whole) (z : q.Post 0 A m) (n : ℕ) :
    q.Goes A m (blizzard p n) (q.plate 0 (addC 0 (n*q.W))) := by
  induction n with
  | zero => rw [Nat.cast_zero,zero_mul,blizzard_zero,Orchard.addC_zero]; exact w.start z
  | succ n ih =>
    rw [blizzard_succ, Nat.cast_succ, add_mul, one_mul, Orchard.addC_add]
    exact (ih.push _).trans ((r.stock _ _ _ z).kill _
      (Orchard.Valid.zero.shift r.sound (mul_nonneg n.cast_nonneg r.window.le)))

/-- Any coupon fee is bounded; high enough fixed power of τ lies under it. -/
theorem Ready.roofed (r : q.Ready) (w : q.Whole) : q.Roofed := by
  intro a ha
  obtain ⟨b,_,hb⟩ := r.sound.bounded ha.mem
  obtain ⟨n,t⟩ := exists_nat_gt (b/q.W)
  have hn := Orchard.Valid.zero.shift r.sound (mul_nonneg n.cast_nonneg r.window.le)
  exact ⟨n,fun _ _ z => (r.snowed w z n).trans (r.award z ha hn fun i =>
    (hb i).trans (((div_lt_iff₀ r.window).mp t).le.trans_eq (zero_add _).symm))⟩
end
end OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Annual
