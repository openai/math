module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Backdrop
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.StructuralAPI

/-!
# Building a snapshot

Peel off uniformly distributed addresses (and optionally another letter),
then snap the remainder to the mesh and move the addresses accordingly.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression
open EN FinLaw

abbrev Msg.extend {ι B : Type} {M : Lab finiteKit} (m : Msg ι B M)
    (P : Lab finiteKit) : Msg ι B (M.prod P) :=
  m.pull Prod.fst

variable {ι B : Type} [Fintype ι] [AddCommGroup B] {M : Lab finiteKit}
  {D : ALab finiteKit} {p : PatchKit ι B M}

namespace Backdrop

abbrev deck (a : Backdrop p D) (Λ : Lab finiteKit) := (Lab.ofFinite a.Address).prod Λ

/-- An address-indexed array of liftings, all of peelable size. -/
structure Cast (a : Backdrop p D) (Λ : Lab finiteKit) where
  g : a.deck Λ → G ι B
  addr z : a.Has (g z) z.1
  le z : ‖(g z).1‖ ≤ p.R

lemma exists_cast (a : Backdrop p D) (Λ : Lab finiteKit) : Nonempty (a.Cast Λ) := by
  choose y hy le using a.lift
  exact ⟨fun z => y z.1, fun z => hy _, fun z => (le _).trans (by linarith [p.msg.pos])⟩

variable {a : Backdrop p D} {Λ : Lab finiteKit}

structure Placement (c : a.Cast Λ) where
  P : Lab finiteKit
  Q : Lab finiteKit
  e : Lab.Gate (M.prod P) ((a.deck Λ).prod Q)
  r : Q → G ι B
  bit s (hs : p.m.smooth = some s) (z z' : a.deck Λ) (q : Q) :
    s.bit (e.symm (z, q)).1 = s.bit (e.symm (z', q)).1
  err : (unif (M.prod P)).expect (fun v =>
    ‖scaled p.σ ((p.m.m v.1).1 - ((c.g (e v).1).1 + (r (e v).2).1))‖) ≤ p.b.ε
  size : Real.log (Nat.card P) ≤ p.S + Real.log (Nat.card (a.deck Λ))

lemma Cast.place (c : a.Cast Λ) : Nonempty (Placement c) := by
  let := Fintype.ofFinite (a.deck Λ)
  obtain ⟨P, Q, _, e, r, h⟩ := p.msg.peel c.g c.le
  let i : Lab.Gate ((a.deck Λ).prod Q) (M.prod P) := ⟨e, trivial⟩
  refine ⟨P, Q, i.symm, r, h.bit, ?_, h.pad⟩
  rw [← map_unif_gate i, expect_map]
  simp_rw [Lab.Gate.symm_apply_apply]
  have hh := h.err
  rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, ←Nat.card_eq_fintype_card,
    ←expect_unif] at hh
  exact hh

namespace Placement

variable {c : a.Cast Λ} (t : Placement c)

abbrev msg := p.m.extend t.P

/-- Residual move in mesh. -/
def d (q : t.Q) : G ι B :=
  (snapV (p.box.mesh p.σ) (a.A (t.r q).1), (t.r q).2)

lemma exists_shift (q) : ∃ n, Cong (p.box.outer p.σ B) (p.box.node p.σ n) (t.d q) :=
  (p.box.trans_node p.pos).cover _ (mem_grid_iff.mpr (snapV_mem _ _))

def n (q) := (t.exists_shift q).choose

lemma shift (q) : Cong (p.box.outer p.σ B) (p.box.node p.σ (t.n q)) (t.d q) :=
  (t.exists_shift q).choose_spec

/-- Start by grouping in address coordinates; then apply residual move. -/
def group : Lab.Gate ((a.deck Λ).prod t.Q)
    (a.o.C.lab.prod (p.box.noise.lab.prod (Λ.prod t.Q))) where
  toEquiv := {
    toFun := fun (((i, k), l), q) => (i, k, l, q)
    invFun := fun (i, k, l, q) => (((i, k), l), q)
    left_inv _ := rfl
    right_inv _ := rfl
  }
  isMap' := trivial

def castBit (u : Λ.prod t.Q) : M :=
  (t.e.symm (((0, 0), u.1), u.2)).1

def panel : Panel ι B (M.prod t.P) where
  b := p.box
  o := a.o
  U := Λ.prod t.Q
  smooth := pullSmooth t.castBit p.m.smooth
  e := (t.e.trans t.group).trans (p.box.move p.σ a.o (t.d ∘ Prod.snd) (t.n ∘ Prod.snd))

def snapshot : Snapshot ι B (M.prod t.P) where
  p := t.panel
  A := a.A
  corrected v := a.A' (c.g (t.e v).1) + t.d (t.e v).2

lemma msg_valid : t.msg.Valid :=
  p.msg.valid.pull_unif _ FinLaw.map_unif_fst

lemma smooth : t.msg.smooth = pullSmooth t.panel.u t.panel.smooth := by
  change pullSmooth (M:=M.prod t.P) Prod.fst p.m.smooth =
    pullSmooth t.panel.u (pullSmooth t.castBit p.m.smooth)
  cases hs : p.m.smooth with
  | none => rfl
  | some s =>
    suffices s.bit ∘ Prod.fst = (s.bit ∘ t.castBit) ∘ t.panel.u from
      congrArg (fun b => some (Smooth.mk s.axis s.scale b)) this
    funext v
    change s.bit v.1 = s.bit (t.e.symm (((0, 0), (t.e v).1.2), (t.e v).2)).1
    rw [←t.bit s hs (t.e v).1]
    simp

lemma valid : t.panel.Valid (t.snapshot.msg t.msg) a.mark where
  msg := ⟨p.pos, t.msg_valid.fair⟩
  mark := a.valid
  le := a.le
  model := a.model
  addr v := (c.addr (t.e v).1).move a.model.toValid (t.shift _)
  smooth := t.smooth
  supports := p.box.supports_pull p.supports _

lemma close : t.snapshot.discrepancy t.msg ≤ 3 * p.b.δ := by
  let g (v : M.prod t.P) :=
    (p.m.m v.1).1 - ((c.g (t.e v).1).1 + (t.r (t.e v).2).1)
  have hev : (unif _).expect (fun v => p.b.δ + 2 * ‖scaled p.σ (g v)‖) ≤ 3 * p.b.δ := by
    rw [expect_add, expect_const, expect_const_mul]
    have h : (unif _).expect (fun v => ‖scaled p.σ (g v)‖) ≤ p.b.δ :=
      t.err.trans p.b.ε_le
    linarith
  refine le_trans (expect_mono _ (fun v _ => ?_)) hev
  change ‖scaled p.σ (a.A (c.g (t.e v).1).1 + (t.d (t.e v).2).1 - a.A (p.m.m v.1).1)‖ ≤ _
  have eq : a.A (c.g (t.e v).1).1 + (t.d (t.e v).2).1 - a.A (p.m.m v.1).1 =
      ((t.d (t.e v).2).1 - a.A (t.r (t.e v).2).1) - a.A (g v) := by
    rw [show a.A (g v) = _ from map_sub a.A _ _, map_add]
    abel
  rw [eq, scaled_sub]
  exact (norm_sub_le ..).trans (add_le_add
    (snapV_close p.pos (p.box.mesh_pos p.pos) p.b.δ_pos.le p.mesh_le _)
    ((a.near.upper _).trans (mul_le_mul_of_nonneg_right (by linarith [p.b.δ_le]) (norm_nonneg _))))

lemma accurate : t.snapshot.Accurate t.msg a.J p.b where
  msg := t.msg_valid
  mark := a.pm.mark
  panel := t.valid
  square := p.squares
  box := p.good
  near := a.near
  dim := p.dim.trans (by nlinarith [p.b.one])
  close := t.close.trans
    (mul_le_mul_of_nonneg_right (by linarith [p.b.lower]) p.b.δ_pos.le)
  small := p.fits.small

lemma log_pad [Subsingleton B] [Subsingleton Λ] :
    Real.log (Nat.card t.P) ≤ p.S ^ 6 := by
  apply t.size.trans
  have card : Nat.card (a.deck Λ) = Nat.card a.Address := by
    change Nat.card (a.Address × Λ) = _
    rw [Nat.card_prod, show Nat.card Λ = 1 from Nat.card_unique, mul_one]
  rw [card, pow_succ]
  have s := p.msg.size
  have s1 : 1 ≤ p.S := by linarith
  have lt : p.S ≤ p.S ^ 5 := by simpa using pow_le_pow_right₀ s1 (show 1 ≤ 5 from by decide)
  nlinarith [a.log_card]


/-- Formula for corrected message in final coordinates. -/
lemma corrected_inv (i : a.o.C) (k : p.box.Noise) (l : Λ) (q : t.Q) :
    t.snapshot.corrected (t.panel.e.symm (i, k, l, q)) =
    a.A' (c.g ((i - a.o.q (p.box.adjust p.σ (t.d q) (k + t.n q) k), k + t.n q), l)) + t.d q := by
  let z : a.deck Λ :=
    ((i - a.o.q (p.box.adjust p.σ (t.d q) (k + t.n q) k), k + t.n q), l)
  change a.A' (c.g (t.e (t.e.symm (z, q))).1) + t.d (t.e (t.e.symm (z, q))).2 = _
  rw [Lab.Gate.apply_symm_apply]

end Placement
end Backdrop

/-- A snapshot with modest pad cost, for the base approximation. -/
structure Shot (m : Msg ι B M) (J : Mark ι B D) (b : Budget) (S : ℝ) where
  P : Lab finiteKit
  s : Snapshot ι B (M.prod P)
  accurate : s.Accurate (m.extend P) J b
  close : s.discrepancy (m.extend P) ≤ 3 * b.δ
  msg : m.Valid
  dim : (Nat.card ι : ℝ) ≤ b.L
  pad : Real.log (Nat.card P) ≤ S ^ 6
  size : Real.log (Nat.card (M.prod P)) ≤ b.L ^ 16

lemma Patch.shot [Subsingleton B] {m : Msg ι B M} {J : Mark ι B D}
    {b : Budget} {R S : ℝ} (h : Patch m J R S b.ε)
    (size : S ≤ b.L) (fit : b.Fits) : Nonempty (Shot m J b S) := by
  let p : PatchKit ι B M := ⟨b, fit, m, R, S, h.msg, size, 1, b.k.pos⟩
  obtain ⟨a, hJ⟩ := p.backdrop J h.mark
  rw [←hJ]
  let unit := Lab.ofFinite Unit
  have : Subsingleton unit := inferInstanceAs (Subsingleton Unit)
  obtain ⟨c⟩ := a.exists_cast unit
  obtain ⟨t⟩ := c.place
  refine ⟨t.P, t.snapshot, t.accurate, t.close, h.msg.valid, p.dim, t.log_pad, ?_⟩
  change Real.log (Nat.card (M × t.P)) ≤ _
  rw [Nat.card_prod, Nat.cast_mul, Real.log_mul
    (Nat.cast_pos.mpr Nat.card_pos).ne' (Nat.cast_pos.mpr Nat.card_pos).ne']
  refine (add_le_add (h.msg.log_msg.trans size) (t.log_pad.trans
    (pow_le_pow_left₀ (by linarith [p.msg.size]) size _))).trans ?_
  apply le_trans _ (pow_le_pow_right₀ b.one (show 6 + 1 ≤ 16 from by decide))
  rw [pow_succ _ 6]
  have lt : b.L ≤ b.L ^ 6 := by simpa using pow_le_pow_right₀ b.one (show 1 ≤ 6 from by decide)
  nlinarith [b.lower]

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
