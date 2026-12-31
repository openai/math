module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Orchard.Workshop.Full
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Orchard.Prices

/-!
# Cubes with missing first layers

The static axis lowers prices by d. The missing vertex still
has local positivity over d. Perturb as follows:

* obtain n polished increments limited by a small multiple of d
* subtract n times that budget on both floors before adding
  increments: weak curvature thanks to local positivity and
  a supported fee discount off d; compensate by scalar
* over d small, reach static balance by a final clipping move.

-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pillar

namespace Orchard.Workshop
open Cube Prices
variable {σ : Type} {O : Orchard σ} {W : Workshop O}

/-- Height floor before perturbing. Here H is the base shape,
B b the base price. -/
def deck (H : σ → ℝ) (B : Bool → O.Fee) (e : O.Note) (n : ℕ) (t : ℝ) :=
  tile O.native ⊤ ⊤ t 2
    (fun v : Vtx (n+1) => H + level (back v) • e.x)
    (fun v => B (v 0) + level (back v) • e.a)
    (fun i => if i = 0 then none else some e)

variable {n : ℕ} {H : σ → ℝ} {B : Bool → O.Fee} {d : O.Fee} {e : O.Note}

structure Rungs (W : Workshop O) (H : σ → ℝ) (B : Bool → O.Fee)
    (d : O.Fee) (e : O.Note) (n : ℕ) : Prop where
  axis : O.Live e.x e.a
  dim : O.dim < n
  gate : W.gate d
  drop : B true + d = B false
  rich : W.rich d e.x e.a
  protect (b) : ∀ᶠ u in 𝓝 (0 : ℝ), W.shade d H (B b - u • d)
  live (b k) : 1 ≤ k → k ≤ n →
    O.Live (H + k • e.x) (B b + k • e.a)

namespace Rungs
variable {ε : ℝ}

structure Strokes (r : Rungs W H B d e n) (ε : ℝ) where
  c : ℝ
  gate : W.gate (bead O c)
  pos : 0 < c
  small : c ≤ ε/2
  u : ℝ
  pu : 0 < u
  tiny : u • d ≤ bead O c
  shade (b) : W.shade d H (B b - u • d)
  P : W.Polish d e.x e.a c (u/n) n

lemma Strokes.exists' (r : Rungs W H B d e n) (w : W.Ready) (h : 0 < ε) :
    Nonempty (r.Strokes ε) := by
  obtain ⟨c, g, p, s⟩ := w.small (half_pos h)
  obtain ⟨k, _, hk⟩ := w.bounded (w.gate_mem r.gate)
  have t : ∀ᶠ u in 𝓝 (0 : ℝ), u * k < c :=
    (continuous_id.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simpa using p))
  obtain ⟨u, hu, h', sh⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
    ((t.and (eventually_all.mpr r.protect)).filter_mono nhdsWithin_le_nhds)).exists
  change 0 < u at hu
  obtain ⟨P⟩ := w.polish r.gate r.rich p
    (div_pos hu (Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt r.dim))) r.dim
  exact ⟨⟨c, g, p, s, u, hu, fun x =>
    le_trans (mul_le_mul_of_nonneg_left (hk x) hu.le) h'.le, sh, P⟩⟩

namespace Strokes
variable {r : Rungs W H B d e n} (F : r.Strokes ε) (w : W.Ready)

def cut (b : Bool) (s : Vtx n) :=
  B b - F.u • d + load s F.P.fee

def pen (b : Bool) (s : Vtx n) :=
  F.cut b s + (if b then clip d F.c else 0) + bead O F.c

lemma lower (b s) :
    B b + level s • e.a ≤ F.cut b s + F.u • d := by
  rw [cut, add_right_comm, sub_add_cancel]
  exact add_le_add le_rfl (load_mono F.P.le s)

include w in
lemma upper (b s) :
    F.cut b s ≤ B b + level s • e.a := by
  have npos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt r.dim)
  have h := load_bound (smul_nonneg (div_pos F.pu npos).le
    (w.gate_nonneg r.gate)) F.P.bound s
  have eq : n • ((F.u/n) • d) = F.u • d := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_div_cancel₀ _ npos.ne']
  rw [eq] at h
  refine (add_le_add le_rfl h).trans ?_
  rw [← add_assoc, add_right_comm, sub_add_cancel]

lemma cut_drop (s) : F.cut true s + d = F.cut false s := by
  rw [cut, cut, ← r.drop]
  abel

include w in
lemma close (b s) :
    B b + level s • e.a ≤ F.pen b s ∧
    F.pen b s ≤ addC (B b + level s • e.a) ε := by
  have h : 0 ≤ (if b then clip d F.c else 0) ∧
      (if b then clip d F.c else 0) ≤ bead O F.c := by
    split
    · exact ⟨clip_nonneg (w.gate_nonneg r.gate) F.pos.le, clip_small _ _⟩
    · exact ⟨le_rfl, fun _ => F.pos.le⟩
  constructor
  · exact (F.lower b s).trans <| add_le_add (le_add_of_nonneg_right h.1) F.tiny
  · refine (add_le_add (add_le_add (F.upper w b s) h.2) le_rfl).trans ?_
    rw [add_assoc]
    intro x
    refine add_le_add le_rfl ?_
    exact (add_le_add F.small F.small).trans (add_halves ε).le

include w in
lemma weak (b s) (hs : 1 ≤ level s) :
    O.weak (H + level s • e.x) (F.pen b s) := by
  have cut (i) : O.weak (H + level s • e.x) (F.cut i s) :=
    w.shade_finish r.gate
      (w.shade_add r.gate (F.shade i) (load_weak w.toSound F.P.weak s))
      (r.live i _ hs (by have := level_add_codim s; omega)).weak
      (F.upper w i s) (F.lower i s)
  rw [pen]
  refine w.weak_shift ?_ _
  cases b
  · simpa using cut false
  · exact w.rebate r.gate F.gate (cut true) (F.cut_drop s |>.symm ▸ cut false)

lemma pen_drop (s) : F.pen true s - F.pen false s = clip d F.c - d := by
  rw [pen, pen, ← F.cut_drop]
  simp only [↓reduceIte, Bool.false_eq_true]
  abel

lemma pen_step {s t} {j} (h : Cube.Step s t j) (b) :
    F.pen b t = F.pen b s + F.P.fee j := by
  rw [pen, pen, cut, cut, load_step h]
  abel

include w in
def move : W.Move O.native ⊤ 2
    (fun v : Vtx (n+1) => H + level (back v) • e.x)
    (fun v => B (v 0) + level (back v) • e.a)
    (fun i => if i = 0 then none else some e) ε where
  b v := F.pen (v 0) (back v)
  ax := Fin.cases none (fun j => some ⟨e.x, F.P.fee j⟩)
  g := Fin.cases (gap d F.c) F.P.g
  gate := Fin.cases (w.gap_gate r.gate F.gate) F.P.gate
  cover x := by
    rcases lt_or_ge (d x) F.c with lt|le
    · exact ⟨0, gap_pos.mpr lt⟩
    · obtain ⟨j, hj⟩ := F.P.cover x le
      exact ⟨j.succ, hj⟩
  close v _ := F.close w _ _
  weak v hv := F.weak w _ _ (back_pos hv).1
  raise i := by
    cases i using Fin.cases
    · rw [ite_eq_left rfl]; trivial
    · rename_i j
      rw [ite_eq_right j.succ_ne_zero]
      have m := w.mem (F.P.weak j)
      exact ⟨rfl, F.P.le j,
        ⟨⟨r.axis.wide, r.axis.valid.up m (F.P.le j), F.P.weak j⟩, w.bounded m⟩⟩
  along v t i h _ := by
    cases i using Fin.cases
    · rw [back_eq h, h.src, h.tgt, sub_self, F.pen_drop]
      refine ⟨⟨rfl, sub_nonpos.mp ?_⟩, w.gap_quiet r.gate F.gate, ?_⟩
      · rw [F.pen_drop]
        exact sub_nonpos.mpr (clip_le _ _)
      intro _ x hx
      symm
      rw [← sub_eq_zero]
      have eq := congrFun (F.pen_drop (back v)) x
      exact eq.trans (sub_eq_zero.mpr (clip_eq hx))
    · rename_i j
      rw [h.same _ (Ne.symm j.succ_ne_zero), F.pen_step (back_step h),
        (back_step h).edge.level, succ_nsmul, ← add_assoc,
        add_sub_cancel_left, add_sub_cancel_left]
      exact ⟨⟨rfl, add_sub_cancel_left ..⟩, F.P.quiet j, by simp⟩

end Strokes

lemma win (r : Rungs W H B d e n) (w : W.Ready) {t} (pt : 0 < t) :
    (deck H B e n t).Pairable := by
  have live (v : Vtx (n+1)) (h : 2 ≤ level v) :=
    r.live (v 0) _ (back_pos h).1 (back_pos h).2
  refine pairable W _ _ _ _ _ _ _ _ w pt (Nat.succ_pos _) live
    (fun v h => w.bounded (w.toSound.shift_mem (live v h).mem _)) ?_ ?_
  · intro v u i h _
    cases i using Fin.cases
    · rw [back_eq h, h.src, h.tgt, ← r.drop, ite_eq_left rfl]
      exact ⟨rfl, add_le_add (le_add_of_nonneg_right (w.gate_nonneg r.gate)) le_rfl⟩
    · rename_i j
      rw [ite_eq_right j.succ_ne_zero, h.same _ (Ne.symm j.succ_ne_zero),
        (back_step h).edge.level, succ_nsmul, succ_nsmul, ← add_assoc, ← add_assoc]
      exact ⟨rfl, add_sub_cancel_left ..⟩
  · intro ε h
    obtain ⟨F⟩ := Strokes.exists' r w h
    exact ⟨F.move w⟩

end Rungs
end Orchard.Workshop
end OAI.NumberTheory.Langlands.LatticeModifications.Pillar
