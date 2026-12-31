module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Venue
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Anchor
import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.HeatWire
import OAI.NumberTheory.Langlands.FlagOps
import OAI.Analysis.Langlands.Growth.Tropical

/-!
# Deep readings to square grid

One frame at a time. Approximation tables called drafts; allow
pixelwise variations in the read directions. Use the positive anchor
for horizontal rows and negative anchor for vertical columns (add
joint thermal).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular

open Real Tiles Tiles.Stage

variable {K : Sky} {S : Static} {c : Tempo} {n : ℕ} [NeZero n]

def Frame.Draft (f : Frame c K) (F : Surface K S) (C : Climate S) (s : Side)
    (a : ℕ) (spool : Alphabet) {D : Alphabet}
    (read : (Fin c.r → ℝ) → Port D (Square.both c.r n)) : Prop :=
  ∀ (b : Band), FitsBand c.T b → ∀ R, Radius c R →
    ∃ x : f.Pane s b → S.Flag ((Square.both c.r n).prod spool),
      Proxy (F.fee _) ((f.pix s b).paint F x) R (b.vol s * c.rate b R ^ 20000)
        (c.M ^ 20000 * (√(c.T / log n) + R⁻¹)) ∧
      ∀ i d, (∀ j, |d j - f.v _ _ i j| ≤ 1 / (n:ℝ)) →
        dist (S.run (.left _ spool) (C.tag (read d) (1/√(log n)))) (x i)
            ≤ a * √(c.T / log n)

variable {F : Surface K S} {C : Climate S} {f : Frame c K} {a : ℕ}

lemma Frame.Draft.extend {s : Side} {A B D : Alphabet}
    {read : (Fin c.r → ℝ) → Port D (Square.both c.r n)}
    (h : f.Draft F C s a A read) (hs : F.SlotLaw) (q : Port A B) :
    f.Draft F C s a B read := by
  intro b hb R hr
  obtain ⟨x,hx,hd⟩ := h b hb R hr
  refine ⟨fun i ↦ S.run (.prod (.refl _) q) (x i), ?_, ?_⟩
  · rw [Pixel.paint_run _ hs]
    exact hx.run _
  · intro i d hj
    have he : Port.left (Square.both c.r n) B = (.trans (.left _ A) (.prod (.refl _) q)) := by
      simp
    rw [he, Rack.run_trans, Rack.dist_run]
    exact hd _ _ hj

structure Bridge (F : Surface K S) (C : Climate S) (f : Frame c K) (a n : ℕ) : Prop
    extends Setup F C f where
  deep : f.Deep F C
  red : Reduction c.k c.r a
  lo : a*c.T ≤ log n
  hi : log n ≤ exp c.T

namespace Bridge

variable (h : Bridge F C f a n)
include h

omit [NeZero n] in
lemma one : 1 ≤ log n :=
  calc
    _ ≤ a*c.T := one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.one_le_of_lt h.red.larger)
      h.big.T_one
    _ ≤ _ := h.lo

omit [NeZero n] in
private lemma err (p : c.Plan) (hle : log n ≤ 2 * log p.N) :
    p.error ≤ 2 * √(c.T / log n) := by
  tropical unfold [Tempo.Plan.error] [h.one, hle, h.big.Tpos, p.log_N_pos h.big.T_one]

lemma positive : ∃ spool, f.Draft F C f.positive a spool (Square.row n) := by
  obtain ⟨D,hD,rg,hle,easy,prep⟩ := h.red.positive h.big.T_one n n 1
    ⟨h.lo,h.hi,h.lo,by decide,by simpa using h.hi⟩
  let p := h.big.plan rg
  let θ := fun _ : Fin 1 ↦ (1:ℝ)
  have hθ (j) : n * |θ j| ≤ n * exp c.T :=
    mul_le_mul_of_nonneg_left (by simpa [θ] using one_le_exp h.big.Tpos.le) (by positivity)
  obtain ⟨O,B,bulk,read⟩ := h.deep.positive p rg
  obtain ⟨A,q,dist⟩ := prep O B bulk
  refine ⟨A, fun b hb R hr ↦ ?_⟩
  obtain ⟨offset,pr⟩ := read θ (fun j ↦ easy _ (hθ j)) b hb R hr
  let x i := C.tag (Stage.read p.n p.N (f.v f.positive b i) θ O (offset i)) p.u
  let last := Square.shrink (n := n) (r := c.r) |>.prod (.refl A)
  refine ⟨fun i ↦ S.run last (S.run q (S.run (.left _ B) (x i))), ?_, ?_⟩
  · erw [Pixel.paint_run _ h.toSetup.slot, Pixel.paint_run _ h.toSetup.slot,
      Pixel.paint_run _ h.toSetup.slot]
    unfold Frame.Reads Frame.Target at pr
    refine ((pr.run q).run last).mono (by linarith [hr.pos]) ?_ ?_
    · tropical [h.big.finance hb.toGood f.positive hr.pos.le]
    · tropical [h.err p hle, hr.pos, h.big.start, p.error_pos h.big.T_one]

  · intro i d hi
    have comm : Square.shrink.trans (.left (Square.both c.r n) A) =
        (Port.left _ A).trans last := (Port.left_prod ..).symm
    rw [Square.tag_row h.ready.climate d (by positivity), ← Rack.run_trans, comm,
      Rack.run_trans, Rack.dist_run]
    have comp := dist h.ready.climate d _ hi θ hθ (offset i)
    rw [Climate.tag_trans, Climate.tag_trans, Rack.run_trans] at comp
    simp only [Nat.cast_one, one_mul] at comp
    have e : p.u = 1 / √(log D) := by simp [Tempo.Plan.u,p,Tempo.Big.plan]
    unfold x
    rw [e]
    exact comp

private lemma tail : Tail (C.thermal (Square.both c.r n) (1/√(log n))) c.M := by
  apply (tail_thermal h.ready.climate _ _).mono
  rw [Square.bulk_both, abs_of_nonneg (by positivity)]
  tropical unfold [Tempo.M] [h.one, h.big.start, h.big.r]

lemma negative : ∃ spool, f.Draft F C f.positive.flip a spool (Square.col n) := by
  obtain ⟨D,u,rg,hle,hn,comp⟩ := h.red.negative h.big.T_one n h.lo h.hi
  let : NeZero D := deep_neZero rg
  let p := h.big.plan rg
  obtain ⟨A,read⟩ := h.deep.negative p rg (letter n) u hn
  refine ⟨A, fun b hb R hr ↦ ?_⟩
  let s := f.positive.flip
  let x i := C.tag (hide _ n (f.v s b i) u) (-p.u)
  let t := C.thermal (Square.both c.r n) (1/√(log n))
  let ext := Port.left (Square.both c.r n) A
  let q := Square.mirror (n := n) (r := c.r) |>.prod (.refl A)
  have hs := h.toSetup.slot
  refine ⟨fun i ↦ S.run ext t + S.run q (S.run ext (x i)), ?_, ?_⟩
  · rw [Pixel.paint_add _ hs, Pixel.paint_const _ hs, Screen.play_run,
      Pixel.paint_run _ hs, Pixel.paint_run _ hs]
    have pr := read b hb R hr
    unfold Frame.Reads Frame.Target at pr
    have pt := Proxy.play (F.fee (f.X s b)) h.tail (show 0 < R/2 by linarith [hr.pos])
    refine ((pt.run ext).add (pr.run q)).mono (by linarith [hr.pos]) ?_ ?_

    · tropical [(h.toSetup.venue hb).cash s hr, (F.fee (f.X s b)).total_nonneg]
    · tropical [h.err p hle, hr.pos, h.big.start, p.error_pos h.big.T_one]
  · intro i d hi
    rw [Square.tag_col h.ready.climate d (by positivity), Rack.run_add]
    apply (dist_sum_le ..).trans
    have comm : ext.trans q = Square.mirror.trans ext := Port.left_prod ..
    rw [show S.run (.left _ _) _ = S.run ext t by rfl,
      dist_self, zero_add, ← Rack.run_trans, ← Rack.run_trans,
      comm, Rack.dist_run]
    have e : p.u = 1 / √(log D) := by simp [Tempo.Plan.u,p,Tempo.Big.plan]
    dsimp only [x]
    rw [e, ← neg_div, ← neg_div]
    exact comp h.ready.climate d _ hi

lemma drafts (hs : f.positive = .low) :
    ∃ spool,
      f.Draft F C .low a spool (Square.row n) ∧
      f.Draft F C .high a spool (Square.col n) := by
  obtain ⟨A,hA⟩ := h.positive
  obtain ⟨B,hB⟩ := h.negative
  rw [hs] at hA hB
  exact ⟨A.prod B, hA.extend h.toSetup.slot (.left ..), hB.extend h.toSetup.slot (.right ..)⟩

end Bridge

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
