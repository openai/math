module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Assets
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayOps

/-!
# Static shift of pressure answers

If x lies alongside a line with opposites u,v ('parallel locus'),
translation x ↦ x+u acts isometrically. A static line plays as
lines on the board and all recipe slots. If all inputs lie alongside,
so does the answer, and translating the inputs translates the answer
(in ink). This allows pressure transport of direct comparisons including
those involving a cold shift, notably for sheared tiles.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
namespace Recipe

open Logic.Langlands.Pulse
open scoped BigOperators

/-- Translate every input of a recipe by the same static flag. -/
def shift {L : Mill} {A : Alphabet} (r : Recipe L A) (u : L.S.Flag A) : Recipe L A :=
  { r with x := fun i => r.x i + (r.slot i.1).play u }

variable [Scope] [Clock] {L : ∀ [Tick], Mill} {A : ∀ [Tick], Alphabet}

def target (r : ∀ [Tick], Recipe L A) (z : ∀ [Tick], L.F.board.Flag A) : HR :=
  ink (𝔼 i, pairing (r.x i) ((r.restrict i.1).flag z))

lemma target_board (r : ∀ [Tick], Recipe L A) (z : ∀ [Tick], L.F.board.Flag A) :
    target r z = ink (r.board (.refl A) z) := by simp only [target, board, Rack.run_refl]

structure Grace (r : ∀ [Tick], Recipe L A) (u v : ∀ [Tick], L.S.Flag A) : Prop where
  works : Often L.Works
  ready : Ready r
  mild : Mild u
  mild' : Mild v
  line : Opp u v
  input (i : ∀ [Tick], r.cell) : Along ((r.slot i.1).play u) ((r.slot i.1).play v) (r.x i)

lemma ink_avg_diff {ι : ∀ [Tick], Type} [∀ [Tick], Fintype ι] [∀ [Tick], Nonempty ι]
    {a b : ∀ [Tick], ι → ℝ} {e : HR}
    (h : ∀ i : ∀ [Tick], ι, ink (a i) - ink (b i) = e) :
    ink (𝔼 i, a i) - ink (𝔼 i, b i) = e := by
  rw [← ink_sub]
  simp only [← Finset.expect_sub_distrib]
  apply ink_avg_const; intro i; rw [ink_sub]; exact h i

variable {r : ∀ [Tick], Recipe L A} {u v : ∀ [Tick], L.S.Flag A}
  {z y : ∀ [Tick], L.F.board.Flag A}

namespace Grace

lemma flip (g : Grace r u v) : Grace r v u :=
  ⟨g.works,g.ready,g.mild',g.mild,g.line.symm,fun i => (g.input i).symm⟩

lemma shifted (g : Grace r u v) (h : Ready (r.shift u)) : Grace (r.shift u) u v :=
  ⟨g.works,h,g.mild,g.mild',g.line,fun i => (g.input i).plus (g.input i).opp.along_self⟩

lemma stable (g : Grace r u v) (e : Hazy z y) : target r z = target r y := by
  apply ink_avg_congr
  intro i
  have hf := (g.ready.bench i.1).preserve g.works (A := A)
  change dot (r.x i) _ = dot (r.x i) _
  rw [dot_comm,dot_comm (r.x i)]
  exact (hf.hazy e).gsubst_dot (g.input i).tame

lemma gain (g : Grace r u v)
    (h : Along (L.F.board.play u) (L.F.board.play v) z) :
    target (r.shift u) z = target r z + dot z (L.F.board.play u) := by
  rw [add_comm, ← sub_eq_iff_eq_add]
  apply ink_avg_diff
  intro i
  have b := g.ready.bench i.1
  have hf : Preserve (fun z : L.F.board.Flag A => (r.restrict i.1).flag z) := b.preserve g.works
  have y := hf.along_play (b.rank g.works) g.line h
  have od := g.line.play (b.rank g.works)
  have t := hf.dot_along (by simpa using od) h
  change dot (r.x i + (r.slot i.1).play u) ((r.restrict i.1).flag z)
    - dot (r.x i) ((r.restrict i.1).flag z) = _
  rw [(g.input i).translate y,add_sub_cancel_left,dot_comm, ← t]
  simp

lemma neutral (g : Grace r u v) :
    target r (L.F.board.play u) + target r (L.F.board.play v) = 0 := by
  unfold target
  rw [← ink_add]
  simp only [← Finset.expect_add_distrib, Beam.flag_play]
  apply ink_avg_const
  intro i; rw [ink_add]
  exact (g.input i).sat

lemma slide (g : Grace r u v)
    (h : Along (L.F.board.play u) (L.F.board.play v) z) :
    target r (z+L.F.board.play u) = target r z + target r (L.F.board.play u) := by
  unfold target
  rw [← ink_add]
  simp only [← Finset.expect_add_distrib, Beam.flag_play]
  apply ink_avg_congr
  intro i; rw [ink_add]
  have b := g.ready.bench i.1
  have hf : Preserve (fun z : L.F.board.Flag A => (r.restrict i.1).flag z) := b.preserve g.works
  have k := g.input i
  have yp := hf.along_play (b.rank g.works) g.line h
  have tr := hf.translate_play (b.rank g.works) g.line h
  rw [← dot, ← dot, ← dot, dot_comm, dot_comm (r.x i), dot_comm (r.x i), tr.gsubst_dot k.tame]
  exact yp.translate k

lemma support (g : Grace r u v) (s : Steam r z) :
    target r (L.F.board.play u) ≤ dot z (L.F.board.play u) := by
  have e := s.test (.refl A) (L.F.board.play u)
    (g.line.play (works_rank g.works)).one (g.mild.free_board g.works _ _)
  simpa only [target_board,Rack.run_refl] using e

lemma answer (g : Grace r u v) (s : Steam r z) :
    Along (L.F.board.play u) (L.F.board.play v) z :=
  (g.line.play (works_rank g.works)).along s.tame (by
    rw [← g.neutral]
    exact add_le_add (g.support s) (g.flip.support s))

end Grace

def price {L : Mill} {A : Alphabet} (r : Recipe L A) (z : L.F.board.Flag A) :=
  ((L.F.cost r.side).pay z).toReal

def penal (r : ∀ [Tick], Recipe L A) (z : ∀ [Tick], L.F.board.Flag A) : HR :=
  ink (2*cap / r.mass * r.price z)

lemma priced (w : Often L.Works) (s : Steam r z) :
    Often ((L.F.cost r.side).pay z = ↑(r.price z)) := by
  obtain ⟨C,_,h⟩ := s.fee
  pulse [works_slot w,h] with v k
  have lo := Fee.pay_nonneg _ (v.cost_total r.side) z
  exact (EReal.coe_toReal (k.trans_lt (EReal.coe_lt_top _)).ne ((show (⊥:EReal)<0 by simp).trans_le lo).ne').symm

/-- Board fee subadditivity on bounded flags. -/
def BoardPays (L : ∀ [Tick], Mill) : Prop :=
  Often (∀ (s : Side) (A : Alphabet) (x y : L.F.board.Flag A), x.Bounded → y.Bounded →
    (L.F.cost s).pay (x+y) ≤ (L.F.cost s).pay x + (L.F.cost s).pay y)


lemma Grace.test_slide (g : Grace r u v) (p : BoardPays L) (s : Steam r z)
    (h : Along (L.F.board.play u) (L.F.board.play v) y)
    (b : Fits y) (c : Often ((L.F.cost r.side).pay y = ↑(r.price y))) :
    target r y + target r (L.F.board.play u) - target r z ≤
      dot y z + dot (L.F.board.play u) z - dot z z + (penal r y - penal r z) := by
  have a := g.answer s
  rw [← g.slide h, ← h.translate a]
  obtain ⟨w,e,k⟩ := g.mild.approx wide_cap
  let t : ∀ [Tick], L.F.board.Flag A := y + L.F.board.play w
  have ez := (show Hazy y y from by rw [Hazy,gap_self]).plus (e.play (works_rank g.works))
  have tame := (h.plus h.opp.along_self).tame
  rw [g.stable ez,ez.gsubst_dot a.tame,target_board,target_board,dot_comm]
  unfold Fits at b
  have bound : Often (t.InRange (-(2*cap)) (2*cap)) := by
    pulse [b,k] with f r
    exact (f.add (L.F.board.play_inRange r)).mono (by linarith) (by linarith)
  have pay : Often ((L.F.cost r.side).pay t ≤ (L.F.cost r.side).pay z + ↑(r.price y - r.price z)) := by
    unfold BoardPays at p
    pulse [b,k,priced g.works s,c,works_slot g.works,p] with f rr zc yc v sub
    refine (sub _ _ _ _ ⟨_,_,f⟩ ⟨_,_,L.F.board.play_inRange rr⟩).trans ?_
    rw [Fee.pay_play,v.cost_total,yc,mul_zero,EReal.coe_zero,add_zero,zc, ← EReal.coe_add]
    exact le_of_eq (by rw [add_sub_cancel])
  have l := s.slack (.refl A) t (ez.symm.tame tame) bound (r.price y - r.price z) pay
  simp only [Rack.run_refl,mul_sub,ink_sub] at l
  exact l

lemma penal_shift : penal (r.shift u) z = penal r z := rfl

/-- Pressure responses commute with static shifts on the parallel locus. -/
theorem shift_response (p : BoardPays L) (g : Grace r u v)
    (h : Ready (r.shift u)) (s : Steam r z) (t : Steam (r.shift u) y) :
    Hazy (z + L.F.board.play u) y := by
  have g' := g.shifted h
  have a := g.answer s
  have b := g'.answer t
  have ct := priced g.works t
  have cs := priced g.works s
  have i := g.flip.test_slide p s b.symm t.fits ct
  have j := g'.test_slide p t a s.fits cs
  rw [g.gain a,g.gain b,g.gain a.opp.along_self,penal_shift,penal_shift] at j
  rw [dot_comm (L.F.board.play u) y] at j
  rw [dot_comm y z,dot_comm _ z] at i
  apply Hazy.of_pair
  rw [dot_plus,a.translate b,dot_comm (L.F.board.play u) y]
  linarith only [g.neutral,a.sat,i,j]

end Recipe
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
