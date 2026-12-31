module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Lane
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Assets
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.BalanceOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.ShotOps

/-!
# Geometry of station shots

Rates at both ends, thinness, unit area in nominal units in the
matched case and preservation for exact matches.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Analysis.Langlands
open Logic.Langlands.Pulse

namespace Lane
variable {L : Mill} {u : Lane}

lemma Legal.flip (h : u.Legal L) : u.flip.Legal L where
  start := congrArg Side.flip h.start |>.trans h.opp.symm
  opp := show u.s = u.t.flip by rw [h.opp,Side.flip_flip]
  valid := h.valid
  width := h.width.symm

lemma Aligned.flip (h : u.Aligned L) : u.flip.Aligned L :=
  ⟨h.toLegal.flip,h.plus⟩

lemma Legal.error (h : u.Legal L) : u.flip.error = u.error := by
  dsimp [Lane.error, Lane.flip]
  rw [h.width,h.opp,Band.gap_flip]

lemma Legal.den (h : u.Legal L) : u.flip.den L = u.den L := by
  dsimp [Lane.den, Lane.flip, Band.singleDen]
  rw [h.width]
  ring

lemma area_flip : u.flip.area L = u.area L := Shot.area_flip ..

variable (w : L.Works) (gb : u.b.Good) (gc : u.c.Good)

include gb gc

lemma den_pos (L : Mill) : 0 < u.den L :=
  div_pos (mul_pos (mul_pos (mul_pos L.D.pos gb.mp) gc.mp) (omega_pos _)) gc.wp

lemma Legal.on (h : u.Legal L) : u.d.On (u.X L) (u.Y L) :=
  ⟨h.valid, gb.short _ _, gc.short _ _⟩

include w

lemma Legal.area_le (h : u.Legal L) : u.area L ≤ u.den L := by
  rw [Lane.area,Y,h.opp]
  exact w.law.area_le _ gb gc h.start

lemma Legal.thin (h : u.Legal L) :
    Beam.Thin (fun _ : Unit => u.left L) (fun _ => u.area L / u.den L) 1 where
  nonneg _ := div_nonneg (Shot.area_nonneg ..) (den_pos gb gc _).le
  c_nonneg := zero_le_one
  bound {A} {x} {y} e := by
    simp only [Fintype.sum_unique, one_mul]
    have a := w.law.rate _ gb gc h.valid h.start e
    rw [← h.opp] at a
    exact a

lemma Aligned.kit (h : u.Aligned L) :
    LensKit L.F (fun _ : Unit => u.d) (u.X L) (u.Y L) (u.den L) u.error where
  law := w.sound
  on _ := h.toLegal.on gb gc
  pos := den_pos gb gc _
  err := div_nonneg (abs_nonneg _) gb.wp.le
  balance := by
    rw [Y,h.opp]
    exact w.law.matched _ gb gc h.valid h.start h.plus h.width

lemma Aligned.total (h : u.Aligned L) :
    |u.area L / u.den L - 1| ≤ u.error := by
  simpa [weights] using (h.kit w gb gc).total

lemma Aligned.pos (h : u.Aligned L) (e : u.error < 1) : 0 < u.area L := by
  have : 0 < u.area L / u.den L := by
    linarith [(abs_le.mp (h.total w gb gc)).1]
  simpa using (lt_div_iff₀ (den_pos gb gc L)).mp this

lemma Legal.thin_right (h : u.Legal L) :
    Beam.Thin (fun _ : Unit => u.right L) (fun _ => u.area L / u.den L) 1 := by
  have a := h.flip.thin w gc gb
  rw [area_flip, h.den] at a
  change Beam.Thin (fun _ : Unit => (L.F.lens u.d.flip (u.Y L) (u.X L)).left) _ _ at a
  rw [w.sound.lens_flip] at a
  exact a

end Lane

variable [Scope] [Clock] {L : ∀ [Tick], Mill} {u : ∀ [Tick], Lane}
variable {A : ∀ [Tick], Alphabet}

namespace Ferry

lemma on (h : Ferry L u) : Often (u.d.On (u.X L) (u.Y L)) := by
  pulse [h.aligned,h.b.good,h.c.good] with a g g'
  exact a.on g g'

lemma flip (h : Ferry L u) : Ferry L u.flip where
  works := h.works
  b := h.c
  c := h.b
  aligned := by pulse [h.aligned] with a; exact a.flip
  precision := by
    have : glim u.flip.error = glim u.error := by pulse [h.aligned] with a; exact a.error
    rw [this]
    exact h.precision

lemma kit (h : Ferry L u) :
    Often (LensKit L.F (fun _ : Unit => u.d) (u.X L) (u.Y L) (u.den L) u.error) := by
  pulse [h.aligned,h.works,h.b.good,h.c.good] with a w g g'
  exact a.kit w g g'

lemma area_pos (h : Ferry L u) : Often (0 < u.area L) := by
  have e : glim u.error < 1 := LtO.lt h.precision.infinitesimal zero_le_one
  pulse [h.aligned,h.works,h.b.good,h.c.good,e] with a w g g' e
  exact a.pos w g g' e

lemma ratio (h : Ferry L u) :
    Negligible rate (glim (u.area L / u.den L) - 1) := by
  refine h.precision.mono (leO_of_abs_le ?_)
  pulse [h.aligned,h.works,h.b.good,h.c.good] with a w g g'
  exact (a.total w g g').trans (le_abs_self _)

lemma rank (h : Ferry L u) : Often ((u.Z L).rank = 1) := by
  pulse [h.on,h.works,h.area_pos] with e w p
  exact (w.sound.lens_rank e).mpr p

end Ferry

namespace Lock

lemma error (h : Lock L u) : Often (u.error = 0) := by
  pulse [h.exact] with e
  simp [Lane.error,e]

lemma ice (h : Lock L u) :
    Often (LensKit L.F (fun _ : Unit => u.d) (u.X L) (u.Y L) (u.den L) 0) := by
  pulse [h.kit, h.error] with k e
  rwa [← e]

lemma ratio_eq (h : Lock L u) : Often (u.area L / u.den L = 1) := by
  pulse [h.ice] with k
  have := abs_nonpos_iff.mp k.total
  simpa [weights, sub_eq_zero] using this

lemma left (h : Lock L u) :
    Preserve (fun x : (L.slot u.s u.b).Flag A => (u.left L).flag x) := by
  apply preserve_flag
  pulse [h.ice,h.ratio_eq] with k e
  intro x
  have a := k.left.rk_sub x
  rw [mul_zero,abs_nonpos_iff,Fintype.sum_unique,sub_eq_zero,weights] at a
  change u.area L / u.den L * _ = _ at a
  rwa [e, one_mul] at a

lemma right (h : Lock L u) :
    Preserve (fun x : (L.slot u.t u.c).Flag A => (u.right L).flag x) := by
  apply preserve_flag
  pulse [h.ice,h.ratio_eq] with k e
  intro x
  have a := k.right.rk_sub x
  rw [mul_zero,abs_nonpos_iff,Fintype.sum_unique,sub_eq_zero,weights] at a
  change u.area L / u.den L * _ = _ at a
  rwa [e, one_mul] at a

lemma lhs (h : Lock L u) :
    Preserve (fun x : L.F.board.Flag A => (u.lhs L).flag x) :=
  (h.left (A := A)).comp (h.b.preserve h.works)

lemma rhs (h : Lock L u) :
    Preserve (fun x : L.F.board.Flag A => (u.rhs L).flag x) :=
  (h.right (A := A)).comp (h.c.preserve h.works)

lemma forward (hw : Often L.Works)
    {b c : ∀ [Tick], Band}
    (hb : Bench L .low b) (hc : Bench L .high c)
    {d : ∀ [Tick], Shot}
    (h : Often (d.start = .low ∧ d.Valid L.K ∧ (L.K.frob d.p)^d.j ∈ L.D.H))
    (hwid : Often (b.w = c.w)) (hg : Often (Band.gap .low b c = delay d)) :
    Lock L (forward b c d) where
  works := hw
  b := hb
  c := hc
  aligned := by
    pulse [h,hwid] with e w
    exact ⟨⟨e.1,rfl,e.2.1,w⟩,e.2.2⟩
  exact := hg
  precision := by
    have : glim (Tiles.forward b c d).error = 0 := by
      pulse [hg] with e
      simp [Tiles.forward,Lane.error,e]
    rw [this]
    exact negligible_zero

end Lock
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
