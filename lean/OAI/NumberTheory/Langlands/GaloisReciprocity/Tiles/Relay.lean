module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.LaneOps
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pass
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.ClockOps
import OAI.NumberTheory.Langlands.FlagOps

/-!
# Single-shot relay

Passes the response of a left-side recipe through left-to-right
displacement at uniformly negligible tank expense. Two functions:
relay the response, and capture pairings with cheap data across
a high slot.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Analysis.Langlands
open Logic.Langlands.Pulse

variable [Scope] [Clock] {L : ∀ [Tick], Mill} {u : ∀ [Tick], Lane}
  {A B : ∀ [Tick], Alphabet} {r : ∀ [Tick], Recipe L A}

/-- The recipe relation for a station. -/
structure Trip (L : ∀ [Tick], Mill) (u : ∀ [Tick], Lane)
    (r : ∀ [Tick], Recipe L A) : Prop where
  side : (fun [Tick] => r.side) = (fun [Tick] => u.s)
  apart : Often (∃ i : r.row, ∀ j, j ≠ i → Disjoint (r.band j).times u.b.times)
  apart' : Often (∀ i, Disjoint (r.band i).times u.c.times)
  tank : Negligible fuel (glim (r.tank u.b / u.den L))

lemma Ferry.den (h : Ferry L u) : Often (0 < u.den L) := by
  pulse [h.b.good,h.c.good] with g g'
  exact Lane.den_pos g g' _

lemma Ferry.passLeft (h : Ferry L u) : Pass (u.left L) (u.area L/u.den L) u.error :=
  ⟨by pulse [h.kit] with k; exact k.left, h.precision,h.ratio⟩

lemma Ferry.passRight (h : Ferry L u) : Pass (u.right L) (u.area L/u.den L) u.error :=
  ⟨by pulse [h.kit] with k; exact k.right, h.precision,h.ratio⟩

lemma tank_volume (a : Recipe.Ready r)
    {s : ∀ [Tick], Side} {b : ∀ [Tick], Band} (hb : Bench L s b)
    (side : (fun [Tick] => r.side) = (fun [Tick] => s)) :
    Often (b.vol s ≤ r.tank b) := by
  let i : ∀ [Tick], r.row := Classical.ofNonempty
  pulse [a.good,(a.bench i).good,hb.good] with h g g'
  have e : r.side = s := congrFun side _
  have : 0 < r.m := (h.mass i) ▸ g.mp
  have : 0 < r.crest := (g.other_pos r.side).trans_le
    (Finset.le_sup' (f := fun j => (r.band j).other r.side) (Finset.mem_univ i))
  rw [Recipe.tank,e,Band.vol]
  have := g'.mp
  have := g'.other_pos s
  gcongr <;> linarith

lemma Trip.vast (t : Trip L u r) (h : Ferry L u) (a : Recipe.Ready r) :
    Negligible fuel (glim (u.b.vol u.s / u.den L)) := by
  refine t.tank.mono (leO_of_abs_le ?_)
  pulse [tank_volume a h.b t.side,h.b.volume,h.den] with v p d
  rw [abs_of_pos (div_pos p d)]
  exact (div_le_div_of_nonneg_right v d.le).trans (le_abs_self _)

variable {z : ∀ [Tick], L.F.board.Flag A}

lemma Steam.station (hz : Steam r z)
    {s t : ∀ [Tick], Side} {b c : ∀ [Tick], Band}
    (side : (fun [Tick] => r.side) = @s)
    (hb : Bench L s b) (hc : Bench L t c)
    (h : Often (∃ i : r.row, ∀ j, j ≠ i → Disjoint (r.band j).times b.times))
    (g : Often (∀ i, Disjoint (r.band i).times c.times))
    {ι : ∀ [Tick], Type} [∀ [Tick], Fintype ι] (D : ∀ [Tick], ι → Shot)
    (spray : Often (Shot.Spray D L.K)) :
    ∃ z' : ∀ [Tick], L.F.board.Flag A, Hazy z z' ∧ Fits z' ∧
      Costs fuel (r.tank b) ((L.fee s b).toll cap ((L.atBand s b).flag z')) ∧
      Moderate fuel (glim (friction (b.shape L.D s) (c.shape L.D t) D z' / r.tank b)) := by
  subst s; exact hz.mismatch hb hc h g D spray

lemma Ferry.relay (h : Ferry L u) (t : Trip L u r)
    (a : Recipe.Ready r) (hz : Steam r z) :
    Hazy ((u.lhs L).flag z) ((u.rhs L).flag z) ∧
    Free (u.den L) (L.fee u.s u.b) ((L.atBand u.s u.b).flag z) := by
  obtain ⟨y,e,f,p,q⟩ := hz.station t.side h.b h.c t.apart t.apart'
    (fun _ : Unit => u.d) (by
      pulse [h.aligned] with a; exact ⟨fun _ => a.valid, fun _ _ _ => Subsingleton.elim ..⟩)
  have l := (h.b.preserve h.works).hazy e
  refine ⟨(h.passLeft.hazy l).trans (Hazy.trans ?_
    (h.passRight.hazy ((h.c.preserve h.works).hazy e)).symm),
    Serves.free ⟨_,l,fits_flag f _,p⟩ credit.subpower.moderate h.den t.tank⟩
  rw [hazy_gap2]
  have my := e.symm.tame hz.tame
  have m := (moderate_gap ..).mp ((h.passLeft.tame ((h.b.preserve h.works).tame my)).mgap
    (h.passRight.tame ((h.c.preserve h.works).tame my)))
  have one := h.passLeft.unit_ink
  rw [gap2,← one_mul (ink _),← one,
    ← ink_mul (moderate_ink.mp (one ▸ moderate_one)) (moderate_ink.mp m),
    ink_eq_zero]
  have err := q.mul_negligible t.tank
  apply (credit.subpower.moderate.trans between.subpower.moderate).of_negligible
  convert err using 1
  pulse [tank_volume a h.b t.side, h.b.volume] with v p
  rw [friction,Fintype.sum_unique,← mul_div_assoc,div_mul_cancel₀ _ (p.trans_le v).ne']
  rw [div_mul_eq_mul_div]

lemma Ferry.dotLeft (h : Ferry L u)
    {x y : ∀ [Tick], (L.slot u.s u.b).Flag A} (hx : Tame x) (hy : Tame y)
    (fx : Free (u.den L) (L.fee u.s u.b) x) (fy : Free (u.den L) (L.fee u.s u.b) y) :
    dot ((u.left L).flag x) ((u.left L).flag y) = dot x y := by
  refine h.passLeft.lift_eq (area := u.area L) h.den ?_ ?_ hx hy fx fy
  · pulse [h.den] with p; exact div_mul_cancel₀ _ p.ne'
  · pulse [h.works,h.b.reg,h.on] with w g e
    exact w.sound.charges_left _ _ _
      ⟨fun _ => e, fun _ _ _ => Subsingleton.elim ..⟩ g

lemma Ferry.boardLeft (h : Ferry L u) (t : Trip L u r)
    (a : Recipe.Ready r) (hz : Steam r z)
    {x : ∀ [Tick], (L.slot u.s u.b).Flag A} (hx : Cheap x) :
    dot ((u.lhs L).flag z) ((u.left L).flag x) = dot ((L.atBand u.s u.b).flag z) x := by
  have e := h.dotLeft ((h.b.preserve h.works).tame hz.tame) hx.tame (h.relay t a hz).2
    ((hx.serves.up credit.subpower.moderate).free credit.subpower.moderate h.den (t.vast h a))
  exact e

lemma Ferry.boardRight (h : Ferry L u)
    (hz : Steam r z) {y : ∀ [Tick], (L.slot u.t u.c).Flag A} (hy : Cheap y) :
    dot ((L.atBand u.t u.c).flag z) y ≤ dot ((u.rhs L).flag z) ((u.right L).flag y) := by
  have e := h.passRight.lift_le (.of_fits ((h.c.preserve h.works).tame hz.tame)
    (fits_flag hz.fits _)) (cheap_boxed hy)
  exact e

variable {b : ∀ [Tick], Band} {s : ∀ [Tick], Side}

lemma Bench.pass (hb : Bench L s b) (hw : Often L.Works) :
    Pass (L.atBand s b) 1 0 where
  err := by rw [glim_zero]; exact negligible_zero
  unit := by rw [glim_one,sub_self]; exact negligible_zero
  bal := by
    pulse [works_slot hw,hb.rank hw] with w g
    refine { nonneg := fun _ => zero_le_one
             c_nonneg := by norm_num
             δ_nonneg := le_rfl
             lower := by simp [g,w.board_rank]
             bound := ?_ }
    intro A x y _
    simp [Mill.atBand,w.rk_reduce,g]

lemma Bench.dot_reduce (hb : Bench L s b) (hw : Often L.Works)
    {x y : ∀ [Tick], L.F.board.Flag A} (hx : Tame x) (hy : Tame y)
    (fx : Free b.m (L.F.cost s) x) (fy : Free b.m (L.F.cost s) y) :
    dot ((L.atBand s b).flag x) ((L.atBand s b).flag y) = dot x y := by
  refine (hb.pass hw).lift_eq (area := (b.shape L.D s).mass) ?_ ?_ ?_ hx hy fx fy
  · pulse [hb.good] with g; exact g.mp
  · pulse [hw,hb.good] with w g; rw [one_mul,w.law.mass g]
  · pulse [works_slot hw] with w
    exact w.charges_reduce s (fun _ => b.shape L.D s) (fun _ => rfl) (fun _ _ h => (h (Subsingleton.elim ..)).elim)

lemma Steam.smallFree (hz : Steam r z) (hw : Often L.Works)
    {den : ∀ [Tick], ℝ} (p : Often (0 < den)) (n : Negligible base (glim (r.mass / den))) :
    Free den (L.F.cost r.side) z := by
  obtain ⟨c,m,g⟩ := hz.fee
  refine ⟨z,.refl _, hz.fits, c * (r.mass / den), ?_, ?_⟩
  · rw [ink_eq_zero,glim_mul]; exact m.mul_negligible n
  · pulse [p,g,works_slot hw] with p g w
    rw [Fee.toll,w.cost_total,mul_zero,EReal.coe_zero,add_zero,mul_assoc,
      div_mul_cancel₀ _ p.ne',mul_div_assoc]
    exact g

lemma Tow.trip (t : Tow L u r) (h : Ferry L u) : Trip L u.flip r where
  side := t.side
  apart := by
    pulse [t.apart] with e
    exact ⟨Classical.ofNonempty,fun j _ => e j⟩
  apart' := t.apart'
  tank := by
    convert t.tank using 1
    pulse [h.aligned] with a
    rw [a.den]; rfl

lemma gap_flip (hw : Often L.Works)
    (x : ∀ [Tick], (L.slot u.s u.b).Flag A) (y : ∀ [Tick], (L.slot u.t u.c).Flag A) :
    gap ((u.flip.left L).flag y) ((u.flip.right L).flag x) =
    gap ((u.left L).flag x) ((u.right L).flag y) := by
  apply ink_congr
  pulse [hw] with w
  rw [dist_comm]
  have e := congrArg (fun a => dist (a.right.flag x) (a.left.flag y))
    (w.sound.lens_flip u.d (u.Y L) (u.X L))
  exact e

lemma dotLeft_flip (hw : Often L.Works)
    (x y : ∀ [Tick], (L.slot u.t u.c).Flag A) :
    dot ((u.flip.left L).flag x) ((u.flip.left L).flag y) =
    dot ((u.right L).flag x) ((u.right L).flag y) := by
  apply ink_congr
  pulse [hw] with w
  have e := congrArg (fun a => pairing (a.left.flag x) (a.left.flag y))
    (w.sound.lens_flip u.d (u.Y L) (u.X L))
  exact e

lemma Ferry.tow (h : Ferry L u) (t : Tow L u r)
    (a : Recipe.Ready r) (hz : Steam r z) :
    Hazy ((u.lhs L).flag z) ((u.rhs L).flag z) ∧
    ∀ x : ∀ [Tick], L.S.Flag A, Mild x →
      dot ((u.rhs L).flag z) ((u.Z L).play x) = dot z (L.F.board.play x) := by
  have trip := t.trip h
  constructor
  · have e := gap_flip (u := u) h.works ((L.atBand u.s u.b).flag z)
      ((L.atBand u.t u.c).flag z)
    have f := (h.flip.relay trip a hz).1
    have q := e.symm.trans f
    exact q
  have free : Free u.c.m (L.F.cost u.t) z := by
    have f := hz.smallFree h.works (by pulse [h.c.good] with g; exact g.mp)
      ((credit.subpower.moderate.trans between.subpower.moderate).of_negligible t.small)
    have e : (fun [Tick] => L.F.cost r.side) = (fun [Tick] => L.F.cost u.t) := by
      funext i; exact congrArg _ (congrFun t.side i)
    rwa [← e]
  intro x hx
  have g := h.c.dot_reduce h.works hz.tame (hx.play (works_rank h.works)).tame free
    (hx.free_board h.works u.c.m u.t)
  simp only [Beam.flag_play] at g
  have e := dotLeft_flip (u := u) h.works ((L.atBand u.t u.c).flag z)
    ((L.slot u.t u.c).play x)
  have p := h.flip.boardLeft trip a hz (hx.handy_play h.works h.c).cheap
  have q := e.symm.trans (p.trans g)
  simp only [Beam.flag_play] at q
  exact q


lemma Ferry.relay_run (h : Ferry L u) (t : Trip L u r)
    (a : Recipe.Ready r) (hz : Steam r z) (p : ∀ [Tick], Port A B) :
    Hazy ((u.lhs L).flag (L.F.board.run p z)) ((u.rhs L).flag (L.F.board.run p z)) := by
  simp only [Beam.flag_run]
  exact (h.relay t a hz).1.run p

lemma Ferry.boardLeft_run (h : Ferry L u) (t : Trip L u r)
    (a : Recipe.Ready r) (hz : Steam r z) (p : ∀ [Tick], Port A B)
    {x : ∀ [Tick], (L.slot u.s u.b).Flag B} (hx : Cheap x) :
    dot ((u.lhs L).flag (L.F.board.run p z)) ((u.left L).flag x) =
      dot ((L.atBand u.s u.b).flag (L.F.board.run p z)) x := by
  have e := h.dotLeft (((h.b.preserve h.works).tame hz.tame).run p) hx.tame
    (free_run (h.relay t a hz).2 p)
    ((hx.serves.up credit.subpower.moderate).free credit.subpower.moderate h.den (t.vast h a))
  simp only [Lane.lhs,Beam.flag_comp,Beam.flag_run] at *
  exact e

lemma Ferry.boardRight_run (h : Ferry L u)
    (hz : Steam r z) (p : ∀ [Tick], Port A B)
    {y : ∀ [Tick], (L.slot u.t u.c).Flag B} (hy : Cheap y) :
    dot ((L.atBand u.t u.c).flag (L.F.board.run p z)) y ≤
      dot ((u.rhs L).flag (L.F.board.run p z)) ((u.right L).flag y) := by
  have e := h.passRight.lift_le (.of_fits ((h.c.preserve h.works).tame (hz.tame.run p))
    (fits_flag (fits_run hz.fits p) _)) (cheap_boxed hy)
  exact e

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
