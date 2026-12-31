module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Mild
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pressure
import OAI.NumberTheory.Langlands.RankMono.RankMonoScoreSpace
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayOps

/-!
# Convenience for pressure on bands

Rank-one bands give preserving restrictions in the ink geometry.
Static and mild flags are inexpensive.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Analysis.Langlands
open Logic.Langlands.Pulse

section
variable {S : Static} {X Y : Screen S} {A : Alphabet}

lemma pair_gain (b : Beam X Y) (e : ∀ x : X.Cut A, rk (b.cut x) = rk x)
    (x y : X.Flag A) :
    ((b.flag x).pair (b.flag x) = x.pair x) ∧ (x.pair y ≤ (b.flag x).pair (b.flag y)) := by
  let f : RankMono (X.Cut A) (Y.Cut A) :=
    ⟨b.cut, b.monotone, b.cut_top _, b.cut_bot _, 1, zero_le_one,
      fun z => (e z).trans (one_mul _).symm⟩
  exact ⟨(f.pair_self x).trans (one_mul _), (one_mul _).ge.trans (f.pair_le x.l2 y.l2)⟩

end

variable [Scope] [Clock] {A : ∀ [Tick], Alphabet}

lemma wide_cap : Wide cap :=
  ⟨glim_cap.symm ▸ rich.pos, glim_cap.symm ▸ between⟩

section
variable {S : ∀ [Tick], Static} {X Y : ∀ [Tick], Screen S}

lemma preserve_flag {b : ∀ [Tick], Beam X Y}
    (h : Often (∀ x : X.Cut A, rk (b.cut x) = rk x)) :
    Preserve (fun x : X.Flag A => b.flag x) where
  self x := by
    rw [dot_pair, dot_pair]; apply ink_congr
    pulse [h] with e; exact (pair_gain b e x x).1
  le x y := by
    rw [dot_pair, dot_pair]; apply ink_le
    pulse [h] with e; exact (pair_gain b e x y).2

lemma preserve_reduce {K : ∀ [Tick], Sky} {F : ∀ [Tick], Surface K S}
    (h : Often F.SlotLaw) {Z : ∀ [Tick], Shape K} (g : Often (0 < Z.mass)) :
    Preserve (fun x : F.board.Flag A => (F.reduce Z).flag x) := by
  apply preserve_flag
  pulse [h,g] with hf hz
  intro x; rw [hf.rk_reduce, (hf.slot_rank _).mpr hz, one_mul]

lemma Mild.free_play {x : ∀ [Tick], S.Flag A}
    (h : Mild x) (den : ∀ [Tick], ℝ)
    (r : Often (X.rank = 1)) {f : ∀ [Tick], Fee X} (hf : Often (f.total = 0)) :
    Free den f (X.play x) := by
  obtain ⟨y,e,a⟩ := h.approx wide_cap
  refine ⟨_, e.play r, ?_, 0, ink_zero, ?_⟩
  · unfold Fits; pulse [a] with hy; exact X.play_inRange hy
  · pulse [hf] with he
    simp [Fee.toll, he]

end

variable {L : ∀ [Tick], Mill} {s : ∀ [Tick], Side} {b : ∀ [Tick], Band}

omit [Clock] in
theorem works_slot (h : Often L.Works) : Often L.F.SlotLaw := by
  pulse [h] with w; exact w.sound.toSlotLaw

omit [Clock] in
theorem works_rank (h : Often L.Works) : Often (L.F.board.rank = 1) := by
  pulse [works_slot h] with hf; exact hf.board_rank

theorem Mild.free_board {x : ∀ [Tick], L.S.Flag A}
    (h : Mild x) (hw : Often L.Works) (den : ∀ [Tick], ℝ) (s : ∀ [Tick], Side) :
    Free den (L.F.cost s) (L.F.board.play x) :=
  h.free_play den (works_rank hw) (by pulse [works_slot hw] with f; exact f.cost_total _)

lemma Bench.mass_pos (hb : Bench L s b) (hw : Often L.Works) :
    Often (0 < (b.shape L.D s).mass) := by
  pulse [hb.good, hw] with g w
  rw [w.law.mass g]
  exact g.mp

lemma Bench.rank (hb : Bench L s b) (hw : Often L.Works) :
    Often ((L.slot s b).rank = 1) := by
  pulse [hb.mass_pos hw, works_slot hw] with hp f
  exact (f.slot_rank _).mpr hp

lemma Bench.preserve (hb : Bench L s b) (hw : Often L.Works) :
    Preserve (fun x : L.F.board.Flag A => (L.atBand s b).flag x) :=
  preserve_reduce (works_slot hw) (hb.mass_pos hw)

section
variable {den : ∀ [Tick], ℝ} {u : ∀ [Tick], EReal}

omit [Clock] in
lemma Costs.of_ratio {scale : HR}
    (p : Often (0 < den)) {v : ∀ [Tick], ℝ}
    (m : Moderate scale (glim (v/den))) (h : Often (u ≤ ↑v)) : Costs scale den u := by
  refine ⟨v/den, m, ?_⟩
  pulse [p,h] with hp hu
  rwa [div_mul_cancel₀ _ hp.ne']

omit [Clock] in
lemma Costs.of_add {scale : HR} {v w : ∀ [Tick], EReal}
    (h : Costs scale den v) (g : Costs scale den w)
    (e : Often (u ≤ v + w)) : Costs scale den u := by
  obtain ⟨a,m,e₁⟩ := h
  obtain ⟨b,n,e₂⟩ := g
  have : glim (a+b) = glim a + glim b := by pulse; rfl
  refine ⟨a+b, this.symm ▸ m.add n, ?_⟩
  pulse [e,e₁,e₂] with hu x y
  rw [add_mul,EReal.coe_add]
  exact hu.trans (add_le_add x y)

omit [Clock] in
lemma Costs.of_mul {scale : HR} {v : ∀ [Tick], EReal}
    (h : Costs scale den v) {r : ∀ [Tick], ℝ}
    (m : Moderate scale (glim r)) (p : 0 ≤ glim r)
    (e : Often (u ≤ (r : EReal) * v)) : Costs scale den u := by
  obtain ⟨a,m',h⟩ := h
  have : glim (r*a) = glim r * glim a := by pulse; rfl
  refine ⟨r*a, this.symm ▸ m.mul m', ?_⟩
  pulse [e,p,h] with hu hp hv
  rw [mul_assoc,EReal.coe_mul]
  exact hu.trans (mul_le_mul_of_nonneg_left hv (EReal.coe_nonneg.mpr hp))

end

lemma Bench.volume (hb : Bench L s b) : Often (0 < b.vol s) := by
  pulse [hb.good] with g; exact g.vol_pos _

lemma Bench.total (hb : Bench L s b) (hw : Often L.Works) :
    Costs rate (b.vol s) ↑(L.fee s b).total := by
  refine Costs.of_ratio hb.volume hb.energy ?_
  pulse [works_slot hw,hb.reg] with f g
  rw [Mill.fee,f.fee_total g]

/-- A mild inexpensive input. -/
structure Handy (x : ∀ [Tick], (L.slot s b).Flag A) : Prop extends Mild x where
  cheap : Cheap x

theorem Cheap.congr {x y : ∀ [Tick], (L.slot s b).Flag A}
    (h : Cheap x) (e : Hazy x y) : Cheap y := by
  obtain ⟨z,d,p⟩ := h.serves
  exact ⟨e.symm.tame h.tame, z, e.symm.trans d, p⟩

theorem Handy.congr {x y : ∀ [Tick], (L.slot s b).Flag A}
    (h : Handy x) (e : Hazy x y) : Handy y :=
  ⟨h.toMild.congr e, h.cheap.congr e⟩

theorem Mild.handy_play {x : ∀ [Tick], L.S.Flag A}
    (h : Mild x) (hw : Often L.Works) (hb : Bench L s b) :
    Handy ((L.slot s b).play x) := by
  obtain ⟨y,e,a⟩ := h.approx wide_cap
  have m := h.play (hb.rank hw)
  refine ⟨m,m.tame,_,e.play (hb.rank hw),?_,?_⟩
  · unfold Fits; pulse [a] with hy; exact Screen.play_inRange _ hy
  · refine (hb.total hw).of_mul (r := 2 * cap) ?_ ?_ ?_
    · have : glim (2 * cap) = rate + rate := by rw [← glim_cap]; pulse; rw [two_mul]
      rw [this]; exact moderate_self.add moderate_self
    · pulse; linarith [cap_ge]
    · pulse [a] with hy
      rw [← EReal.coe_mul]
      exact Pixel.static_toll_le _ hy

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
