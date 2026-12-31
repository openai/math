module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal.API
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Assets
public import OAI.NumberTheory.Langlands.EN.PredictionAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal.Contrast
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal.Tools
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Power
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.WindowOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Hearth

/-!
# Access to literal sheet readings

Mesh and probes.
-/

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal

open Analysis.Langlands ArithmeticGeometry.Langlands

open Logic.Langlands.Pulse

variable [Scope] [Clock] {M : Mission} {L : ∀ [Tick], Stage M} {P : ∀ [Tick], ℝ}
  {A V : ∀ [Tick], Alphabet} {b : ∀ [Tick], Band}



section Drum

variable {D : ∀ [Tick], Drum A} (w : World L P) (g : Drum.Good D)
  {X : ∀ [Tick], Alphabet}
  {s : Side}
  (x : ∀ [Tick], Stroke L.toMill D s b)

include g

lemma mod_level (p : ∀ [Tick], Port X D.body) :
    Moderate base (glim (D.level X)) :=
  g.size.of_le (by pulse; exact D.level_nonneg _) (by pulse; exact D.level_le p)

include w

lemma mild_hot (p : ∀ [Tick], Port X D.body) :
    Mild (D.tag L.C p) := mild_tag w.climate _ (mod_level g p)

lemma mild_cold (p : ∀ [Tick], Port X D.body) :
    Mild (L.C.tag (p.trans D.mount) (-D.amp)) := mild_tag w.climate _ (by
      simp only [neg_sq]
      exact mod_level g p)

lemma mild_full : Mild (D.full L.C) := mild_tag w.climate _ g.size

lemma mild_stroke : Mild (x.flag L.C) :=
  Mild.paint _ (works_slot w.works) (fun i => mild_hot w g (x.read i))


omit g in
lemma meter_cold (hb : Window b) :
    dot (x.flag L.C) ((L.slot s b).play (D.cold L.C)) = -ink x.level := by
  rw [← ink_neg]
  apply ink_congr; pulse [w.works,w.climate,hb.good] with v c b
  rw [(x.flag_meter v c b).cold,one_mul]

omit g in
lemma meter_full (hb : Window b) :
    dot (x.flag L.C) ((L.slot s b).play (D.full L.C)) = ink x.level := by
  apply ink_congr; pulse [w.works,w.climate,hb.good] with v c b
  rw [(x.flag_meter v c b).full,one_mul]

omit g in
lemma meter_self (hb : Window b) :
    dot (x.flag L.C) (x.flag L.C) = ink x.level := by
  apply ink_congr; pulse [w.works,w.climate,hb.good] with v c b
  rw [(x.flag_meter v c b).power,one_pow,one_mul]

lemma stroke_along (hb : Window b) :
    Along ((L.slot s b).play (D.cold L.C)) ((L.slot s b).play (D.full L.C)) (x.flag L.C) := by
  refine ⟨?_,(mild_stroke w g x).tame,?_⟩
  · exact ((opp_tag w.climate _ g.size).play ((w.bench hb s).rank w.works)).symm
  · rw [meter_cold w x hb, meter_full w x hb, neg_add_cancel]


lemma mild_freeze : Mild (D.cold L.C) :=
  mild_tag w.climate _ (by simp only [neg_sq]; exact g.size)

omit g in
lemma power_freeze (hb : Window b) :
    dot ((L.slot s b).play (D.cold L.C)) ((L.slot s b).play (D.cold L.C)) = ink D.f := by
  rw [dot_play ((w.bench hb s).rank w.works)]
  apply ink_congr; pulse [w.climate] with c; exact D.pair_cold c

end Drum

variable {S : ∀ [Tick], Sheet M} {a : ∀ [Tick], Setup S V A}
  {k : ℝ} {B : ∀ [Tick], Pack.Box ℝ} {prec : ∀ [Tick], ℝ}

lemma Tune.good (h : Tune prec a) (e : Paper k L P B prec S) :
    Drum.Good a.D := by
  refine ⟨h.amp,?_⟩
  exact (((limited_std ((M.r:ℝ)+1)).moderate.mul h.size).add h.prize).of_le
    (by pulse; exact a.D.f_nonneg) (by pulse [e.valid] with v; exact a.f_le v)

variable (d : ℕ)

lemma paved_band (w : Asphalt L P) (g : Drum.Good a.D) (hb : Window b) :
    OpenBand a L d b where
  low x := ⟨w.bench hb _, (w.handy hb .low
    (mild_stroke w.toWorld g (a.low L d b x))).cheap⟩
  high x := ⟨w.bench hb _, (w.handy hb .high
    (mild_stroke w.toWorld g (a.high L d b x))).cheap⟩

lemma paved_probe (w : Asphalt L P) (g : Drum.Good a.D) (hb : Window b)
    (u : ∀ [Tick], V → ℝ) :
    Stroke.Lit L.C (a.probe L d b u) :=
  ⟨w.bench hb _, (w.handy hb .low (mild_stroke w.toWorld g (a.probe L d b u))).cheap⟩

lemma targets_probe (w : World L P) (hb : Window b) (u : ∀ [Tick], V → ℝ) :
    dot ((L.slot .low b).play (a.D.cold L.C)) (a.probeCold L d b u) = ink a.prize ∧
    gap2 (a.probeCold L d b u) 0 = ink a.prize := by
  unfold Setup.probeCold
  rw [dot_comm, dot_plus_right, ← dot_self, dot_plus, meter_self w _ hb, meter_cold w _ hb,
    power_freeze w hb]
  simp only [Setup.level_probe, ink_sub]
  constructor <;> ring

lemma contrast_probe [EN.PredictionResults] (w : World L P) (g : Drum.Good a.D)
    {D : ℝ} (raw : ∀ c f, Tile.RawTests M.r c f D) (dk : 4*D ≤ k) (hk : 0 ≤ k)
    (u : ∀ [Tick], V → ℝ) :
    gap2 (a.probeCold L d b u) (a.raw L d b u) ≤ ink (a.amp^2 * k) := by
  apply ink_le; pulse [works_slot w.works,w.climate,g.amp] with law v hp
  rw [Setup.probeCold,Setup.raw, ← (L.pix .low b).paint_const law]
  let x := a.probe L d b u
  change dist ((L.pix .low b).paint L.F (x.tag L.C) + _) _ ^ _ ≤ _
  erw [← Pixel.paint_add _ law, ← Pixel.paint_run _ law, Pixel.dist_paint_sq _ law]
  apply Pixel.sum_le _ law (by positivity)
  intro i _
  rw [← Climate.tag_trans]
  refine le_trans (probed_raw (raw _ _) v a hp (L.dir .low b d i) u) ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left dk (sq_nonneg _)

lemma restore_probe (w : World L P) (g : Drum.Good a.D) (hb : Window b)
    {u : ∀ [Tick], V → ℝ}
    (close : gap2 (a.probeCold L d b u) (a.raw L d b u) ≤ ink (a.amp^2 * k))
    (small : Negligible base (glim (a.amp^2))) (cheap : Cheap (a.raw L d b u))
    (plus : ∀ {x y : ∀ [Tick], (L.slot .low b).Flag A}, Handy x → Handy y → Handy (x+y)) :
    Stroke.Lit L.C (a.probe L d b u) := by
  have z : ink (a.amp^2 * k) = 0 := ink_eq_zero.mpr (by
    rw [show glim (a.amp^2 * k) = glim (a.amp^2) * uf.std k by pulse; rfl]
    exact small.mul_moderate (limited_std _).moderate)
  rw [z] at close
  have haz := hazy_gap2.mpr (close.antisymm (gap2_nonneg ..))
  have j := w.bench hb .low
  have h : Handy (a.probeCold L d b u) :=
    ⟨(mild_stroke w g _).add ((mild_freeze w g).play (j.rank w.works)), cheap.congr haz.symm⟩
  exact ⟨j,((plus h ((mild_full w g).handy_play w.works j)).congr
    (stroke_along w g _ hb).cancel).cheap⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal
