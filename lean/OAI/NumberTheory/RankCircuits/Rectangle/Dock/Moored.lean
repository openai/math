/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Exchange

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}
variable {s : Slot} (hp : z.Has p) (hs : z.Live s)

lemma beats_one (p) : z.Beats (p := p) (z.rhythm 1) (z.bar/4) := by
  convert z.beats_rhythm (p := p) 1 (by norm_num; trop)
  simp

include hp hs

/-- One stroke absorbs a light untwist. -/
lemma stroke_one_ballast (a) {x} (m : z.buoy.Mod (z.load x)) :
    z.stroke 1 ◃ z.berth (p := p) s a ≤ z.ballast x ◃ z.berth s a := by
  refine z.gust_vs_ballast (fun c k => ?_)
  trop [z.beats_one p c,k.pitch hs,z.ask_approx hp s,z.gaps_buoy,flag_le a]

lemma one_inward {a b} (ha : z.Light a) (hb : z.Light b) :
    z.stroke 1 ◃ z.berth (p := p) s a ≤ z.berth s b := by
  refine ((z.stroke 1).mono (z.berth_high s a)).trans (le_trans ?_ (z.berth_low s b))
  rw [Wind.swap,Wind.le_left,←Wind.mul,←z.ballast_neg,←z.ballast_add]
  exact z.stroke_one_ballast hp hs _ (by
    rw [z.load_add]
    unfold load
    rw [neg_sub,load_sub_cast,cast_fullBill]
    trop [z.sepBill_le s p,z.ratioBill_load s])


lemma stroke_inward {a b} (ha : z.Light a) (hb : z.Light b)
    {i j} (g : i < j) :
    z.stroke j ◃ z.berth (p := p) s a ≤ z.stroke i ◃ z.berth s b := by
  refine (z.stroke_anti (show i+1 ≤ j by standardize with g; omega) _).trans ?_
  rw [stroke_add,Wind.mul]
  exact (z.stroke i).mono (z.one_inward hp hs ha hb)

lemma stroke_le {a b} (ha : z.Light a) (hb : z.Light b) {i} (g : 1 ≤ i) :
    z.stroke i ◃ z.berth (p := p) s a ≤ z.berth s b :=
  (z.stroke_anti g _).trans (z.one_inward hp hs ha hb)

lemma master_plain :
    z.ballast (z.countMaster p) ◃ z.plain (p := p) s ≤ z.stroke 8 ◃ z.plain s := by
  refine z.ballast_vs_gust (fun c k => ?_)
  have l : z.wideMaster ≤ z.fare p (z.countMaster p) := (z.fare_step ..).1
  rw [flag_canon,mul_one]
  trop [k.pitch hs,z.beats_full p c,z.ask_approx hp s]

lemma sea_plain : z.sea ≤ z.stroke 8 ◃ z.plain (p := p) s := by
  have e : z.earth ≤ z.plain (p := p) s := by rw [plain_eq]; exact le_sup_left
  rw [sea_formula]
  exact sup_le ((Wind.mono _ e).trans (z.master_plain hp hs)) (Wind.mono _ e)


lemma sea_berth {a} (ha : z.Light a) {i} (l : i < 8) :
    z.sea ≤ z.stroke i ◃ z.berth (p := p) s a :=
  (z.sea_plain hp hs).trans (z.stroke_inward hp hs (by trop) ha l)

omit hp hs in
lemma plain_roof {K : z.soil p} (h : z.ghost s ≤ K) :
    z.plain s ≤ K ⊔ z.earth := by rw [plain_eq,sup_comm]; exact sup_le_sup h le_rfl


end Params
end OAI.NumberTheory.RankCircuits.Square
