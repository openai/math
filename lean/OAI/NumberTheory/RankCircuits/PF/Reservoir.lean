module

public import OAI.NumberTheory.RankCircuits.QPrice.Movement
public import OAI.NumberTheory.RankCircuits.PF.Game
public import OAI.NumberTheory.RankCircuits.PF.Chart

/-!
# Reservoir game

Finite actions: always a base stock (visible network at all ones).
Either stay there, add or remove a visible edge, or play a hidden-network
edge (removing a visible anchor cable if ending on the right). Fees
are such that if staying is optimal at given prices, then visible
lengths are correct within ε, hidden-network lengths within O(η),
with right end positioned at actual anchor distance.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

open Filter Topology
variable {S : Scene} {K : Type} [Field K]


open scoped Classical

def line (K : Type) [Field K] {D : Type} (x y : D) : Bundle D K :=
  (log 2)⁻¹ • lot (dpack (Layout.wire x y Bool) (wire_nz K)
    (by intro i; simp only [wire]; split; exact isIntegral_one; exact isIntegral_zero))

lemma line_nn (K : Type) [Field K] {D : Type} (x y : D) : 0 ≤ line K x y :=
  smul_nonneg (by cash) (lot_nn _)

lemma Air.send_line {D : Type} (a : Air K) (x y : D) :
    ship a.embed (line K x y) = cable a.L x y := by
  rw [line,map_smul, ship_lot,embed_pack,cable]
  have h : a.σ ∘ wire Bool K = wire Bool a.L := by
    funext i; simp [wire,apply_ite a.σ]
  congr 3


lemma Air.line {D : Type} (a : Air K) {k : ℝ} (p : QPrice D a.v a.na k) (x y : D) :
    a.ticket p (PF.line K x y) = p.dist x y := by
  rw [ticket, LinearMap.comp_apply,send_line,value_cable]

lemma name_cable {D D' : Type} (f : D → D') (x y) :
    ship (name f) (cable K x y) = cable K (f x) (f y) := by
  rw [cable,map_smul,ship_lot,name_pack,cable]
  simp [Layout.wire]

namespace Chart
variable (C : Chart S)

inductive Node where
  | start | stop | core (x : C.H)
  deriving Fintype

def posn : C.Node → ℝ
  | .start => 0
  | .stop => C.A
  | .core x => x.val + C.R

def pin : C.Node → C.Site
  | .start => .inl C.L
  | .stop => .inl C.U
  | .core x => .inr x

abbrev Edge := C.V × C.V

inductive Move where
  | stay
  | plus (e : C.Edge)
  | minus (e : C.Edge)
  | path (x y : C.Node)
  deriving Fintype

instance : Nonempty C.Move := ⟨.stay⟩

def reaches (x y : C.Node) : ℝ :=
  if (x = .stop ↔ y = .stop) then 0 else 1

lemma reaches_bounds (x y) : 0 ≤ C.reaches x y ∧ C.reaches x y ≤ 1 := by
  rw [reaches]
  split <;> constructor <;> cash

def anchor : C.Edge := (C.L,C.U)


section
variable (K) -- bundle

def lineV (e : C.Edge) : Bundle C.Site K := line K (.inl e.1) (.inl e.2)

def base : Bundle C.Site K := ∑ e, C.lineV K e

def wires : C.Move → Bundle C.Site K
  | .stay => C.base K
  | .plus e => C.base K + C.lineV K e
  | .minus e => C.base K - C.lineV K e
  | .path x y =>
    C.base K - C.reaches x y • C.lineV K C.anchor + line K (C.pin x) (C.pin y)

lemma wires_nn (m) : 0 ≤ C.wires K m := by
  have h (e) : 0 ≤ C.lineV K e := line_nn _ _ _
  have one (e) : C.lineV K e ≤ C.base K :=
    Finset.single_le_sum (fun i _ => h i) (Finset.mem_univ e)
  have base : 0 ≤ C.base K := Finset.sum_nonneg fun i _ => h i
  cases m with
  | stay => exact base
  | plus => exact add_nonneg base (h _)
  | minus => exact sub_nonneg.mpr (one _)
  | path x y =>
    exact add_nonneg (sub_nonneg.mpr
      ((smul_le_of_le_one_left (h _) (C.reaches_bounds x y).2).trans (one _))) (line_nn _ _ _)

end


def score (η : ℝ) : C.Move → ℝ
  | .stay => 0
  | .plus e => -C.d e.1 e.2 - C.ε
  | .minus e => C.d e.1 e.2 - C.ε
  | .path x y => C.A * C.reaches x y - |C.posn x - C.posn y| - η

def reservoir (K : Type) [Field K] (η : ℝ) : Game C.Site K C.Move :=
  ⟨C.wires K,C.wires_nn K,C.score η⟩

/-- Desired metric control for this chart. -/
structure Sound (d : C.Site → C.Site → ℝ) (η : ℝ) : Prop where
  visible (x y : C.V) : |d (.inl x) (.inl y) - C.d x y| ≤ C.ε
  core (x y : C.H) : |d (.inr x) (.inr y) - abs (x.val - y.val)| ≤ 2*η
  left (x : C.H) : d (.inl C.L) (.inr x) ≤ x.val + C.R + η
  right (x : C.H) :
    d (.inr x) (.inl C.U) ≤ d (.inl C.L) (.inl C.U) - (x.val+C.R) + η

lemma core_range (x : C.H) : 0 < x.val + C.R ∧ x.val + C.R < C.A := by
  constructor <;> cash [C.lo x,C.hi x,C.small] unfold [A]


lemma sound (a : Air K) {k : ℝ} (p : QPrice C.Site a.v a.na k) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ m, (C.reservoir K η).reward (a.ticket p) m ≤
      (C.reservoir K η).reward (a.ticket p) .stay) :
    C.Sound p.dist η := by
  simp only [Game.reward,reservoir] at h
  have path (x y) := h (.path x y)
  simp only [wires,score,map_add,map_sub,map_smul,lineV,Air.line,
    anchor,smul_eq_mul] at path
  have left (x : C.H) : p.dist (.inl C.L) (.inr x) ≤ x.val + C.R + η := by
    have := path .start (.core x)
    simp [reaches,pin,posn] at this
    cash [(C.core_range x).1]
  have right (x : C.H) :
      p.dist (.inr x) (.inl C.U) ≤ p.dist (.inl C.L) (.inl C.U) - (x.val+C.R) + η := by
    have := path (.core x) .stop
    simp [reaches,pin,posn] at this
    cash [(C.core_range x).2]
  refine ⟨?_,?_,left,right⟩
  · intro x y
    have lo := h (.minus (x,y))
    have hi := h (.plus (x,y))
    simp only [wires,score,map_add,map_sub,lineV,Air.line] at lo hi
    cash

  · have low (x y : C.H) : y.val - x.val ≤ p.dist (.inr x) (.inr y) + 2*η := by
      cash [p.dist_triangle (.inl C.L) (.inr x) (.inl C.U),
        p.dist_triangle (.inr x) (.inr y) (.inl C.U),left x,right y]
    intro x y
    have hi := path (.core x) (.core y)
    simp [reaches,pin,posn] at hi
    cash [low x y,low y x,p.dist_comm (.inr x) (.inr y)]


def dark : C.Move → ℝ
  | .path .. => 1
  | _ => 0

lemma dark_nn (m) : 0 ≤ C.dark m := by cases m <;> simp [dark]

def lit : C.Move → ℝ
  | .plus .. | .minus .. => 1
  | _ => 0

lemma lit_nn (m) : 0 ≤ C.lit m := by cases m <;> simp [lit]

lemma stay_live (μ : Toss C.Move) (h : μ.avg C.dark + μ.avg C.lit < 1) :
    μ .stay ≠ 0 := by
  intro hz
  rw [← Toss.add] at h
  have eq := μ.avg_congr (f := fun m => C.dark m + C.lit m) (g := fun _ => 1)
    (by intro m hm; cases m; contradiction; all_goals simp [dark,lit])
  rw [eq,Toss.const] at h
  exact lt_irrefl _ h

section light

variable [NumberField K]

def baseline : ℝ := ∑ e : C.Edge, C.d e.1 e.2

lemma stay_value (η : ℝ) :
    C.baseline - C.ε/100 ≤
      (C.reservoir K η).solo (cold K) C.P.frozen (.point .stay) := by
  simp only [Game.solo,reservoir,Game.stock,Toss.point_avg,score,add_zero,Air.Q,wires,
    base,map_sum,lineV,Air.send_line]
  have h := C.calibrated.lower
  simp only [net,C.inc,Pi.one_apply,one_smul] at h
  exact h


private def rates : C.Move → C.Edge → ℝ
  | .plus i => fun e => 1 + (if i = e then 1 else 0)
  | .minus i => fun e => 1 - (if i = e then 1 else 0)
  | _ => fun _ => 1

lemma light_value (η : ℝ) (μ : Toss C.Move) (h : μ.avg C.dark = 0) :
    (C.reservoir K η).solo (cold K) C.P.frozen μ + C.ε * μ.avg C.lit ≤
      C.baseline + C.ε/100 := by
  have clear (m) (hm : μ m ≠ 0) : C.dark m = 0 := by
    have z := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => smul_nonneg (μ.nn i) (C.dark_nn i))).mp h m (Finset.mem_univ _)
    exact (mul_eq_zero.mp z).resolve_left hm
  let y e := μ.avg (fun m => C.rates m e)
  have hr m e : 0 ≤ C.rates m e ∧ C.rates m e ≤ 2 := by
    cases m <;> dsimp [rates] <;> (try split_ifs) <;> constructor <;> cash
  have upper := C.calibrated.upper y
    (fun e => μ.ge fun _ => (hr ..).1)
    (fun e => μ.le fun _ => (hr ..).2)

  have stock : μ.avg (C.wires K) = ∑ e, y e • C.lineV K e := by
    have := μ.avg_congr (f := C.wires K)
      (g := fun m => ∑ e, C.rates m e • C.lineV K e)
      (by
        intro m hm
        have hm := clear m hm
        cases m <;> simp [wires,rates,base,add_smul,sub_smul,ite_smul,
          Finset.sum_add_distrib,Finset.sum_sub_distrib,dark] at hm ⊢)

    rw [this]
    simp only [y,Toss.avg, Finset.sum_smul, Finset.smul_sum,smul_eq_mul,mul_smul]
    rw [Finset.sum_comm]

  have s := μ.avg_congr (f := C.score η) (g := fun m =>
      C.baseline - C.ε * C.lit m - ∑ e, C.rates m e * C.d e.1 e.2)
      (by
        intro m hm
        have hm := clear m hm
        cases m <;> simp [score,rates,baseline,lit,add_mul,sub_mul,ite_mul,
          Finset.sum_add_distrib,Finset.sum_sub_distrib,dark] at hm ⊢
        cash)
  have split :
      μ.avg (fun m => ∑ e, C.rates m e * C.d e.1 e.2) = ∑ e, y e * C.d e.1 e.2 := by
    simp only [y,Toss.avg,smul_eq_mul,Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
  rw [Toss.sub,Toss.sub,Toss.const,Toss.mul,split] at s

  simp only [Game.solo,Game.stock,reservoir,Air.Q,s,stock,map_sum,map_smul,lineV,Air.send_line]
  change C.P.cold.Q (net ℂ (@Sum.inl C.V C.H) y) + _ + _ ≤ _
  rw [← C.inc]
  cash

end light


def lengthMove : C.Move → ℝ
  | .path x y => |C.posn x - C.posn y|
  | _ => 0

def touch : C.Move → ℝ
  | .path x y => C.reaches x y
  | _ => 0

def crosses (r : ℝ) (x y : C.Node) : ℝ :=
  if (C.posn x < r ↔ C.posn y < r) then 0 else 1

def cross (r : ℝ) : C.Move → ℝ
  | .path x y => C.crosses r x y
  | _ => 0

lemma cross_top : C.cross C.A = C.touch := by
  have p x : C.posn x < C.A ↔ x ≠ .stop := by
    cases x with
    | core x => simp [posn,(C.core_range x).2]
    | stop => simp [posn]
    | start => simp [posn,C.Apos]
  funext m; cases m <;> simp [cross,touch,crosses,reaches,p,not_iff_not]

section
open MeasureTheory Set


lemma crossIntegral (m : C.Move) :
    IntegrableOn (fun r => C.cross r m) (Ioc 0 C.A) ∧
    (∫ r in Ioc 0 C.A, C.cross r m) = C.lengthMove m := by
  cases m <;> try solve | simp [cross,lengthMove]
  case path x y =>
    have bounds (z : C.Node) : C.posn z ∈ Icc 0 C.A := by
      cases z with
      | core v => exact ⟨(C.core_range v).1.le,(C.core_range v).2.le⟩
      | start => exact ⟨le_rfl,C.Apos.le⟩
      | stop => exact ⟨C.Apos.le,le_rfl⟩
    let s := Ioc (min (C.posn x) (C.posn y)) (max (C.posn x) (C.posn y))
    have sub : s ⊆ Ioc 0 C.A := Ioc_subset_Ioc (le_min (bounds x).1 (bounds y).1)
      (max_le (bounds x).2 (bounds y).2)
    have e : (fun r => C.cross r (.path x y)) = s.indicator (fun _ => 1) := by
      funext r
      simp only [cross,crosses,s,indicator,mem_Ioc]
      grind
    rw [e]
    refine ⟨(integrable_const _).indicator measurableSet_Ioc,?_⟩
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right sub, setIntegral_const]
    simp [s,lengthMove]

    rcases le_total (C.posn x) (C.posn y) with h | h
    · rw [max_eq_right h,min_eq_left h,abs_of_nonpos (by cash)]
      cash
    rw [max_eq_left h,min_eq_right h,abs_of_nonneg (by cash)]

lemma cut (μ : Toss C.Move) :
    ∃ r ∈ Ioc 0 C.A,
      C.A * μ.avg (C.cross r) ≤ μ.avg C.lengthMove ∧
      μ.avg (C.cross r) ≤ μ.avg C.touch := by
  by_cases h : C.A * μ.avg C.touch ≤ μ.avg C.lengthMove
  · exact ⟨C.A,⟨C.Apos,le_rfl⟩,by rw [cross_top]; exact h,by rw [cross_top]⟩
  have hi (m) : Integrable (fun r => μ m • C.cross r m) (volume.restrict (Ioc 0 C.A)) :=
    (C.crossIntegral m).1.const_mul _
  have ht : IntegrableOn (fun r => μ.avg (C.cross r)) (Ioc 0 C.A) :=
    integrable_finsetSum _ (fun i _ => hi i)
  have he : (∫ r in Ioc 0 C.A, μ.avg (C.cross r)) = μ.avg C.lengthMove := by
    unfold Toss.avg
    rw [integral_finsetSum _ (fun i _ => hi i)]
    exact Finset.sum_congr rfl fun i _ => by rw [integral_smul, (C.crossIntegral i).2]
  obtain ⟨r,hr,b⟩ := exists_le_setAverage (by simp [C.Apos]) (by simp) ht
  rw [setAverage_eq,he] at b
  simp [C.Apos.le] at b
  exact ⟨r,hr,by cash [C.Apos],by cash [C.Apos]⟩

end


/-- Collapse hidden sites to anchors. -/
def foldSite (r : ℝ) : C.Site → C.Site
  | .inl x => .inl x
  | .inr x => if C.posn (.core x) < r then .inl C.L else .inl C.U

lemma fold_pin {r} (h : r ∈ Set.Ioc 0 C.A) (x : C.Node) :
    C.foldSite r (C.pin x) =
      if C.posn x < r then .inl C.L else .inl C.U := by
  cases x <;> simp [foldSite,pin,posn,h.1,not_lt.mpr h.2]

abbrev ColdPrice := QPrice C.Site (OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℂ) true 0

lemma dist_fold (p : C.ColdPrice) {r} (h : r ∈ Set.Ioc 0 C.A) (x y : C.Node) :
    p.dist (C.foldSite r (C.pin x)) (C.foldSite r (C.pin y)) =
      C.crosses r x y * p.dist (.inl C.L) (.inl C.U) := by
  have hp z : p.dist z z = 0 := by simp [p.dist_eq,p.width_singleton_na]
  rw [fold_pin _ h,fold_pin _ h]
  by_cases hx : C.posn x < r <;> by_cases hy : C.posn y < r <;>
    simp [hx,hy,crosses,hp]
  exact p.dist_comm ..

section

variable (t : unitInterval)

/-- Replace all path moves, fraction t by removing a visible anchor cable,
remainder by staying. -/
def relay : C.Move → Toss C.Move
  | .path .. => (Toss.point (.minus C.anchor)).blend (.point .stay) t t.prop.1 t.prop.2
  | m => .point m


lemma relay_dark (m) : (C.relay t m).avg C.dark = 0 := by
  cases m <;> simp [relay,Toss.blend_avg,Toss.point_avg,dark]

lemma relay_lit (m) : C.lit m ≤ (C.relay t m).avg C.lit := by
  cases m <;> simp [relay,Toss.blend_avg,Toss.point_avg,lit]
  exact t.prop.1

lemma relay_score (m) (η) :
    (C.relay t m).avg (C.score η) =
      C.score η m + C.lengthMove m + η * C.dark m - C.A * (C.touch m - t.val * C.dark m) := by
  cases m <;> simp [relay,Toss.blend_avg,Toss.point_avg,lengthMove,score,touch,dark,anchor,length]
  cash unfold [A]

variable [NumberField K]

def cool : Bundle C.Site K →ₗ[ℝ] Stock (Goods C.Site ℂ) := ship (cold K).embed

lemma cool_line (x y) : C.cool (line K x y) = cable ℂ x y :=
  (cold K).send_line ..

lemma fold_lineV (r e) :
    ship (PF.name (C.foldSite r)) (C.cool (C.lineV K e)) = C.cool (C.lineV K e) := by
  rw [lineV,cool_line,name_cable]; rfl

lemma fold_base (r) :
    ship (PF.name (C.foldSite r)) (C.cool (C.base K)) = C.cool (C.base K) := by
  simp only [base,map_sum,fold_lineV]


lemma relay_bill (p : C.ColdPrice) {r} (h : r ∈ Set.Ioc 0 C.A) (m) :
    bill (value p) (ship (PF.name (C.foldSite r)) (C.cool (C.wires K m))) =
      bill (value p) (C.cool ((C.relay t m).avg (C.wires K))) +
        p.dist (.inl C.L) (.inl C.U) * (C.cross r m - C.touch m + t.val * C.dark m) := by
  cases m <;> simp only [relay,Toss.blend_avg,Toss.point_avg,wires,map_add,map_smul,map_sub,
    fold_lineV,fold_base,touch,cross,dark,smul_eq_mul,mul_zero,add_zero,sub_zero]
  simp only [lineV,cool_line,name_cable,value_cable,dist_fold _ p h,anchor]
  cash

lemma relay_stock (μ : Toss C.Move) {r} (h : r ∈ Set.Ioc 0 C.A)
    (ht : t.val * μ.avg C.dark = μ.avg C.touch - μ.avg (C.cross r)) :
    (cold K).Q C.P.frozen (μ.avg (C.wires K)) ≤
      (cold K).Q C.P.frozen ((μ.bind (C.relay t)).avg (C.wires K)) := by
  have nn (ν : Toss C.Move) : 0 ≤ C.cool (ν.avg (C.wires K)) :=
    ship_nn _ ((C.reservoir K 0).stock_nn ν)
  have map : C.foldSite r ∘ C.P.inc = C.P.inc := by rw [C.inc]; rfl
  refine (C.P.cold.Q_collapse (nn μ) _ map).trans
    (C.P.cold.mono (ship_nn _ (nn μ)) (nn (μ.bind (C.relay t))) ?_)

  intro p
  change C.ColdPrice at p
  change bill (value p) (ship _ (C.cool (μ.avg _))) ≤
    bill (value p) (C.cool ((μ.bind _).avg (C.wires K)))
  -- expected bill after fold equals relay
  rw [Toss.linear,Toss.linear,Toss.linear]
  simp_rw [relay_bill _ t p h]
  rw [Toss.add,Toss.mul,Toss.add,Toss.sub,Toss.mul,ht]
  rw [sub_add_sub_cancel ..,sub_self,mul_zero,add_zero,Toss.bind_avg,← Toss.linear,← Toss.linear]

end

variable [NumberField K]

lemma surface (μ : Toss C.Move) (η : ℝ) :
    ∃ ν : Toss C.Move, ν.avg C.dark = 0 ∧ μ.avg C.lit ≤ ν.avg C.lit ∧
      (C.reservoir K η).solo (cold K) C.P.frozen μ + η * μ.avg C.dark ≤
        (C.reservoir K η).solo (cold K) C.P.frozen ν := by
  obtain ⟨r,h,hlo,hhi⟩ := C.cut μ
  have cr : 0 ≤ μ.avg (C.cross r) := by
    apply μ.ge
    intro m; cases m <;> simp [cross,crosses]
    split <;> cash
  have toc : μ.avg C.touch ≤ μ.avg C.dark := by
    apply μ.mono
    intro m; cases m <;> simp [touch,dark]
    exact (C.reaches_bounds ..).2

  obtain ⟨t,ht⟩ : ∃ t : unitInterval,
      t.val * μ.avg C.dark = μ.avg C.touch - μ.avg (C.cross r) := by
    rcases le_or_gt (μ.avg C.dark) 0 with e|e
    · exact ⟨0, by change 0 * _ = _; cash⟩
    exact ⟨⟨(_ - _) / μ.avg C.dark,by constructor <;> cash⟩, div_mul_cancel₀ _ e.ne'⟩
  refine ⟨μ.bind (C.relay t), ?_,?_,?_⟩
  · simp only [Toss.bind_avg, relay_dark, Toss.const]
  · rw [Toss.bind_avg]
    exact μ.mono (C.relay_lit t)
  · dsimp only [Game.solo,Game.stock,reservoir]
    rw [add_assoc]
    apply add_le_add (C.relay_stock _ _ h ht)
    simp only [Toss.bind_avg, relay_score,Toss.sub,Toss.add,Toss.mul,ht]
    cash


/-- Interior condition. If almost optimal in cold solo,
the stay move has positive weight. -/
lemma interior (μ : Toss C.Move) {η} (hη : 0 < η) (hle : η ≤ C.ε)
    (h : ∀ ν, (C.reservoir K η).solo (cold K) C.P.frozen ν ≤
      (C.reservoir K η).solo (cold K) C.P.frozen μ + η/10) :
    μ .stay ≠ 0 := by
  obtain ⟨ν,hd,hl,hs⟩ := C.surface (K := K) μ η
  have hn : 0 ≤ μ.avg C.dark := μ.ge C.dark_nn
  have h1 : μ.avg C.dark < 1/2 := by cash [h ν]
  have h2 : μ.avg C.lit < 1/2 := by
    cash [C.light_value (K := K) η ν hd,h (.point .stay),C.stay_value (K := K) η]
  exact C.stay_live μ (by cash)

end Chart
end OAI.NumberTheory.RankCircuits.PF
