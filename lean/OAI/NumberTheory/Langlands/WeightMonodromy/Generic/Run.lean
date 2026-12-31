module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Fan
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Route.Thin

/-!
# Amplifying mass in the run

`Run.cap`: control mass in each regular coarse label by its density, using rain
on the whole high strip.

`Run.amplify`: if a set of useful places has mass ≥10/R, the quota at every
target low vertex is reached using only edges with a useful witness (across
individual high bands).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic

open Real Incidence
open scoped Classical

variable {V L : Type}

def mass (P : Route V L) (v : V) : ℝ :=
  (P.logP v * exp (-P.logP v)) * P.n v

def Live (p : Pace) (P : Route V L) (v : V) : Prop :=
  v ∈ P.active ∧ P.logP v ∈ Set.Icc p.T (p.T+2)

theorem mass_pos {P : Route V L} (h : P.Good) {v} (hv : v ∈ P.active) :
    0 < mass P v :=
  mul_pos (mul_pos (h.logP_pos v hv) (exp_pos _)) (h.npos v)

def Many (p : Pace) (D : Finset L) : Prop :=
  p.R⁻¹ ≤ D.card / (Nat.card L : ℝ)

abbrev Pace.lo (p : Pace) (Q : Side L) := p.board.low Q

abbrev Pace.hi (p : Pace) (D : Finset L) (j : Fin p.J) :=
  p.board.high ⟨p.band j, D⟩

abbrev Pace.Hi (p : Pace) (D : Finset L) :=
  Σ j, (p.hi D j).Vert

variable [Fintype V]

structure Run (p : Pace) (P : Route V L) (reg : Finset L → Prop)
    (D : Finset L) : Prop extends P.Regular reg where
  toFair : p.Fair
  scale : P.toScale = p.gauge
  many : Many p D
  labels : reg D

namespace Run

variable {p : Pace} {P : Route V L} {reg : Finset L → Prop} {D : Finset L}
  {Q : Side L}
  (h : Run p P reg D)

include h

theorem loChart (l : p.gauge.Low Q) : P.LowChart (p.lo Q) := by
  rw [h.scale]
  exact h.toFair.low_chart l

theorem hiChart (j : Fin p.J) : P.HighChart (p.hi D j) := by
  rw [h.scale]
  exact h.toFair.high_chart (h.toFair.high (.inr ⟨j,rfl⟩) h.many)

theorem cut (Q : Side L) (j) : P.LowCut (p.lo Q) (p.hi D j) :=
  Pace.cut (j:=j) h.scale h.toRanged Q rfl

theorem thin (l : p.gauge.Low Q) (j) : P.Thin (p.lo Q) (p.hi D j) :=
  ⟨h.toRanged,(h.loChart l).low,(h.hiChart j).high,
    (h.loChart l).quality.partition,(h.hiChart j).quality.partition,
    (h.loChart l).quality.fine,(h.hiChart j).quality.fine⟩

variable [Finite L]

theorem light (l : p.gauge.Low Q) (j) (z : (p.lo Q).Vert) :
    Light P.ε ((p.lo Q).lowMass P.vol z) (P.weight (p.lo Q) (p.hi D j) z) :=
  (h.thin l j).light_low (h.low (h.loChart l).low (h.hiChart j).high h.labels) (h.cut Q j) z

private theorem mass_bound {U : Side L} (l : P.Low Q) (r : P.High U)
    {v} (hv : v ∈ P.active) :
    mass P v ≤ 2 * U.horiz * P.lowShare Q U v := by
  have f := Route.factor_lower h.toGood l.toGood (l.ord h.toValid) r
  have hf : 1 ≤ 2 * P.factor Q U := by linarith [h.toValid.Rτ_tiny]
  calc
    _ ≤ (2 * P.factor Q U) * mass P v :=
      le_mul_of_one_le_left (mass_pos h.toGood hv).le hf
    _ = _ := by
      have := r.toGood.horiz_pos.ne'
      unfold Route.lowShare mass
      field_simp

theorem cap (Z : Finset L) (m : Many p Z) (r : reg Z) (g : L) (s : Finset V)
    (hs : ∀ v ∈ s, Live p P v ∧ P.frob v g ∈ Z) :
    ∑ v ∈ s, mass P v ≤ 20 * (Z.card / (Nat.card L : ℝ)) := by
  let U : Side L := ⟨p.strip,Z⟩
  let Q : Side L := ⟨p.late,D⟩
  have hu : P.High U := by rw [h.scale]; exact h.toFair.high (.inl rfl) m
  have l : P.Low Q := by rw [h.scale]; exact h.toFair.low (.inr rfl) h.many
  have rain := h.low l hu r Q.I.lo l.pos.lo_mem g
  let t := P.lowStar U Q.I.lo g
  have sub : s ⊆ t := by
    intro v hv
    obtain ⟨⟨a,b⟩,c⟩ := hs v hv
    exact Route.mem_lowStar.mpr ⟨a,p.project l.pos.lo_mem b,c⟩
  have bound : (∑ v ∈ t, P.lowShare Q U v) ≤ 2 := by
    have eps : P.ε ≤ 1 := by rw [h.scale]; exact h.toFair.small
    linarith [(abs_le.mp rain).2]
  calc
    _ ≤ ∑ v ∈ t, mass P v :=
      Finset.sum_le_sum_of_subset_of_nonneg sub fun _ hv _ =>
        (mass_pos h.toGood (Route.mem_lowStar.mp hv).1).le
    _ ≤ ∑ v ∈ t, 2 * U.horiz * P.lowShare Q U v :=
      Finset.sum_le_sum fun _ hv => h.mass_bound l hu (Route.mem_lowStar.mp hv).1
    _ ≤ 2 * U.horiz * 2 := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left bound (by have := hu.toGood.horiz_pos; positivity)
    _ = _ := by
      simp only [U,Side.horiz,Side.density,p.span]
      ring

theorem amplify (l : p.gauge.Low Q) (eq : Q.I = p.late) (z : (p.lo Q).Vert)
    (s : Finset V) (hs : ∀ v ∈ s, Live p P v ∧ P.frob v ((p.lo Q).label z) ∈ D)
    (hm : 10 / p.R ≤ ∑ v ∈ s, mass P v) :

    ∃ W : Finset (p.Hi D), (∀ i ∈ W, ∃ v ∈ s, P.Link (p.lo Q) (p.hi D i.1) z i.2 v) ∧
      (p.lo Q).lowMass P.vol z ≤ ∑ i ∈ W, P.weight (p.lo Q) (p.hi D i.1) z i.2 := by
  let W := Finset.univ.filter (fun i : p.Hi D =>
    ∃ v ∈ s, P.Link (p.lo Q) (p.hi D i.1) z i.2 v)
  refine ⟨W, fun i hi => (Finset.mem_filter.mp hi).2, ?_⟩
  let m := (p.lo Q).lowMass P.vol z
  have mp : 0 < m := (h.light l 0 z).pos
  let row (v) (i : p.Hi D) := P.portion (p.lo Q) (p.hi D i.1) z i.2 v
  have nn (v) (i) : 0 ≤ row v i := (h.thin l i.1).toOpen.portion_nonneg ..
  let c := 10 / p.R
  have cp : 0 < c := div_pos (by norm_num) p.Rpos
  unfold Route.weight
  rw [Finset.sum_comm]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    (fun v _ _ => Finset.sum_nonneg fun i _ => nn v i))
  change m ≤ ∑ v ∈ s, ∑ i ∈ W, row v i
  apply (mul_le_mul_iff_right₀ cp).mp
  rw [mul_comm c m]
  refine (mul_le_mul_of_nonneg_left hm mp.le).trans ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v hv
  obtain ⟨⟨live,win⟩,mem⟩ := hs v hv
  let x := ((p.lo Q).seg z).lo
  have qg := (h.thin l 0).low
  have hx : x ∈ (p.lo Q).seg z := (qg.seg_pos z).lo_mem
  have hx' : x ∈ p.late := by rw [← eq]; exact Seg.mem_mono (qg.seg_le z) hx
  obtain ⟨j,hj⟩ := p.partition.cover (p.project hx' win)
  have t := h.thin l j
  obtain ⟨k,hk⟩ := ((h.cut Q j).mem_lowStar_iff t.high hx).mp
    (Route.mem_lowStar.mpr ⟨live,hj,mem⟩)
  have hi : (⟨j,k⟩ : p.Hi D) ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,hv,hk⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun i _ => nn v i) hi) cp.le)
  have hz : 2 * (p.hi D j).horiz ≤ c := by
    have hu := t.hi.toGood.horiz_le
    rw [show (p.hi D j).I.span = p.step from p.span_band j] at hu
    calc
      _ ≤ 2 * (5/p.R) := mul_le_mul_of_nonneg_left
        (hu.trans (div_le_div_of_nonneg_left (by norm_num) p.Rpos p.Jlo)) (by norm_num)
      _ = _ := by unfold c; ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hz (nn v ⟨j,k⟩))
  change _ ≤ _ * P.portion (p.lo Q) (p.hi D j) z k v
  rw [Route.portion,ite_eq_left hk,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.mass_bound t.lo t.hi live) mp.le

end Run
end OAI.NumberTheory.Langlands.WeightMonodromy.Generic
