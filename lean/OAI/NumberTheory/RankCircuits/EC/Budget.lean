module
public import OAI.NumberTheory.RankCircuits.EC.Spray
public import OAI.NumberTheory.RankCircuits.EC.Overhead

/-!
# Paying for edges globally

Local meeting scalars only matter at edge, where integral.
Pay excess at infinity, shrink at other places as needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Job

open Real

variable {E : Env} {J : Job E}

lemma Fair.postage {v} (f : J.Fair v) (t) : J.postage t v = 0 := by
  obtain ⟨p,h,e,rfl⟩ := f; rw [postage_fin,ite_eq_right h]

lemma Fair.arch {v} (f : J.Fair v) (t) : Divisor.arch t v = 0 := by
  obtain ⟨_,_,_,rfl⟩ := f; rfl

lemma Fair.ultra {v} (f : J.Fair v) : Mist.Ultra v.abs := by
  obtain ⟨_,_,_,rfl⟩ := f
  constructor
  intro x y
  rw [←J.world_v,←J.world_v,←J.world_v,map_add,world]
  mist only

variable [PlaceAPI]

open Classical in
private lemma patch (D C : Divisor J.K) (pos : 0 ≤ D)
    (fair : ∀ v, 0 < D v → J.Fair v)
    (free : ∀ v, 0 < D v → C v = 0)
    (rich : adelicCost J.K ≤ C.deg - D.deg)
    (valid : Place J.K → J.K → Prop)
    (respects : ∀ v w : Place J.K, v.abs = w.abs → valid v = valid w)
    (localizes : ∀ v, 0 < D v → ∃ c, v.abs c ≤ 1 ∧ valid v c) :

    ∃ x ≠ 0, C.Cost x ∧
      ∀ v, 0 < D v → ∃ c, valid v c ∧ v.abs (x-c) ≤ exp (-D v) := by
  let b v := if 0 < D v then Classical.epsilon (fun c ↦ v.abs c ≤ 1 ∧ valid v c) else 0
  have good v (h : 0 < D v) : v.abs (b v) ≤ 1 ∧ valid v (b v) := by
    simpa [b,h] using Classical.epsilon_spec (localizes v h)
  obtain ⟨x,hx,e⟩ := PlaceAPI.approx (C-D) (by rwa [Divisor.deg_sub]) b
    (by filter_upwards [D.cofinite] with v hv; simp [b,hv])
    (fun {v w} h ↦ by unfold b; rw [h,D.consistent h,respects v w h])
  simp only [Divisor.sub_apply] at e
  refine ⟨x,hx,fun v ↦ ?_,fun v h ↦
    ⟨b v,(good v h).2,by simpa [free v h] using e v⟩⟩
  by_cases h : 0 < D v
  · have := (fair v h).ultra
    mist only [h,e v,(good v h).1,free v h]
  · have z : D v = 0 := le_antisymm (not_lt.mp h) (pos v)
    simpa [b,z] using e v

namespace Palette.Web

variable {P : J.Palette} {I : Type*} {L : ℝ} (w : P.Web I L)

def fare (i : I) := J.postage (E.height (pr (w.z i)) / 2)

omit [PlaceAPI] in
lemma fare_nonneg (i) : 0 ≤ w.fare i := J.postage_nonneg (by
  have := E.height_nonneg (pr (w.z i)); positivity)

omit [PlaceAPI] in
lemma eval_cost (i s q x) : (w.fare i).Cost (P.eval (w.z i) s q x) :=
  (P.eval_stamp (w.mem i) ..).cost

theorem ticket (i j s t) (U : ℝ)
    (budget : (w.edge i j (s-t)).deg
      + E.height (pr (w.z j)) / 2
      + E.height (pr (w.z i - w.z j))
      + ((J.k:ℝ)^12 + 2*(J.k:ℝ)^7 + 1) ≤ U) :
    ∃ a : J.K, a ≠ 0 ∧ ht a ≤ U ∧ ∀ x,
      (w.fare i + Divisor.arch U - w.fare j).Cost
        (a * J.lamp (w.z i - w.z j) x.val) ∧
      ∀ q, (w.fare i + Divisor.arch U - w.edge i j (s-t)).Cost
        (P.eval (w.z i) s q x - a * J.lamp (w.z i - w.z j) x.val * P.eval (w.z j) t q x) := by
  let D := w.edge i j (s-t)
  let R := J.postage (E.height (pr (w.z i - w.z j)))
  let C := Divisor.arch (U-1) - w.fare j - R

  have pos := w.pos i j (s-t)
  have fair := w.fair i j (s-t)
  have free : ∀ v, 0 < D v → C v = 0 := by
    intro v h
    have f := fair v h
    simp [C,R,f.arch,fare,f.postage]
  have rich : adelicCost J.K ≤ C.deg - D.deg := by
    simp only [C,D,R,fare,Divisor.deg_sub,Divisor.deg_arch]
    linarith only [J.postage_deg (E.height (pr (w.z j)) / 2),
      J.postage_deg (E.height (pr (w.z i - w.z j))), J.adelicCost_bound,budget]
  obtain ⟨a,ne,ca,approx⟩ := patch D C pos fair free rich
    (fun v c ↦ ∀ q x, v.abs (P.eval (w.z i) s q x -
      c * J.lamp (w.z i - w.z j) x.val * P.eval (w.z j) t q x) ≤ exp (-D v))
    (fun v w h ↦ by rw [h,D.consistent h])
    (w.meets i j s t)

  have up : 0 ≤ U-1 := by
    have d0 := Divisor.deg_mono pos
    rw [Divisor.deg_zero] at d0
    linarith only [d0,budget,E.height_nonneg (pr (w.z j)),
      E.height_nonneg (pr (w.z i - w.z j)),
      show 0 ≤ (J.k:ℝ)^12 + 2*(J.k:ℝ)^7 by positivity]
  have covered : (0 : Divisor J.K) ≤ Divisor.arch (U-1) := by
    rw [←map_zero Divisor.arch]
    exact Divisor.arch_mono up
  refine ⟨a,ne,?_,?_⟩

  · have cmp : C ≤ Divisor.arch (U-1) :=
      ((sub_le_self _ (J.postage_nonneg (E.height_nonneg _))).trans
        (sub_le_self _ (w.fare_nonneg j)))
    exact ((ca.mono cmp).ht_le covered).trans (by rw [Divisor.deg_arch]; linarith)
  intro x
  have gate : R.Cost (J.lamp (w.z i - w.z j) x.val) :=
    (J.lamp_stamp (J.paint_main (by rw [map_sub]; exact J.paint.sub_mem (w.mem i) (w.mem j)))
      (grid_mono J.d_dvd x.prop)).cost
  have ship : (w.fare i + Divisor.arch (U-1) - w.fare j).Cost
      (a * J.lamp (w.z i - w.z j) x.val) := by
    apply (ca.mul gate).mono
    unfold C
    rw [sub_add_cancel]
    gcongr
    exact le_add_of_nonneg_left (w.fare_nonneg i)
  constructor
  · exact ship.mono (by gcongr; exact Divisor.arch_mono (by linarith))
  intro q v
  have dst := w.eval_cost i s q x
  have src := w.eval_cost j t q x
  rw [Divisor.sub_apply]

  rcases lt_or_eq_of_le (pos v) with h|h
  · obtain ⟨c,hc,e⟩ := approx v h
    have f := fair v h
    have := f.ultra
    have l (k) : w.fare k v = 0 := f.postage _
    rw [Divisor.add_apply,l,f.arch,add_zero,zero_sub]
    have m (y r z : J.K) : y - a*r*z = (y - c*r*z) - (a-c)*r*z := by ring
    rw [m]
    have bg : R v = 0 := f.postage _
    mist only [e,hc q x,src v,gate v,l j,bg]
  · rw [←h,Divisor.zero_apply,sub_zero,sub_eq_add_neg]
    have second := ship.mul src
    rw [sub_add_cancel] at second
    have both := (dst.mono (le_add_of_nonneg_right covered)).add
      ((Divisor.cost_neg _).mpr second)
    refine both.mono ?_ v
    rw [add_assoc,←map_add]
    exact add_le_add le_rfl (Divisor.arch_mono (by linarith [Real.log_two_lt_d9]))

end Palette.Web
end OAI.NumberTheory.RankCircuits.EC.Job
