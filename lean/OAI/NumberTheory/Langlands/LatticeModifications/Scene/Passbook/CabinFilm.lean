module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cabin
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook.Booth
public import OAI.NumberTheory.Langlands.LatticeModifications.Film.Box

import OAI.NumberTheory.Langlands.FareUtil
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.BookEuler
import OAI.NumberTheory.Langlands.MassBasic

/-!
# The pilot movie

As Booth, allowing the exchange rate;
also check the underlying Euler polynomial.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook

open _root_.Filter _root_.Topology _root_.CategoryTheory Lab Euler Film
open scoped CoeffNorm

variable {σ : Type} {L : Lab σ} {A : Scene L} {m : Seal.Mode}
  {D : ℕ} {d : Direction L} {P : A.Passbook d} {r : ℝ}

def Ferries (P : A.Passbook d) (m : Seal.Mode) (r : ℝ)
    (X : (A.sec m).C.Obj) (Y : ℕ → P.till.home.C.Obj) : Prop :=
  ∃ F, A.Ticket m P.till.home d.old P.seed r F ∧ VenueHelp.Ships _ _ _ Y (F.h.obj X)

structure AirlineView (P : A.Passbook d) (m : Seal.Mode) (D : ℕ) (r : ℝ) : Prop
    extends P.Valid m D where
  ready : A.Ready
  staffed : (A.sec m).Staffed
  receipt : A.SoldAt m P.till.home d.old P.seed r

namespace AirlineView

open Langlands

variable [BookLaw] (h : P.AirlineView m D r)

include h

theorem ferries (X) : ∃ Y, P.Ferries m r X Y := by
  obtain ⟨F,f⟩ := h.receipt
  obtain ⟨Y,e⟩ := VenueHelp.ships h.toValid.license (F.h.obj X)
  exact ⟨Y,F,f,e⟩

theorem pos : 0 < r := by
  obtain ⟨_,f⟩ := h.receipt
  exact (Venue.Leg.of_shows h.staffed h.toValid.license.staffed f.shows
    (L.tube_subset_ctube L.base_mem)).pos

variable {X : (A.sec m).C.Obj} {Y : ℕ → P.till.home.C.Obj}
  (e : P.Ferries m r X Y)

include e

theorem fare {z} (hz : z ∈ L.ctube) :
    Tendsto (fun i => P.till.home.P.fare (d.old z) (Y i)) UFrame.omega.f
      (𝓝 (r • (A.sec m).P.fare z X)) := by
  obtain ⟨F,f,y⟩ := e
  have k := Venue.Leg.of_shows h.staffed h.toValid.license.staffed f.shows
  exact ((k hz).fare X) ▸ VenueHelp.fare h.toValid.license y hz

variable [Finite σ]

theorem euler :
    Tendsto (fun i => watch d.old (P.till.home.P.χ (Y i))) UFrame.omega.f
      (𝓝 ((r : ℂ) • (A.sec m).P.χ X)) := by
  obtain ⟨F,f,y,rfl,⟨j⟩⟩ := e
  have v := h.toValid.license
  have k := Venue.Leg.of_shows h.staffed v.staffed f.shows
  have hx := h.staffed.bench.pull_χ v.staffed.bench (p := .id _) (Direction.Pass.refl d).safe
    (fun _ g => k (L.tube_subset_ctube g)) X
  have rid (p : MvPolynomial σ ℂ) : (Route.id σ).pull p = p := by
    apply MvPolynomial.funext
    intro z
    rw [← neg_neg z, Route.eval_pull]
    rfl
  rw [rid] at hx
  rw [← hx, ← v.staffed.bench.χ_iso j]
  refine (v.stock.inPrint.χ y).congr fun i => ?_
  change (((1 : ℝ) : ℂ) • d.old.pull (P.till.home.P.χ _)) = _
  rw [Complex.ofReal_one,one_smul,Route.pull,h.valid.direction.zero,neg_zero]
  rfl

variable [SealLaw] {s : d.desk.Script} (c : d.Eligible s)

include c

omit [Finite σ] in
lemma at_issue :
    Tendsto (fun i => P.till.register.pay s (Y i)) UFrame.omega.f
      (𝓝 ((r : ℂ) • P.issue m s X)) := by
  obtain ⟨F,f,y⟩ := e
  have b := h.valid.register.through_old c
  have via := (h.toValid.tender s).via h.ready h.toValid.license b f
  rw [← via, DG.DMap.collect_apply]
  rw [Complex.coe_smul,smul_smul,mul_inv_cancel₀ h.pos.ne',one_smul]
  exact VenueHelp.money h.toValid.license y b

lemma at_rune (l) :
    Tendsto (fun i => runeAt 0 l (watch d.old (P.till.register.read s (Y i)))) UFrame.omega.f
      (𝓝 ((r : ℂ) • P.issue m (d.scaleGloss l s) X)) := by
  refine (h.at_issue e (c.scaleGloss h.valid.direction l)).congr fun i => ?_
  rw [Register.pay,h.valid.register.scaleGloss c.sound,runeAt_watch,map_zero,runeAt_apply]

omit e [BookLaw] [SealLaw] in
lemma watch_degree (y) :
    (watch d.old (P.till.register.read s y)).totalDegree ≤ D :=
  (Film.watch_degree ..).trans (h.valid.register.degree_read c.sound _)

/-- The full reading polynomial, at pilot prices. -/
theorem watch_limit :
    Tendsto (fun i => watch d.old (P.till.register.read s (Y i))) UFrame.omega.f
      (𝓝 ((r : ℂ) • P.film m D X s)) := by
  rw [film, ← map_smul]
  exact tendsto_spool (.of_forall fun _ => h.watch_degree c _) (h.at_rune e c)

omit e

lemma rune_film (X) (l) :
    runeAt 0 l (P.film m D X s) = P.issue m (d.scaleGloss l s) X := by
  obtain ⟨Y,e⟩ := h.ferries X
  have u : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.pos.ne'
  apply smul_right_injective _ u
  dsimp only
  rw [← map_smul, film, ← map_smul]
  exact rune_spool (.of_forall fun _ => h.watch_degree c _) (h.at_rune e c) _

open Wall.Ordnance
open scoped NNRat

/-- Earlier rate bound. -/
lemma value [Module ℚ≥0 d.desk.E] [TillLaw] [Collapse.RateTheorem]
    (g : P.till.Equipped D)
    {y t R z x M a} {l : List (σ → ℝ)} (hz : z ∈ L.ctube)
    (o : d.Cheap s t R y)
    (p' : Box d.cone y R (d.old z) (d.old.lin x) (l.map d.old.vec) M a) (X) :
    ‖runeAt x l (P.film m D X s)‖ ≤
      rateCap t l.length D R M a * ((A.sec m).P.fare z X).m := by
  obtain ⟨Y,e⟩ := h.ferries X
  let B := rateCap t l.length D R M a
  have priced (i) : ‖runeAt x l (watch d.old (P.till.register.read s (Y i)))‖ ≤
      B * (P.till.home.P.fare (d.old z) (Y i)).m := by
    rw [runeAt_watch]
    have v := g.value_le p'.ok p'.aspect p'.point ((o.smul p'.unit).mono p'.lower) _ p'.asks (Y i)
    rw [List.length_map] at v
    exact v
  have v := le_of_tendsto_of_tendsto
    (tendsto_linear_degree (A := runeAt x l) (L := fun _ => runeAt x l)
      (.of_forall fun _ => h.watch_degree c _) (h.watch_limit e c) (fun _ => tendsto_const_nhds)).norm
    ((h.fare e hz).fare_m.const_mul _) (.of_forall priced)
  rw [map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg h.pos.le] at v
  apply (mul_le_mul_iff_right₀ h.pos).mp
  rw [mul_left_comm]
  exact v

omit c

theorem blend (X) {s t w z} (i : d.Eligible s) (j : d.Eligible t) (k : d.Eligible w)
    (b : d.desk.Blend s t z w) :
    P.film m D X s = P.film m D X t + z • P.film m D X w := by
  obtain ⟨Y,e⟩ := h.ferries X
  have u : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.pos.ne'
  apply smul_right_injective _ u
  dsimp only
  rw [smul_add,smul_comm (r : ℂ) z]
  apply tendsto_nhds_unique (h.watch_limit e i)
  refine ((h.watch_limit e j).add ((h.watch_limit e k).const_smul z)).congr fun a => ?_
  have v := h.valid.register
  rw [v.laws.blend i.sound j.sound k.sound (v.reads i.sound) (v.reads j.sound)
    (v.reads k.sound) b _ (v.top (Y a)), map_add,map_smul]

end AirlineView

theorem film_eq_of_issue [Finite σ] {d' : Direction L} {Q : A.Passbook d'}
    {f : d.desk.Hom d'.desk} (p : d.Pass d' (.id _) f) (v : d.Valid)
    (k : ∀ s, d.Eligible s → Q.issue m (f.script s) = P.issue m s)
    (D : ℕ) (X) {s} (c : d.Eligible s) :
    Q.film m D X (f.script s) = P.film m D X s := by
  unfold film
  refine congrArg _ (funext fun l => ?_)
  have e := p.scaleGloss l s
  rw [show l.map (Route.id σ).vec = l from List.map_id l] at e
  rw [← e,k (d.scaleGloss l s) (c.scaleGloss v l)]

end OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook
