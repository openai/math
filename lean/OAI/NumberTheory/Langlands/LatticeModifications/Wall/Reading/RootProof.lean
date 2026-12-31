module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading.LensSame
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Dest
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.StageBill
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.RootRate
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-! The calibrated screen fee of one orbit through a specified root. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading

open AG _root_.CategoryTheory Space MeasureTheory

variable {R : Roster} [ChartDimAPI R.k] {S : Shape R} {X : Space R.k}

private lemma orchSingleton [S.BedAPI]
    {l : ℕ} [NeZero l] {f : X ⟶ S.atlas l}
    (st : S.Stand f) (hi : IrreducibleSpace X.Pt)
    {b : Badge S (baseAlg R.k)} {u : X (baseAlg R.k)}
    (e : f.app u = b.low l) :
    Orchard.Cover (fun _ : Unit => b) f := by
  have h := st.eye hi
  have eq : b.canopy l = closure (Set.range (ptMap f)) := by
    rw [Badge.canopy,beneath]
    apply (S.bed _).minimal h ((S.gd l).isClosed_hull _) ((S.gd l).stable_hull _)
    · exact GD.hull_min (Set.singleton_subset_iff.mpr
        (subset_closure ⟨_,by rw [ptMap_ratPt,e]⟩)) h.closed h.stable
    · exact ⟨_,(S.gd l).mem_hull_singleton _⟩
  rw [← eq] at h
  refine ⟨⟨fun _ _ ne => (ne (Subsingleton.elim ..)).elim,
    fun _ => h.irred,fun _ => h.dim⟩,?_⟩
  rw [Set.iUnion_const,eq]
  exact subset_closure

variable {O : Layer S} {Y : Special O} {D : Setting R}
  (r : Reading D O) {m : X ⟶ Y.space}

omit [ChartDimAPI R.k] in
private lemma fiber_event (x : RootPt Y (baseAlg R.k)) (W : X (baseAlg R.k) → ℝ)
    [Fintype (Rf (m ≫ Y.base) (x.badge.low O.level))]
    (d : D.Stone) :
    (∑ᶠ v : Rf (m ≫ Y.map) (r.lands x.badge d), W v) =
      ∑ v : Rf (m ≫ Y.base) (x.badge.low O.level), W v *
        LocallyConstant.charFn ℝ ((x.poles v).event_clopen r) d := by
  classical
  let T := Rf (m ≫ Y.base) (x.badge.low O.level)
  let P (v : T) := d ∈ (x.poles v).event r
  have hm (v : T) : P v ↔ r.lands x.badge d = (m ≫ Y.map).app v := Iff.rfl
  let e : {v // P v} ≃ Rf (m ≫ Y.map) (r.lands x.badge d) :=
    { toFun := fun v => ⟨v.val, ((hm _).mp v.prop).symm⟩
      invFun := fun v => ⟨⟨v, by
        change O.spBase.app ((m ≫ Y.map).app v.val) = _
        rw [v.prop,r.spBase_lands]⟩,v.prop.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let := Fintype.ofEquiv _ e
  rw [finsum_eq_sum_of_fintype,← Equiv.sum_comp e]
  change (∑ v : {v // P v}, W v.val) = ∑ v : T, _
  rw [← Finset.sum_subtype (Finset.univ.filter P) (by simp) (fun v : T => W v), Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [LocallyConstant.coe_charFn,Set.indicator_apply]
  dsimp [P]
  split <;> simp

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  [NeZero O.level]

omit [ChartDimAPI R.k] in
private lemma meter (x : RootPt Y (baseAlg R.k)) (ν : D.Trace)
    (hf : RatFin (m ≫ Y.map)) (c : ECy X (S.overhead O.level))
    [Fintype (Rf (m ≫ Y.base) (x.badge.low O.level))] :
    ν (r.wingSample x.badge (m ≫ Y.map) c) =
      ∑ v : Rf (m ≫ Y.base) (x.badge.low O.level),
        S.wingNumber (m ≫ Y.base) c v * ν.amount ((x.poles v).event r) := by
  have eq : r.wingSample x.badge (m ≫ Y.map) c =
      ∑ v : Rf (m ≫ Y.base) (x.badge.low O.level),
        (S.wingNumber (m ≫ Y.base) c v : ℝ) •
          LocallyConstant.charFn ℝ ((x.poles v).event_clopen r) := by
    ext d
    rw [sample, Shape.gather]
    change _ = LocallyConstant.evalₗ ℝ d (∑ _ : Rf _ _, _)
    rw [map_sum]
    refine Eq.trans ?_ (fiber_event r x (m := m) (fun y => S.wingNumber (m ≫ Y.base) c y) d)
    have := hf (r.lands x.badge d)
    let := Fintype.ofFinite (Rf (m ≫ Y.map) (r.lands x.badge d))
    rw [finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,Rat.cast_sum]
    rfl
  rw [eq,map_sum]
  exact Finset.sum_congr rfl fun v _ => by
    rw [ν.amount_eq (RootPt.event_clopen ..), map_smul, smul_eq_mul]

lemma Rated.tariff [ECyAPI R.k] [RiseAPI R] [Steam R.k] [Cup.API R.k]
    [S.BedAPI] [S.Canvas] [S.CrossingLaw] [LensDimAPI R.k] [R.Valid]
    {r : Reading D O} {ν μ} (hr : r.Rated ν μ) (hν : D.Balanced ν) (ho : O.Valid)
    {H : GD X} {F : H.Map Y.gd m} (hc : Cup.Cart F)
    (hinj : Function.Injective (m.app (A := baseAlg R.k)))
    (hx : Cup.Stage O.spAct.gd H (m ≫ Y.map))
    (hd : DimLE X (S.overhead O.level)) (hi : IrreducibleSpace X.Pt)
    {x : RootPt Y (baseAlg R.k)} {u : X (baseAlg R.k)} (eu : m.app u = x.pt)
    (hop : IsOpen (x.stabilizer : Set R.JAll)) (c : ECy X (S.overhead O.level)) :
    μ.cup.app H (m ≫ Y.map) [] c =
      ν.amount (x.event r) / R.Haar.real x.stabilizer *
        S.wingNumber (m ≫ Y.base) c u := by
  have st : S.Stand (m ≫ Y.base) := Shape.Stand.screen_stage hx hd
  have e : (m ≫ Y.base).app u = x.badge.low O.level := by rw [comp_app,eu,x.low]
  let I := Rf (m ≫ Y.base) (x.badge.low O.level)
  have hn := st.whir.fin
  have hf : RatFin (m ≫ Y.map) := RatFin.of_comp (g := O.spBase) hn
  have : Finite I := hn _
  have : Nonempty I := ⟨u,e⟩
  let := Fintype.ofFinite I
  have on := RootPt.poles_dest eu hc hx.charted hd hi
  have hv := RootPt.dest_volume (x := x) (t := x.poles (m := m))
    (fun _ _ eq => Subtype.ext (hinj (congrArg RootPt.pt eq)))
    (fun _ => rfl) on (RootPt.dest_poles eu hc) hop
  have hm : ν (r.wingSample x.badge (m ≫ Y.map) c) =
      Fintype.card I * ((S.wingNumber (m ≫ Y.base) c u : ℝ) * ν.amount (x.event r)) := by
    rw [meter r x ν hf, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun v _ => ?_
    obtain ⟨j,hj⟩ := on v
    have eq : S.wingNumber (m ≫ Y.base) c v = S.wingNumber (m ≫ Y.base) c u :=
      sameWing ho hx hd hi c v u x.badge v.prop.symm e.symm
    rw [RootPt.dest_amount r hν hj,eq]
  rw [hr.screen_nil ho hx hd (orchSingleton st hi e), Fintype.sum_unique,hv,hm]
  rw [mul_div_mul_left _ _ (show (Fintype.card I : ℝ) ≠ 0 from by positivity)]
  ring

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading

end

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading

open AG _root_.CategoryTheory Space

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  [ChartDimAPI R.k] [ECyAPI R.k] [RiseAPI R] [Steam R.k] [Cup.API R.k]
  {S : Shape R} [S.BedAPI] [S.Canvas] [S.CrossingLaw] [LensDimAPI R.k] [R.Valid]
  {O : Layer S} [NeZero O.level] {D : Setting R}

theorem Rated.rootRate {r : Reading D O} {ν μ} (hr : r.Rated ν μ)
    (ho : O.Valid) (hν : D.Balanced ν) : Sampling.RootRate r (D.weight ν) μ where
  valid := hr.valid
  nonneg := hν.weight_nonneg
  rate Y hy s hp hd hi z x p ht _ u hu v hx := by
    have hc := Y.equivariant.actor_cart
    have ha := hc.airy hr.valid.fresh.toAiry
    have hc' : Cup.Cart s.map := Cup.cart_red hy ha s.closed s.stable
    have st : Cup.Stage O.spAct.gd s.gd (s.inc ≫ Y.map) :=
      ⟨hy.red s.closed.isLocallyClosed,hp,_,hc'.trans hc⟩
    have hj := hy.red_closed s.closed
    have := hj.mono
    have ir : IrreducibleSpace s.space.Pt :=
      spread_irred hj.pt.isInducing (by rw [range_red]; exact hi)
    have op : IsOpen (x.stabilizer : Set R.JAll) := by rw [← ht.1]; exact p.openK
    rw [hr.tariff hν ho hc' (app_injective _) st hd ir (u := u.app v) hx op z,
      Setting.weight,ht.1,ht.2]
    have w : S.Whir (s.inc ≫ Y.base) := (Shape.Stand.screen_stage st hd).whir
    have e : (s.inc ≫ Y.base).app (u.app v) = x.badge.low O.level :=
      (congrArg Y.base.app hx).trans x.low.symm
    rw [(S.whirLaw _).chart w hu z v,e]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading

end
