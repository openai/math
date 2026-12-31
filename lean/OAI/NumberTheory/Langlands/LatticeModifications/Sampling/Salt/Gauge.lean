module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt.Spring.Wind
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Cell
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Dest
import OAI.NumberTheory.Langlands.HingeCollect
import OAI.NumberTheory.Langlands.Steam
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-! Compute one terminal contribution under a scoped intersection. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt

open AG Space Wall Brackish _root_.CategoryTheory
open Wall.Reading

section
-- Private lemmas of Hinge.RootProof, also needed for this extension;
-- repeated to avoid changing merged API.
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


end

open MeasureTheory GD GD.Pixel

variable {R : Roster} {D : Setting R} {S : Shape R} {O : Layer S} [NeZero O.level]
  {σ : Type} {d : ℕ}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)] [ChartChow R.k]
  [ChartDimAPI R.k] [S.BedAPI] [R.Valid]
  {C : Coast D O σ d} {ω : Brine D} {ν : D.Trace}

@[expose] public def Isles (C : Coast D O σ d) : Prop :=
  ∀ p ≤ C.s, DimLE p.space (S.overhead O.level) → IrreducibleSpace p.space.Pt → Island C.r p

public lemma readable [Cup.API R.k] (h : Spring C) (t : Scoop C ω ν) (ex : Extends ω ν)
    (mild : MildOn C.r ω C.s) (isles : Isles C) :
    Readable t := by
  have smaller {p} (hp : p ≤ C.s) :=
    stage_narrow h.firm.sp (special_airy h.firm.sp) hp
  refine ⟨t.rules.valid.laws, fun hp => (smaller hp).comp t.stage, ?_⟩
  intro p hp hd hi
  have m := isles p hp hd hi
  refine ⟨m, ?_⟩
  intro x u eu c
  let b := p.inc ≫ C.Y.special.base
  let f := narrow hp ≫ t.f
  have st : Cup.Stage t.port.gd p.gd f := (smaller hp).comp t.stage
  have stage : Cup.Stage O.spAct.gd p.gd (p.inc ≫ C.Y.special.map) :=
    (smaller hp).comp h.stage
  have ff : f ≫ t.port.inc = p.inc ≫ C.Y.special.map := by
    rw [show f = _ from rfl,Category.assoc,t.image]
    rfl
  have loc : point x.pt ⊥ ∈ p.set := eu ▸ p.mem (point u ⊥)
  have op : IsOpen (x.stabilizer : Set R.JAll) := (m.vol x).1.isOpen
  have e : b.app u = x.badge.low O.level := by rw [x.low, ← eu]; rfl
  let I := Rf b (x.badge.low O.level)
  let y (v : I) := x.poles v (m := p.inc)
  have fin : RatFin b := m.unit.finite
  have : Finite I := fin _
  have : Nonempty I := ⟨u,e⟩
  let := Fintype.ofFinite I
  have cell : Cell p := ⟨h.firm.sp,hi,hd⟩
  have : Mono p.inc := (p.closed_inc h.firm.sp).mono
  have orbit v := (m.orbit x (y v) loc (p.mem (point v.val ⊥))).2
  have hit v : (x.dest (y v)).Nonempty := by
    obtain ⟨j,a,h,hj,-⟩ := orbit v
    exact ⟨j,a,h,hj⟩
  have hv := RootPt.dest_volume (t := y)
    (fun _ _ eq => Subtype.ext (app_injective p.inc (congrArg RootPt.pt eq)))
    (fun _ => rfl) hit (RootPt.dest_poles eu cell.cart) op
  have mf := mild x (le_iff.mp hp loc)
  have hm : ν (C.r.wingSample x.badge (p.inc ≫ C.Y.special.map) c) =
      Fintype.card I * ((S.wingNumber (p.inc ≫ C.Y.special.base) c u : ℝ) * ν.amount (x.event C.r)) := by
    have short : RatFin (p.inc ≫ C.Y.special.map) :=
      RatFin.of_comp (g := O.spBase) fin
    rw [meter C.r x ν short,← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun v _ => ?_
    obtain ⟨j,_,_,-,ev⟩ := orbit v
    have w : S.wingNumber (p.inc ≫ C.Y.special.base) c v = S.wingNumber (p.inc ≫ C.Y.special.base) c u := m.fixed ..
    have eq : ω.val ((y v).event C.r) = ω.val (x.event C.r) := by
      rw [ev, ω.invariant j (x.event_clopen C.r)]
    have bit : ν.amount ((y v).event C.r) = ν.amount (x.event C.r) := by
      rw [ex _ (x.event_clopen C.r) mf,ex _ ((y v).event_clopen C.r) (eq.symm ▸ mf),eq]
    change _ * ν.amount ((y v).event C.r) = _
    rw [w,bit]
  have orchard : Orchard.Cover (fun _ : Unit => x.badge)
      (f ≫ t.port.inc ≫ O.spBase) := by
    rw [← Category.assoc, ff]
    exact orchSingleton (Shape.Stand.screen_stage stage hd) cell.irred e
  change t.μ.cup.app p.gd f [] c = _
  rw [t.rules.screen st hd orchard.toOrchard orchard.sub, Fintype.sum_unique, ff, hv, hm]
  rw [mul_div_mul_left _ _ (show (Fintype.card I : ℝ) ≠ 0 from by positivity),
    ex _ (x.event_clopen C.r) mf]
  ring

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt
