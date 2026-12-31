module
public import OAI.NumberTheory.Langlands.Steam

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.StageBill
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.TraceBill
public import OAI.NumberTheory.Langlands.AG.Cup.Shift

/-! Local and global pullback with label-density condition. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading

open AG Space _root_.CategoryTheory MeasureTheory Set

variable {R : Roster} {S : Shape R} {D : Setting R} {O : Layer S}
    {X Y T U : Space R.k}

def landingSet (r : Reading D O) (u : Y ⟶ X) (g : Y ⟶ O.sp)
    (b : Badge S (baseAlg R.k)) (x : X (baseAlg R.k)) : Set D.Stone :=
  {d | ∃ y, u.app y = x ∧ g.app y = r.lands b d}

structure Mask (r : Reading D O) (ν : D.Trace) (c : ℝ)
    (f : X ⟶ S.atlas O.level) (u : Y ⟶ X) (g : Y ⟶ O.sp) : Prop where
  over : g ≫ O.spBase = u ≫ f
  inj (a b : Y (baseAlg R.k)) : u.app a = u.app b → g.app a = g.app b → a = b
  amount (b : Badge S (baseAlg R.k)) (x) : b.low O.level = f.app x →
    ν.amount (r.landingSet u g b x) = c

lemma landingClopen (r : Reading D O) (u : Y ⟶ X) (g : Y ⟶ O.sp)
    (b : Badge S (baseAlg R.k)) (x) : IsClopen (r.landingSet u g b x) := by
  let : PerfectRing (baseAlg R.k) R.p := inferInstanceAs (PerfectRing R.k R.p)
  have lc : IsLocallyConstant (r.lands b) :=
    IsLocallyConstant.iff_isOpen_fiber.mpr (r.lc b.inspector)
  let t := {z | ∃ y, u.app y = x ∧ g.app y = z}
  exact ⟨isOpen_compl_iff.mp (lc tᶜ),lc t⟩

variable {r : Reading D O} {ν : D.Trace} {c : ℝ}
  {f : X ⟶ S.atlas O.level} {u : Y ⟶ X} {g : Y ⟶ O.sp}

namespace Mask

open Langlands

lemma base (h : r.Mask ν c f u g) {a : T ⟶ X} {a' : U ⟶ Y} {v : U ⟶ T}
    (s : IsPullback a' v u a) :
    r.Mask ν c (a ≫ f) v (a' ≫ g) where
  over := by rw [Category.assoc,h.over,← Category.assoc,s.w,Category.assoc]
  inj y z hy e := s.app_ext (h.inj _ _ (by rw [← comp_app,← comp_app,s.w,comp_app,comp_app,hy]) e) hy
  amount b x e := by
    convert h.amount b (a.app x) e using 2
    ext d
    constructor
    · rintro ⟨y,rfl,w⟩
      exact ⟨_,by rw [← comp_app,← comp_app,s.w],w⟩
    rintro ⟨y,p,w⟩
    obtain ⟨z,rfl,rfl⟩ := s.exists_app _ _ p
    exact ⟨z,rfl,w⟩

lemma pb (s : IsPullback g u O.spBase f) : r.Mask ν (ν 1) f u g where
  over := s.w
  inj _ _ h h' := s.app_ext h' h
  amount b x e := by
    rw [ν.amount_eq (r.landingClopen ..)]
    apply congrArg
    ext d
    obtain ⟨y,p,q⟩ := s.exists_app _ _ ((r.spBase_lands b d).trans e)
    have : d ∈ r.landingSet u g b x := ⟨y,q,p⟩
    simp [LocallyConstant.coe_charFn,this]

section
variable [NeZero O.level] [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
    [ChartDimAPI R.k] [S.WhirAPI]

lemma sample (h : r.Mask ν c f u g)
    (w : S.Whir f) (hy : Charted Y) (hu : MiniEtale u)
    (b : Badge S (baseAlg R.k)) (z) :
    ν (r.wingSample b g (ECy.pull u z)) = c * S.gather f f z (b.low O.level) := by
  classical
  have := w.fin (b.low O.level)
  let := Fintype.ofFinite (Rf f (b.low O.level))
  let v (x : Rf f (b.low O.level)) := (S.wingNumber f z x : ℝ)
  have eq : r.wingSample b g (ECy.pull u z) =
      ∑ x, v x • LocallyConstant.charFn ℝ (r.landingClopen u g b x) := by
    ext d
    rw [Reading.sample,h.over,Shape.gather]
    have fin : RatFin g := .of_comp (h.over.symm ▸ (w.mini hy hu).fin)
    have := fin (r.lands b d)
    let := Fintype.ofFinite (Rf g (r.lands b d))
    rw [finsum_eq_sum_of_fintype,Rat.cast_sum]
    conv_rhs => rw [← LocallyConstant.evalₗ_apply (R := ℝ),map_sum]
    have term (x : Rf f (b.low O.level)) :
        (v x • LocallyConstant.charFn ℝ (r.landingClopen u g b x)) d =
          if d ∈ r.landingSet u g b x then v x else 0 := by
      split <;> rename_i e <;> simp [LocallyConstant.coe_charFn,e]
    simp_rw [LocallyConstant.evalₗ_apply,term,← Finset.sum_filter]
    let send (y : Rf g (r.lands b d)) : Rf f (b.low O.level) :=
      ⟨u.app y, by rw [← comp_app, ← h.over,comp_app,y.prop,spBase_lands]⟩
    refine Finset.sum_bij (fun y _ => send y)
      (fun y _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, y,rfl,y.prop⟩)
      (fun y _ y' _ e => Subtype.ext (h.inj _ _ (congrArg Subtype.val e)
        (y.prop.trans y'.prop.symm))) ?_ ?_
    · intro x hx
      obtain ⟨-,y,a,c⟩ := Finset.mem_filter.mp hx
      exact ⟨⟨y,c⟩,Finset.mem_univ _,Subtype.ext a⟩
    · exact fun y _ => congrArg _ ((S.whirLaw _).pull w hy hu z y)
  rw [eq,map_sum,Shape.gather,finsum_eq_sum_of_fintype,Rat.cast_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul, ← Setting.Trace.amount_eq,h.amount b x x.prop.symm,smul_eq_mul,mul_comm]

end
end Mask

variable [NeZero O.level] [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  [ChartDimAPI R.k] [S.Canvas] [S.BedAPI] [S.CanopyAPI] [RiseAPI R]
  {μ : Cup.Degree O.spAct.gd (S.overhead O.level)}

lemma Rated.mask_nil [Cup.API R.k] (d : r.Rated ν μ) (ho : O.Valid)
    {H : GD X} {I : GD Y} (hx : Cup.Stage (S.gd O.level) H f) (hy : Cup.Stage O.spAct.gd I g)
    (dx : DimLE X (S.overhead O.level)) (dy : DimLE Y (S.overhead O.level))
    (hu : MiniEtale u) (m : r.Mask ν c f u g) (z : ECy X (S.overhead O.level)) :
    μ.cup.app I g [] (ECy.pull u z) =
      c * (S.rawDegree O.level).cup.app H f [] z := by
  have st := Shape.Stand.stage hx dx
  obtain ⟨_,b,h⟩ := st.cover
  have h' : Orchard.Cover b (g ≫ O.spBase) := by rw [m.over]; exact h.pre u
  rw [d.screen_nil ho hy dy h',Shape.raw_nil hx dx h,Finset.mul_sum]
  simp only [m.sample st.whir hy.charted hu,mul_div_assoc]

variable [Steam R.k]

lemma Rated.mask [Cup.API R.k] (d : r.Rated ν μ) (ho : O.Valid)
    {H : GD X} {I : GD Y} (hx : Cup.Stage (S.gd O.level) H f) (hy : Cup.Stage O.spAct.gd I g)
    (hu : MiniEtale u) (m : r.Mask ν c f u g) :
    Cup.LocalShift (S.rawDegree O.level) μ H f I g (.etale u) c where
  valid := by rw [sub_self]; exact Steam.valid hx.charted hy.charted hu
  dim s _ h h' hd hn := by
    obtain rfl := sub_eq_zero.mp (hn.trans (sub_self _))
    exact Steam.dim h.charted h'.charted (Steam.base hx.charted hy.charted hu h.charted s) hd
  weigh s _ h h' hd hd' _ z := by
    rw [Cup.Tether.app_etale]
    exact d.mask_nil ho (h.comp hx) (h'.comp hy) hd hd'
      (Steam.base hx.charted hy.charted hu h.charted s) (m.base s) z

lemma Rated.raw (d : r.Rated ν μ) (ho : O.Valid) :
    Cup.Shift (S.rawDegree O.level) μ (.etale O.spBase) (ν 1) where
  valid := by rw [sub_self]; exact Steam.valid (S.bed _).charted ho.bed.charted ho.stem
  dim s hx dx hn := by
    obtain rfl := sub_eq_zero.mp (hn.trans (sub_self _))
    exact Steam.dim hx (ho.bed.charted.pullback hx (S.bed _).charted s)
      (Steam.base (S.bed _).charted ho.bed.charted ho.stem hx s) dx
  stable hx := hx.stable.preimage O.spBaseMap
  weigh {X Y f g u} s hx hy z := by
    have st := Shape.Stand.raw hx
    obtain ⟨_,b,h⟩ := st.cover
    have h' : Orchard.Cover b (g ≫ O.spBase) := by rw [s.w]; exact h.pre u
    have hu := Steam.base (S.bed _).charted ho.bed.charted ho.stem hx.charted s
    have m : r.Mask ν (ν 1) f u g := .pb s
    rw [Cup.Tether.app_etale,d.orchard h.toOrchard hy h'.sub,Shape.Canvas.mass hx h,
      Finset.mul_sum]
    simp only [m.sample st.whir hy.charted hu,mul_div_assoc]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading
