module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.StockFilm
public import OAI.NumberTheory.Langlands.WireSys.Loader
import OAI.NumberTheory.Langlands.WireSys.Loader.Charge
import OAI.NumberTheory.Langlands.HeckeLFunctions.Drum.Graph
import OAI.NumberTheory.Langlands.HeckeLFunctions.Drum.Bridge.Cross
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Loading jets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Stock

open scoped Ac ENNReal
open ArithmeticIntersections Arith Scope
variable {C : Ac.{0}} [Tensor C]
  {S S' : Scope C} {R R' : Arith}
  {X Y H : C} {m : ℝ} {P : S.Paint R} {P' : S'.Paint R'}
  {s : Stock P H} {s' : Stock P' H}

def Loaded (s : Stock P H) (L : S.sys.Loader S.sys H) : Prop :=
  ∀ {X} (p : S.Cut X), (P.bundle X).Rational (P.chip p) → L.cut p = s.entry p

theorem cross (f : AddMap R R') (h : s.Hinge s' f.c)
    (l : s'.Law m) {p} (hp : (P.bundle X).Rational (P.chip p))
    (w : IsoA (f.c (wb P X)) (wb P' Y)) {p'}
    (eq : P'.chip p' =
      ((f.bundle (P.bundle X)).map (P'.bundle Y) w.hom).push (f.g.sub (P.chip p))) :
    (P'.bundle Y).Rational (P'.chip p') ∧
    s'.entry p' = h.carry w (s.D.jet (P.bundle X) (P.chip p)) := by
  have r : (P'.bundle Y).Rational (P'.chip p') := by
    rw [eq]
    exact (rat_bundle f hp).push _ _
  refine ⟨r, ?_⟩
  have cancel := ((f.bundle (P.bundle X)).mapIso (P'.bundle Y) w).hom_monic.pull_push
  unfold Hinge.carry
  rw [h.b.jet_pull f l.toLaw h.exact hp r w.hom (by rw [eq]; exact cancel _)]
  erw [(h.follow w).hom_epic.push_pull]
  rfl

namespace Law
variable (l : s.Law m) {p q : S.Cut X}
include l

theorem entry_cyl (hp : (negative P).mem p) (Y : C) :
    s.entry (S.sys.ten.cyl Y p) = S.sys.ten.cyl12 Y (s.entry p) := by
  obtain ⟨h,e⟩ := l.cyl Y
  exact (cross _ h l hp _ (cyl_chip P p Y)).2.trans (e _)

theorem entry_inf (hp : (negative P).mem p) (hq : (negative P).mem q) :
    s.entry (p ⊓ q) = s.entry p ⊓ s.entry q := by
  unfold entry Paint.chip
  rw [P.emb.app_inf, l.toLaw.jet_inf hp hq, l.inf]

theorem entry_pre (hp : (negative P).mem p) (f : Mor Y X) :
    s.entry (S.sys.pre f p) = S.sys.pre (H ◁ₐ f) (s.entry p) := by
  unfold entry Paint.chip
  rw [P.emb.app_pre, ← l.pre]
  erw [l.toLaw.jet_pull hp _ ((wb P).map f)]
  rfl

theorem entry_rank (hp : (negative P).mem p) :
    rk (s.entry p) = S.sys.mass H * rk p := by
  unfold entry
  rw [← ENNReal.ofReal_eq_ofReal_iff (S.sys.rk_nonneg _)
     (mul_nonneg (S.sys.mass_nonneg _) (S.sys.rk_nonneg _)),
    ← l.weight, l.mass, ← P.emb.rk_app p]
  exact l.toLaw.jet_length hp

theorem exists_loaded [R.IsDense] (whole : P.emb.Surjective)
    [S.sys.Complete] :
    ∃ L, s.Loaded L := by
  let N := negative P
  let cut {X} (p : N.sys.pred X) := s.entry (N.incl p)
  have cyl {X} (Y : C) (p : N.sys.pred X) :
      cut (N.sys.ten.cyl Y p) = S.sys.ten.cyl12 Y (cut p) := l.entry_cyl p.2 Y
  have inf {X} (p q : N.sys.pred X) : cut (p ⊓ q) = cut p ⊓ cut q := l.entry_inf p.2 q.2
  have pre {X Y} (f : Mor Y X) (p : N.sys.pred X) :
      cut (N.sys.pre f p) = S.sys.pre (H ◁ₐ f) (cut p) := l.entry_pre p.2 f
  let k : N.sys.Loader S.sys H :=
    ⟨cut, fun _ => rfl, fun p => l.entry_rank p.2, inf, pre, cyl⟩
  obtain ⟨L,e⟩ := k.extend N.incl (negative_dense whole)
  exact ⟨L,fun p hp => e ⟨p,hp⟩⟩

end Law

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Stock
