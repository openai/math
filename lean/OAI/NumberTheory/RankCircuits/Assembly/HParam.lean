module

public import OAI.NumberTheory.RankCircuits.Assembly.Param
public import OAI.NumberTheory.RankCircuits.SPD.Chamber
public import OAI.NumberTheory.RankCircuits.NSA.Near
public import OAI.NumberTheory.RankCircuits.NSA.StdPart

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open NSA Growth
open scoped Topology

namespace Param

def vec (p : Param) := (p.h,p.v,p.θ,p.c)

instance : TopologicalSpace Param := .induced vec inferInstance

theorem continuous_vec : Continuous vec := continuous_induced_dom

@[fun_prop] theorem continuous_h : Continuous h := continuous_vec.fst
@[fun_prop] theorem continuous_v : Continuous v := continuous_vec.snd.fst
@[fun_prop] theorem continuous_θ : Continuous θ := continuous_vec.snd.snd.fst
@[fun_prop] theorem continuous_c : Continuous c := continuous_vec.snd.snd.snd
@[fun_prop] theorem continuous_row : Continuous row := by unfold row; fun_prop

variable {X : Type*} [TopologicalSpace X]

@[fun_prop] theorem continuous_mk {a b k u : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hk : Continuous k) (hu : Continuous u) :
    Continuous (fun x => mk (a x) (b x) (k x) (u x)) :=
  continuous_induced_rng.mpr (ha.prodMk (hb.prodMk (hk.prodMk hu)))

@[fun_prop] theorem continuous_shear {p : X → Param} {k : X → ℝ}
    (hp : Continuous p) (hk : Continuous k) :
    Continuous (fun x => (p x).shear (k x)) := by unfold shear; fun_prop

@[fun_prop] theorem continuous_dsq {r : X → ℝ} {p q : X → Param}
    (hr : Continuous r) (hp : Continuous p) (hq : Continuous q) :
    Continuous (fun x => dsq (r x) (p x) (q x)) := by unfold dsq; fun_prop

variable (n : Type*) [Fintype n] [DecidableEq n]

/-- Diagonal panel of a chamber point; shear stored separately. -/
def panel (p : Param) : Panel n := ⟨p.h,p.v,SPD.diagE (fun _ => p.c)⟩

@[fun_prop] theorem continuous_panel : Continuous (panel n) := by unfold panel; fun_prop

omit [Fintype n] in
lemma panel_shear (p : Param) (k : ℝ) : (p.shear k).panel n = p.panel n := rfl

lemma dsq_chamber (p q : Param) :
    ((p.panel n).chamber p.θ).dsq ((q.panel n).chamber q.θ) =
    dsq (Fintype.card n) p q := by
  simp [Panel.chamber,panel,Chamber.dsq,dsq,row,SPD.dsq_diagE]
  ring

end Param

abbrev HParam := Hy Param

namespace HParam

@[internal] def h (p : HParam) : ℝˢ := ★(Param.h p)
@[internal] def v (p : HParam) : ℝˢ := ★(Param.v p)
@[internal] def θ (p : HParam) : ℝˢ := ★(Param.θ p)
@[internal] def c (p : HParam) : ℝˢ := ★(Param.c p)
@[internal] def mk (a b k u : ℝˢ) : HParam := ★(Param.mk a b k u)
@[internal] def shear (p : HParam) (k : ℝˢ) : HParam := ★(Param.shear p k)
@[internal] def dsq (r : ℝˢ) (p q : HParam) : ℝˢ := ★(Param.dsq r p q)
@[internal] def panel (n : Type*) [DecidableEq n] (p : HParam) : Hy (Panel n) := ★(Param.panel n p)

lemma near_iff {p : HParam} {a : Param} :
    Near p a ↔ HasSt p.h a.h ∧ HasSt p.v a.v ∧ HasSt p.θ a.θ ∧ HasSt p.c a.c := by
  constructor
  · intro z
    exact ⟨(z.map Param.continuous_h.continuousAt).almost,
      (z.map Param.continuous_v.continuousAt).almost,
      (z.map Param.continuous_θ.continuousAt).almost,
      (z.map Param.continuous_c.continuousAt).almost⟩
  · rintro ⟨t,u,s,w⟩
    exact ((near_real.mpr t).pair ((near_real.mpr u).pair
      ((near_real.mpr s).pair (near_real.mpr w)))).map'
      (fun z => Param.mk z.1 z.2.1 z.2.2.1 z.2.2.2)
      (by fun_prop) (by standardize; rfl)

lemma ns_iff {p : HParam} :
    NS p ↔ p.h ≼ 1 ∧ p.v ≼ 1 ∧ p.θ ≼ 1 ∧ p.c ≼ 1 := by
  constructor
  · rintro ⟨_,i⟩
    obtain ⟨a,b,j,d⟩ := near_iff.mp i
    exact ⟨a.bdd,b.bdd,j.bdd,d.bdd⟩
  · rintro ⟨a,b,j,d⟩
    exact ⟨⟨_,_,_,_⟩,near_iff.mpr ⟨has_sts a,has_sts b,has_sts j,has_sts d⟩⟩

lemma dsq_near {r : ℝˢ} {p q : HParam} {r' : ℝ} {p' q' : Param}
    (hr : HasSt r r') (hp : Near p p') (hq : Near q q') :
    HasSt (dsq r p q) (Param.dsq r' p' q') :=
  (((near_real.mpr hr).pair (hp.pair hq)).map'
    (fun z => Param.dsq z.1 z.2.1 z.2.2) (by fun_prop)
    (show dsq r p q = _ from by standardize; rfl)).almost

lemma dsq_bdd {r : ℝˢ} {p q : HParam} (hr : r ≼ 1) (hp : NS p) (hq : NS q) :
    dsq r p q ≼ 1 := (dsq_near (has_sts hr) hp.choose_spec hq.choose_spec).bdd

lemma panel_near (n : Type*) [DecidableEq n] [Fintype n] {p : HParam} {p' : Param}
    (hp : Near p p') : Near (p.panel n) (p'.panel n) :=
  hp.map (Param.continuous_panel n).continuousAt

lemma shear_near {p : HParam} {p' : Param} {k : ℝˢ} {k' : ℝ}
    (hp : Near p p') (hk : HasSt k k') : Near (p.shear k) (p'.shear k') :=
  hp.map₂ (near_real.mpr hk) (f:=Param.shear) (by fun_prop)
