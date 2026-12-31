module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Beat
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Return
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.VitalOne
public import OAI.NumberTheory.Langlands.LatticeModifications.Census.Ambi
public import OAI.NumberTheory.Langlands.Lot
import OAI.NumberTheory.Langlands.LatticeModifications.Census.Radiant.Warrant
import OAI.NumberTheory.Langlands.LatticeModifications.Quota

/-! Playing drums -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots

open Filter Campaign Wall Program

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes}

@[expose] public def Equity (l : S.Scope p) :=
  ∀ {I : Type} {U : UFrame I} {y} (r : Station I l y) {a} (_ : r.Valid U a)
    {B : Type} [Fintype B] [DecidableEq B] {g : Rise l B} (G : g.Guard y a.slots)
    {D : Diadem g} (k : Crown D) (X : D.Rig) (hx : k.on X),
    let w := k.ward X hx G r U a ⊤ G.views
    w.L ∈ X.farm.special.gd.weak ∧
      w.σ * w.C.gross w.L = r.s0.wage r.x ⊤ a

@[expose] public def ReturnLaw (l : S.Scope p) :=
  ∀ {I : Type} {U : UFrame I} {y} {r : Station I l y} {a} (_ : r.Valid U a)
    {B : Type} [Fintype B] [DecidableEq B] {g : Rise l B} (G : g.Guard y a.slots),
    Returns U r.v r.v0 G

variable {l : S.Scope p} {c : Census} {b : Bank}

/-- Paying one-sided anchors: widen coverage from Home to any inlet. -/
public lemma transfer {purse : Reserve} (ambi : c.Ambi) (ret : ReturnLaw l)
    {I : Type} {U : UFrame I} {y} {r : Station I l y} {a} {v : Viewport U}
    {A : Type*} [Lattice A] [Ranked A] [Lowers A] [OrderBot A]
    {P : Surface (U.Sky (r.poses a)) A}
    (hh : r.Hot U a purse v P)
    {B : Type} [Fintype B] [DecidableEq B] {g : Rise l B} (G : g.Guard y a.slots)
    {D : Diadem g} {k : Crown D} (hk : c.accept k) (fit : D.Fits (G.tags r.v0))
    (X : D.Rig) (hx : k.on X) :
    ∀ d x,
      let fee := (k.ward X hx G r U a purse G.views).fee d
      P.Covers x (r.Home U a) fee → ∀ t, P.Covers x (r.Inlet U a t) fee := by
  intro d x fee cov t
  obtain ⟨_,_,_,match_,steady,reg,trap,eq⟩ :=
    ambi.survey hk X hx G r.v0 r.s0 r.x purse a fit
      (fun i => hh.valid.legal _ (G.mem i)) (t ∘ G.slot) d
  exact switch (ret hh.valid G)
    (hh.vital (G.seesAt _ _) match_).cash steady reg trap eq cov t rfl

variable [GenericKit.{0}] [Serre.Available.{0}] [WarrantLaw.{0,0}]
    {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}

public theorem sonata
    (rankLaw : ∀ e : f.Single, e.D.RankLaw)
    (radio : f.Radio.{0} l)
    (vital : f.VitalOne.{0} l)
    (rad : c.Radiant)
    (equity : Equity l)
    (more : b = .double ∨ (c.Ambi ∧ ReturnLaw l)) :
    Drum b f l c := by
  intro _ _ U _ _ r a v hr one _ _ _ _ G D k hk fit X hx _
  let j := b.program r a U f v
  have valid : j.Valid :=
    fun e => hr.capsule_valid (fun i => rankLaw (e i)) _ _
  have hot (e) : r.Hot U a ⊤ v (sheet valid e).surface :=
    vital r (fun i => (e i).D) (fun i => (e i).has) v ⊤ hr (valid e)
      ((funext one).symm ▸ tendsto_const_nhds)
  obtain ⟨weak,price⟩ := equity r hr G k X hx
  refine beat j valid radio hr one
    (fun e => rad.warrant hk X hx G G.views fit (hot e))
    weak price (b.home ..)
    ?_
  intro e d x cov
  rcases more with rfl|⟨ambi,ret⟩
  · exact cov
  exact (Surface.covers_iUnion.mpr
    (transfer ambi ret (hot e) G hk fit X hx d x cov)).subdomain (b.subset_inlets r a U)

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
