module

public import OAI.NumberTheory.Langlands.LatticeModifications.Quote
public import OAI.NumberTheory.Langlands.WireSys.Fan

/-!
# Arithmetic eligibility through a branch

Compare passage *at rate*, on either side of a mission across the branch.
Rewrite as a campaign victory, so the representative actual cuts can be
chosen as desired (via `Pays`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tender

open Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {B : Backdrop} [GenericKit.{0}] {o : Outpost B}
  {l : S.Scope o.p} {y : ℕ → S.QuakeShape}
  {I J : Type} {X : I → WireSys B.N} {U : UFrame I} {V : UFrame J}
  {k : Drop X (fun _ : J => o.sys)} {b : U.Branch V}
  {T : I → J → Terrain l y}
  {f : Supply.Face} {A : Badges} {z : I → Badge → ℕ}

abbrev descent
    (b : U.Branch V) (T : I → J → Terrain l y) (k : Drop X (fun _ : J => o.sys)) :
    Mission.Run X o l y := fun i => ⟨J, b.over i, T i, k i⟩

variable [VelocityKit.{0}]

theorem Pays.pass_iff
    {x : Bid S X (lot A z)}
    {p : Bid S (fun _ => o.sys) (lot A (z ∘ b.base))}
    (h : Pays k b x p) {t} (v : (descent b T k).Live U t z A) :
    Pass (hike (descent b T k)) U A z x ↔
    Pass (actual o (fun j => T (b.base j) j)) V A (z ∘ b.base) p := by
  let r := descent b T k
  obtain ⟨c, hc, hp⟩ := h
  let q : r.Actual (lot A z) := fun j => c j.1 j.2
  have takes : r.Takes U x q := hc
  refine (v.pass_iff x).trans ((v.wins takes).trans ?_)
  refine (Terrain.pass_iff o v.valid q).symm.trans (forall_congr' fun n => ?_)
  refine (U.eventually_bind.trans b.assemble.symm).trans ?_
  refine eventually_congr (hp.mono fun j e => ?_)
  exact iff_of_eq (congrArg _ e)

omit [VelocityKit] in
lemma climate_during {t} (h : Terrain.Climate V f (fun j => T (b.base j) j) t) :
    Terrain.Climate ((descent b T k).during U) f (descent b T k).site t where
  toLegal := h.toLegal
  venue z hz i d := U.eventually_bind.mpr (b.assemble.mp (h.venue z hz i d))
  side c hc := U.eventually_bind.mpr (b.assemble.mp (h.side c hc))
  colors c hc := tendsto_def.mpr fun _ s =>
    U.eventually_bind.mpr (b.assemble.mp (h.colors c hc s))

omit [VelocityKit] in
lemma Falls.descent {t} (h : Falls k b)
    (lim : Terrain.Climate V f (fun j => T (b.base j) j) t) (on : Terrain.On U f A z) :
    (descent b T k).Live U t z A :=
  Mission.Run.Works.live h (climate_during lim) on

theorem Pays.passage
    {x : Bid S X (lot A z)}
    {p q : Bid S (fun _ => o.sys) (lot A (z ∘ b.base))}
    {R : J → Terrain l y} {t}
    (h : Pays k b x p) (e : Pays k b x q)
    (kval : Falls k b) (lim : Terrain.Climate V f R t) (on : Terrain.On U f A z) :
    Pass (actual o R) V A (z ∘ b.base) p ↔ Pass (actual o R) V A (z ∘ b.base) q :=
  let v := kval.descent (T := fun _ => R) lim on
  (h.pass_iff v).symm.trans (e.pass_iff v)

end OAI.NumberTheory.Langlands.LatticeModifications.Tender

namespace OAI.NumberTheory.Langlands.WireSys.Fuze

open LatticeModifications Tender Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {B : Backdrop}
  {I J : Type} {X : I → WireSys B.N} {Y : J → WireSys B.N}
  {U : UFrame I} {V : UFrame J}

theorem Real.falls [RankQuotients.{0}] {g : Fuze X Y} {b : U.Branch V}
    (h : g.Real b) : Falls (g.drop b) b :=
  h.mono fun _ hi => hi.valid

theorem pays (g : Fuze X Y) (b : U.Branch V) {a} (x : Bid S X a) :
    Pays (g.drop b) b x (fun j => (g _ j).sp (x (b.base j))) :=
  ⟨fun i j => (g i j).sp (x i), .of_forall fun _ => facet_own ..,
    .of_forall fun _ => rfl⟩

end OAI.NumberTheory.Langlands.WireSys.Fuze
