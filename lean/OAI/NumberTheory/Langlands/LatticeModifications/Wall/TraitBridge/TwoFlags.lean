module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge.Broaden
public import OAI.NumberTheory.Langlands.AG.Sturdy

/-!
# Comparing vertical linearisations
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {O P : Layer S} {T : Trait S} {N : Precision S}

namespace Lines
variable {k : Type} [CommRing k] {X Y Z W : Space k} {G : GD X} {H : GD Y} {I : GD Z} {J : GD W}
  {t : Parameter G} {u : Parameter H} {v : Parameter I}

lemma map_ext {f : X ⟶ Y} {a b : G.Map H f} (e : a.arr = b.arr) : a = b := by
  cases a; cases b; cases e; rfl

lemma pull_congr {f g : X ⟶ Y} (a : G.Map H f) (b : G.Map H g)
    (e : f = g) (h : a.arr = b.arr) (d : EPic H) :
    EPic.pull a d = EPic.pull b d := by
  cases e; cases map_ext h; rfl

lemma bare_pull {f : X ⟶ Y} (a : G.Map H f) (h : t.Away u f) (d : VDiv u) :
    VDiv.bare (VDiv.pull a h d) = VDiv.barePull h d := by
  have e : ((GD.fromDiscrete G (𝟙 _)).trans a : (GD.discrete X).Map H f)
      = GD.fromDiscrete H f :=
    map_ext (hom_ext fun _ => a.map_id)
  erw [VDiv.bare,VDiv.barePull,← VDiv.pull_comp]
  exact congrArg (fun i => VDiv.pull i _ d) e

lemma pulls {f : X ⟶ Y} {g : Y ⟶ Z} (a : G.Map H f) (h : t.Away u f)
    (k : u.Away v g) {d e} (p : VDiv.bare e = VDiv.barePull k d) :
    VDiv.bare (VDiv.pull a h e) = VDiv.barePull (h.comp k) d := by
  rw [bare_pull,VDiv.barePull_comp h k,← p]
  exact VDiv.barePull_comp h (g := 𝟙 _) (fun _ _ r => r) e

lemma compare (x : Function.Injective (VDiv.bare (t := t)))
    (y : Function.Bijective (VDiv.bare (t := u)))
    (z : Function.Bijective (VDiv.bare (t := v)))
    {g : X ⟶ Z} (a : G.Map I g) (r : t.Away v g)
    {i : Y ⟶ Z} (b : H.Map I i) (s : u.Away v i)
    {p : Z ⟶ Y} (l : v.Away u p) (m : i ≫ p = 𝟙 _)
    (j : Function.Bijective (VDiv.barePull (u := u.bare) (r.comp l)))
    {w : W ⟶ X} (c : J.Map G w) {q : W ⟶ Y} (d : J.Map H q)
    (eqi : q ≫ i = w ≫ g) (eqa : (d.trans b).arr = (c.trans a).arr) :
    Function.Bijective (VDiv.bare (t := t)) ∧
    ∀ h k, VDiv.barePull (r.comp l) h = VDiv.bare k →
      EPic.pull d (VDiv.cls h) = EPic.pull c (VDiv.cls k) := by
  constructor
  · refine ⟨x,?_⟩
    intro h
    obtain ⟨_,rfl⟩ := j.2 h
    rename_i h
    obtain ⟨k,rfl⟩ := y.2 h
    obtain ⟨u,e⟩ := z.2 (VDiv.barePull l k)
    exact ⟨_,(pulls a r l e).trans (VDiv.barePull_comp (r.comp l)
      (g := 𝟙 _) (fun _ _ i => i) k)⟩
  intro h k hk
  obtain ⟨n,e⟩ := z.2 (VDiv.barePull l h)
  have hi : VDiv.pull b s n = h := by
    apply y.1
    rw [pulls b s l e]
    generalize_proofs pf
    revert pf
    rw [m]
    exact fun _ => rfl
  rw [← x ((pulls a r l e).trans hk), ← hi,
    VDiv.cls_pull,VDiv.cls_pull,← EPic.pull_comp,← EPic.pull_comp]
  exact pull_congr _ _ eqi eqa _

end Lines

namespace Broaden

open Crewed

variable {M : Model O T} {m : ℕ} {D : Backdrop S} {Y : Relative O D}
    (s : M.Slack N m) (c : Comparison Y M)
    (e : D.base ⟶ S.inputs)

def drift (_s : M.Slack N m) : Y.space ⟶ (base M).space where
  app y := (c.map.app y,attenuate (R.margin m (M.flexBase.app (c.map.app y)))
    (e.app (Y.base.app y)))
  naturality f y := by
    refine Prod.ext (c.map.naturality ..) ?_
    exact (map_attenuate ..).trans (by
      erw [Ground.map_margin, ← M.flexBase.naturality,
        ← c.map.naturality,← e.naturality,← Y.base.naturality]) |>.symm

def center (M : Model O T) : M.space ⟶ (base M).space :=
  prod.lift (𝟙 _) (S.zeroInput _)

lemma rendezvous : M.spIncl ≫ center M = c.special ≫ drift c e s := by
  apply hom_ext
  intro A x
  have u : c.map.app (c.special.app x) = M.spIncl.app x :=
    congrArg (·.app x) c.incl
  refine Prod.ext u.symm ?_
  change 0 = attenuate (R.margin m (M.flexBase.app (c.map.app (c.special.app x)))) _
  rw [u,Wharf.zero,Ground.margin_zero,zero_attenuate]

variable {e} (r : Matches D T N e)
    (motion : ∀ {A} (y : Y.space A) (a : S.Actor O.level A) (ha : a.Fits (Y.input.app y)),
      c.map.app (Y.act.act a y ha) = s.toFlex.lift (c.map.app y) (e.app (Y.base.app y))
        a (c.tag r y ▸ ha))
    [LandAPI S] [ChartedAPI R.k] (h : Supports M)

lemma center_equivariant : M.act.Equivariant (act s h) (center M) :=
  Reframe.equivariant_mk (fun _ => Model.still ..)
    (fun _ _ _ => Prod.ext (h.valid.crisp.slack_zero s ..).symm rfl)

include motion

lemma drift_equivariant : Y.act.Equivariant (act s h) (drift c e s) := by
  apply Reframe.equivariant_mk (fun y => (T.nudge_margin ..).trans (c.tag r y).symm)
  intro A a y ha
  refine Prod.ext (motion y a ha) ?_
  let f z := attenuate (R.margin m (M.flexBase.app (c.map.app z)))
    (e.app (Y.base.app (z : Y.space A)))
  change f _ = f y
  simp only [f,c.t,Relative.t,comp_app,Relative.fix_here]

lemma compare [ClimateAPI S] (inj : Function.Injective (VDiv.bare (t := Y.param)))
    (vert : Function.Bijective (VDiv.barePull (u := M.farm.param.bare) c.away))
    (h : Supports M) :
    Function.Bijective (VDiv.bare (t := Y.param)) ∧
    ∀ d e, VDiv.barePull c.away d = VDiv.bare e →
      EPic.pull M.farm.gdSp (VDiv.cls d) =
        EPic.pull c.action.map (VDiv.cls e) := by
  let p : (farm s h).space ⟶ M.farm.space := prod.fst ..
  refine Lines.compare inj (mild h).bare (climate s h).bare
    (drift_equivariant s c r motion h).map (fun _ y u => c.away y u)
    (center_equivariant s h).map (fun _ _ => id)
    (p := p) (fun _ _ => id) rfl vert
    c.action.map M.farm.gdSp (rendezvous s c e) ?_
  apply hom_ext
  intro A a
  exact Reframe.Arrow.ext (congrArg (·.app a.src) (rendezvous s c e)) rfl

end Broaden
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge
