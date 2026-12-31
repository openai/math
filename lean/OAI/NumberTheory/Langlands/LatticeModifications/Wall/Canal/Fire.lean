module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Channel

/-!
# Hoist to Glaze and Smith firing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space Shape Ordnance Portico
variable {R : Roster} {S S' : Shape R} {T : Trait S} {T' : Trait S'}
  {O : Layer S} {O' : Layer S'} {M : Model O T} {N : Model O' T'}
  {U : Space R.k} {src : U ⟶ M.space}
variable {L : Layer S} {H : Model L T} {V : Space R.k} {v : V ⟶ H.space}
  {n : ℕ} {D : Setting R}

lemma ebb_holds {P : Arch M O' T' src} {J J'} (hold : P.Holds J J') (h : n ≤ O'.level) :
    (ebb n P h).Holds J J' := by
  intro k
  filter_upwards [hold k] with m hm
  obtain ⟨s,st⟩ := hm
  refine ⟨s,?_⟩
  intro _ _ _ _ field x y nz f loc red e a i ha
  obtain ⟨d,b,u,g,p⟩ := st field x y nz f loc red e a i ha
  let r := O'.forgetPlain h
  refine ⟨d,Actor.lower r.le b,u.lower r.le,?_,?_⟩
  · exact (r.lift _ _ _ _ _).symm.trans (congrArg _ g)
  · intro z hz hz' e
    erw [ebb,bend_actor,p z hz hz' e,Actor.lower_map]

namespace Hoist

variable {P : Arch M (.plain S' n) T' src} {s : Shift H v M src}
  {dot : Bows S S'} {p : Scan D L.reed} {q : Scan D O'.reed}
  (u : Hoist (channel P s) dot p q)

set_option backward.isDefEq.respectTransparency.types false in
def glaze :
    ((ebb _ P (ENat.natCast_le_natCast.mp u.le)).preArch s).Glaze O' where
  top := u.f
  map := u.map
  over := by
    refine u.base.trans ?_
    rw [Arch.preArch, pre_top, ebb, bend_top]
    rfl
  actor z := by
    refine (u.actor z).trans ?_
    rw [Arch.preArch,pre_topMap, Space.comp_app]
    rw [top_actor, ebb,bend_actor]
    rw [← P.sp_actor]
    change Actor.lower _ (Actor.lower le_rfl _) = _
    rw [Actor.lower_refl]
    rfl

variable {L' : Layer S} {X : Model L' T} {W : Space R.k} {w : W ⟶ X.space}
  {t : Shift X w H v} {p' : Scan D L'.reed}
  {Q : Portico X N w}

lemma helm (e : t.map.layer.reed.Reads p' p) (g : Q.Fired u.glaze t) :
    Helm P Q (t.trans s) dot p' q where
  deep := ENat.natCast_le_natCast.mp u.le
  reflects := g.reflectsShift
  bows := by
    intro _ _ _ _ _ a i j d m k h
    rw [g.top]
    refine u.takes (t.sp.app a) i j d m ?_ h
    change (H.gate v ≫ H.special.map).app _ = _
    rw [Space.comp_app,← Space.comp_app t.sp, t.gate_comm,Space.comp_app, ← Space.comp_app,
      t.map.special.over,Space.comp_app,k]
    exact e i d

end Hoist

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
