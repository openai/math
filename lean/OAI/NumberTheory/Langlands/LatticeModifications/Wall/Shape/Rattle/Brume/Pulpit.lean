module

import OAI.NumberTheory.Langlands.AG.Separated

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Brume
import OAI.NumberTheory.Langlands.AG.Affine

/-!
# Actor law on perturbed charts, including through level change
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory

namespace Shape.Rattle.Brume

variable {R : Roster} {S : Shape R} {m : ℕ}
  {r : S.Rattle} {A : Ordnance S}
  {F G : R.Alg} (M : Model (Layer.plain S m) A.T)

/-- Holds the actor source data only. -/
def ax : Reframe m (tag M) :=
  ⟨fun _ x _ => x, by intros; rfl, by intros; rfl, by intros; rfl, by intros; rfl⟩

variable {M}
  (c d : r.Brume A M)
  (s : M.FlexLift A.N)

/-- Actual target, using compensated lift, same error. -/
def move : (ax M).gd.arr ⟶ total M where
  app a := (s.lift ((ax M).gd.src.app a).1 ((ax M).gd.src.app a).2 a.actor a.fits,
    ((ax M).gd.src.app a).2)
  naturality f a := Prod.ext (s.natural f _ _ a.actor a.fits).symm rfl

def pulpit : Space R.k := pb (pb.fst (ax M).gd.src c.site ≫ move s) d.site

def lo : pulpit c d s ⟶ c.U := pb.fst .. ≫ pb.snd ..
def hi : pulpit c d s ⟶ d.U := pb.snd ..
def act : pulpit c d s ⟶ (ax M).gd.arr := pb.fst .. ≫ pb.fst ..

lemma linked (z : pulpit c d s F) :
    c.Link d s ((lo c d s).app z) ((hi c d s).app z) ((act c d s).app z).actor := by
  let a := (act c d s).app z
  have e : (ax M).gd.src.app a = c.site.app ((lo c d s).app z) := z.1.1.2
  unfold Link
  rw [← e]
  exact ⟨a.fits,z.2⟩

variable [ChartedAPI R.k] [LandAPI S] {c d}
  (room : Ballroom M) (hc : c.Opened) (hd : d.Opened)
include room hc hd

lemma pulpit_geo :
    IsAffine (pulpit c d s) ∧ Blows (lo c d s ≫ c.site) := by
  have := room.total.qcSepScheme
  have sep := QcSepScheme.separated (X := total M)
  have aff := (hd.affine.affine .pt _).of_comp (f := d.site) sep
  refine ⟨(aff.base (pb.isPullback ..).flip).isAffine
    (((Reframe.coax_affine_src (ax M)).pb_snd _).isAffine hc.affine), ?_⟩
  have bs : Blows (ax M).gd.src := fun _ _ _ _ _ sq => (LandAPI.fresh _).toAiry.base sq
  exact (((hd.blows.base (pb.isPullback ..).flip).comp (bs.base (pb.isPullback ..))).comp hc.blows)

lemma pulpit_solve {k : ℕ∞} (i : k+1+2 ≤ m)
    (p : pulpit c d s F) :
    let x := (lo c d s).app p
    let y := (hi c d s).app p
    let a := (act c d s).app p
    ∃ b, r.Pitch (c.q'.app x) (Actor.lower (le_self_add.trans i) a.actor)
      ((c.showAt (k+1)).app x) ((d.showAt (k+1)).app y) b := by
  obtain ⟨ha,hb⟩ := pulpit_geo s room hc hd
  obtain ⟨ct,op⟩ := hb.on room.total.charted
  have ho : IsOpenMap (ptMap ((lo c d s ≫ c.site) ≫ prod.fst)) := by
    rw [ptMap_comp']
    exact room.stream.comp op
  obtain ⟨B,z,-,-,reg,un⟩ := room.valid.roof_universal ct ho ha
  obtain ⟨f,rfl⟩ := un p
  obtain ⟨b,pb⟩ := (linked _ _ _ z).solve_regular hc hd reg i
  dsimp only
  simp only [Hom.naturality]
  refine ⟨Actor.map f b, ?_⟩
  rw [show Actor.lower _ ((ax M).gd.arr.map f _).actor = Actor.map f (Actor.lower _ _) from
    (Actor.lower_map ..)]
  exact pb.map f

variable {s}

/-- Cylindrical arrow transfer. See `Pitch` for coherence properties. -/
theorem Link.transport {u : c.U F} {v : d.U F} {a : S.Actor m F}
    (l : c.Link d s u v a) {k : ℕ∞} (i : k+1+2 ≤ m) :
    ∃! b, r.Pitch (c.q'.app u) (Actor.lower (le_self_add.trans i) a)
      ((c.showAt (k+1)).app u) ((d.showAt (k+1)).app v) b := by
  have ha := l.acts.1.fits
  obtain ⟨h,eq⟩ := l
  let p : pulpit c d s F := ⟨(⟨(⟨c.site.app u,a,h⟩,u),rfl⟩,v),eq⟩
  obtain ⟨b,pb⟩ := pulpit_solve s room hc hd i p
  refine ⟨b,pb,fun _ hv => ?_⟩
  exact Pitch.unique hv pb (ha.lower _) (tag_matches _ _)

end Shape.Rattle.Brume

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
