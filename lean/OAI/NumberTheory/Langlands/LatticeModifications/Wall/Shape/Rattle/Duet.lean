module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Pitch
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Place
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Thrum
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ArchActor

/-!
# Solving on the arrow space (also across charts)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory

namespace Shape.Rattle

variable {R : Roster} {S : Shape R} {r : S.Rattle}

variable {T : Trait S} {T' : Trait r.dst} {m : ℕ}
  {M : Model (Layer.plain S m) T} {k : ℕ∞} {B C : R.Alg}

structure Hall (M : Model (Layer.plain S m) T) : Prop where
  valid : M.Valid
  sep : Separated (toPt M.space)
  airy : M.gd.Airy

namespace Coax

structure Reeds (c : r.Coax M) : Prop where
  affine : IsAffine c.U
  blows : Blows c.src
  joins {B : _} (x : c.U B) :
    r.Joins (T.input.app (c.t.app x)) (c.x.app x) (c.y.app x)
  spaced {B : _} (x : c.U B) :
    IsRegular (show R.Coord B from c.t.app x) →
    r.Spaced (T.input.app (c.t.app x))

variable {c d : r.Coax M}

set_option backward.isDefEq.respectTransparency.types false in
lemma action {x : c.U B} {y : d.U B} (a : M.gd.arr B)
    (hx : M.gd.src.app a = c.src.app x) (hy : M.gd.tgt.app a = d.src.app y) :
    c.t.app x = d.t.app y ∧
      Haul (T.input.app (c.t.app x)) (c.x.app x) (d.x.app y) a.actor := by
  have : (M.gdMap.arr.app a).actor = a.actor := Actor.lower_refl _
  unfold t Coax.x
  simp only [comp_app, ← hx, ← hy]
  rw [← this]
  have ha := Reframe.map_act_eq M.gdMap a
  have ht := congrArg Prod.fst ha
  exact ⟨ht,Reframe.map_fits _ _,congrArg Prod.snd ha⟩

variable (matchesT : ∀ ⦃B : _⦄ (t : R.Coord B), r.Matches (T.input.app t) (T'.input.app t))
include matchesT

lemma Reeds.solve (hc : c.Reeds) (hd : d.Reeds) (le : k+2 ≤ m)
    {x : c.U B} {y : d.U B} (a : M.gd.arr B)
    (hx : M.gd.src.app a = c.src.app x) (hy : M.gd.tgt.app a = d.src.app y)
    (reg : IsRegular (show R.Coord B from c.t.app x)) :
    let e : k ≤ m := le_self_add.trans le
    ∃ v, r.Rivets (Actor.lower e a.actor) v ∧ Haul (T'.input.app (c.t.app x))
      ((r.dst.forget e).app (c.y.app x)) ((r.dst.forget e).app (d.y.app y)) v := by
  obtain ⟨ht,ha⟩ := action a hx hy
  have jy := hd.joins y
  rw [← ht] at jy
  obtain ⟨v,hf,hv,hw⟩ := exists_rivets ha.fits (matchesT _) (hc.spaced x reg) le
    (hc.joins x) jy ha.act
  exact ⟨v,hv,hf,hw⟩

omit matchesT

variable [ChartedAPI R.k] (hall : Hall M)
include hall

lemma Reeds.lift_duet (hc : c.Reeds) (hd : d.Reeds)
    (x : c.U C) (y : d.U C) (a : M.gd.arr C)
    (hx : M.gd.src.app a = c.src.app x) (hy : M.gd.tgt.app a = d.src.app y) :
    ∃ (B : R.Alg) (x₀ : c.U B) (y₀ : d.U B) (a₀ : M.gd.arr B),
      M.gd.src.app a₀ = c.src.app x₀ ∧ M.gd.tgt.app a₀ = d.src.app y₀ ∧
      PerfectRing B R.p ∧ IsRegular (M.param.val (c.src.app x₀)) ∧
      IsRegular (show R.Coord B from c.t.app x₀) ∧
      ∃ g : B ⟶ C, c.U.map g x₀ = x ∧ d.U.map g y₀ = y ∧ M.gd.arr.map g a₀ = a := by
  let u := Duet.build _ _ _ x y a hx hy
  obtain ⟨hu,hf⟩ := (Duet.blows _ _ _ hall.airy hc.blows hd.blows).on hall.valid.charted
  obtain ⟨B,z,hp,hq,hr,uz⟩ := hall.valid.roof_universal hu hf
    (Duet.affine _ _ _ hall.sep hc.affine hd.affine (Reframe.coax_affine_src _))
  obtain ⟨g,e⟩ := uz u
  obtain ⟨hl,hv⟩ := Duet.spans _ _ _ z
  refine ⟨_,_,_,_,hl,hv,hp,hq,hr,g,?_,?_,?_⟩ <;> (rw [← Hom.naturality, e]; rfl)

include matchesT

lemma Reeds.along (hc : c.Reeds) (hd : d.Reeds) (le : k+2 ≤ m) :
    c.Along d T' k (le_self_add.trans le) := by
  intro C x y a hx hy
  obtain ⟨B,x₀,y₀,a₀,hl,hv,-,-,hr,g,rfl,rfl,rfl⟩ := hc.lift_duet hall hd x y a hx hy
  obtain ⟨v,hv,hw⟩ := hc.solve matchesT hd le a₀ hl hv hr
  refine ⟨Actor.map g v, ?_, ?_⟩
  · change r.Rivets (Actor.lower _ (Actor.map g _)) _
    erw [Actor.lower_map]
    exact hv.map g
  · simp only [Hom.naturality]
    exact hw.map g

lemma Reeds.tune (hc : c.Reeds) (cover : M.param.ZarNear c.src) (le : k+2 ≤ m) :
    c.Tuned T' k (le_self_add.trans le) where
  cover := cover
  correspond t := matchesT t
  joins := hc.joins
  sounds b := hc.along matchesT hall hc le _ _ _ b.edge.1 b.edge.2

omit matchesT hall
omit [ChartedAPI R.k]

variable {n : ℕ} {N : Model (Layer.plain S n) T}
  (f : M.space ⟶ N.space) (le : (n:ℕ∞) ≤ m)

/-- Projecting the chart down a level map on the old side, and
likewise lowering the target matrices. -/
def dropLevel (c : r.Coax M) : r.Coax N where
  U := c.U
  src := c.src ≫ f
  y := c.y ≫ r.dst.forget le

lemma Reeds.dropLevel
    (hc : c.Reeds) (hf : Blows f)
    (base : ∀ ⦃B⦄ (z : M.space B), N.map.app (f.app z) =
      ((M.map.app z).1,(S.forget le).app (M.map.app z).2)) :
    (c.dropLevel f le).Reeds where
  affine := hc.affine
  blows := hc.blows.comp hf
  joins x := by
    change r.Joins (T.input.app (N.map.app (f.app _)).1) (N.map.app (f.app _)).2 _
    rw [base]
    exact (hc.joins x).forget le
  spaced {B} x := by
    have h : (c.dropLevel f le).t.app x = c.t.app x :=
      congrArg Prod.fst (base (c.src.app x))
    rw [h]
    exact hc.spaced x

end Coax
end Shape.Rattle

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
