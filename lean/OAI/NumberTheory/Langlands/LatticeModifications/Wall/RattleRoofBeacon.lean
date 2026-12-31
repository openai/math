module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Waltz

/-!
# All-level roof core and coherence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory

/- Canonical truncation between two spoolings. -/
namespace Model
open Shape

variable {R : Roster} {S : Shape R} {T : Trait S} {m n : ℕ}
  (M : Model (Layer.plain S 1) T) (h : 1 ≤ n) (l : n ≤ m)

def stair : (M.spool (h.trans l)).space ⟶ (M.spool h).space where
  app z :=
    ⟨(z.val.1,((Layer.plain S m).forgetPlain l).map.app z.val.2),by
      refine z.property.trans (Prod.ext rfl ?_)
      exact (forget_forget ..).symm⟩
  naturality φ z := Subtype.ext (Prod.ext rfl (((Layer.plain S m).forgetPlain l).map.naturality φ _))

lemma stair_square : IsPullback (M.stair h l) (M.spool (h.trans l)).map
    (M.spool h).map ((Layer.plain S m).forgetPlain l).map := by
  have e : ((Layer.plain S m).forgetPlain l).map ≫
      ((Layer.plain S n).forgetPlain h).map =
      ((Layer.plain S m).forgetPlain (h.trans l)).map := by
    ext B z : 1
    exact Prod.ext rfl (forget_forget ..)
  refine IsPullback.of_right ?_ rfl (M.spool_square h)
  rw [e]
  exact M.spool_square _

lemma stair_action :
    (M.spool (h.trans l)).act.Equivariant (M.spool h).act (M.stair h l) := by
  have f := ((Layer.plain S m).forgetPlain l).reindex_equivariant rfl T
  refine ⟨f.le,fun _ => rfl,?_⟩
  intro B a z hz
  refine Subtype.ext (Prod.ext ?_ (f.action a z.val.2 hz))
  have eq (x) {a b : S.Actor ((Layer.plain S 1).level : ℕ∞) B}
      (e : a = b) (u v) : M.act.act a x u = M.act.act b x v := by cases e; rfl
  refine ((M.spool_equivariant _).action a z hz).trans ?_
  refine Eq.trans ?_ ((M.spool_equivariant _).action (Actor.lower f.le a)
    ((M.stair h l).app z) (hz.lower _)).symm
  exact eq _ (Actor.lower_lower ..).symm _ _

lemma stair_self : M.stair h le_rfl = 𝟙 _ := by
  ext B z : 1
  exact Subtype.ext (Prod.ext rfl (Prod.ext rfl (forget_refl _)))

lemma stair_trans {p} (i : m ≤ p) :
    M.stair (h.trans l) i ≫ M.stair h l = M.stair h (l.trans i) := by
  ext B z : 1
  exact Subtype.ext (Prod.ext rfl (Prod.ext rfl (forget_forget ..)))

end Model

namespace Shape.Rattle

variable {R : Roster} {S : Shape R} {r : S.Rattle}
  {A : Ordnance S} {o : r.Spark A}

/-- Sound model with roof charts at every positive level. -/
structure Beacon (o : r.Spark A) extends Fuel o where
  sound : toFuel.Sound
  air {m} (h : 1 ≤ m) : r.Airlock A (M.spool h)
  good {m} (h : 1 ≤ m) : (air h).Good o
  room {m} (h : 1 ≤ m) : Ballroom (M.spool h)
  polar {m} (h : 1 ≤ m) : (M.spool h).Polarized
  blows {m n} (h : 1 ≤ n) (l : n ≤ m) : Blows (M.stair h l)

namespace Beacon

variable (b : Beacon o) {m n : ℕ}

lemma loose (h : 1 ≤ m) : (b.M.spool h).Loose A.N := b.sound.spool_loose h

/-- Truncate the chart at m to n, still a Coax. -/
def cut (h : 1 ≤ n) (l : n ≤ m) : r.Coax (b.M.spool h) :=
  (b.air (h.trans l)).coax.dropLevel (b.M.stair h l) (by exact_mod_cast l)

variable [ChartedAPI R.k]

lemma reeds (h : 1 ≤ m) : (b.air h).coax.Reeds :=
  (b.good h).reeds (b.room h) b.sound.valid

lemma cut_reeds (h : 1 ≤ n) (l : n ≤ m) : (b.cut h l).Reeds :=
  (b.reeds (h.trans l)).dropLevel _ _ (b.blows h l) (fun _ _ => rfl)

variable {B : Ordnance r.dst} {k : ℕ∞}

lemma tuned (matchAB : r.Match A B) (h : 1 ≤ m) (i : k + 2 ≤ m) :
    (b.air h).coax.Tuned B.T k (le_self_add.trans i) :=
  (b.reeds h).tune (fun _ t => matchAB.input t) (b.room h).toHall
    (b.good h).coax_cover i

/-- Comparing any two charts, arrows always transport (and
`Coax.Along.exists_pitch` and `Pitch` lemmas give coherence). -/
lemma along (matchAB : r.Match A B) {j}
    (h : 1 ≤ n) (l : n ≤ m) (s : n ≤ j) (i : k + 2 ≤ n) :
    (b.cut h l).Along (b.cut h s) B.T k (le_self_add.trans i) :=
  (b.cut_reeds h l).along (fun _ t => matchAB.input t)
    (b.room h).toHall (b.cut_reeds h s) i

/-- Single level of the roof. -/
def roll (matchAB : r.Match A B) (pos : 1 ≤ n) (e : n+3 ≤ m) :
    r.Roll A b.M B m n where
  one_le := by omega
  npos := pos
  ge := by omega
  U := (b.air (by omega : 1 ≤ m)).coax.U
  src := (b.air _).coax.src
  arch := (b.tuned matchAB _ (k := n+1) (by exact_mod_cast e)).arch le_rfl

lemma holds (matchAB : r.Match A B) (pos : 1 ≤ n) (e : n+3 ≤ m) (ex : r.Exact A.N) :
    Arch.Holds (b.roll matchAB pos e).arch A.N B.N :=
  (b.reeds _).holds (b.tuned matchAB _ (by exact_mod_cast e))
    _ (by exact_mod_cast e) ex matchAB (b.loose _)

/-- Thus between any two charts, at a common truncation of the
source and with a further loss 3 on the target, we can transport arrows.
The law `Pitch` determining this transport only depends on common
low-level data. See the module `Shape.Rattle.Pitch` for the action (`Pitch.haul`),
naturality, functoriality, further truncation, and compatibility with
the single-chart construction underlying `Beacon.roll`. -/
lemma transport (matchAB : r.Match A B) {j} {F : R.Alg}
    (h : 1 ≤ n) (l : n ≤ m) (s : n ≤ j) (i : k+1+2 ≤ n)
    (x : (b.cut h l).U F) (y : (b.cut h s).U F) (a : (b.M.spool h).gd.arr F)
    (hx : (b.M.spool h).gd.src.app a = (b.cut h l).src.app x)
    (hy : (b.M.spool h).gd.tgt.app a = (b.cut h s).src.app y) :
    let e := le_self_add.trans i
    ∃! v, r.Pitch (B.T.input.app ((b.cut h l).t.app x)) (Actor.lower e a.actor)
      ((r.dst.forget e).app ((b.cut h l).y.app x))
      ((r.dst.forget e).app ((b.cut h s).y.app y)) v := by
  obtain ⟨v,hv⟩ := (b.along matchAB h l s i).exists_pitch x y a hx hy
  refine ⟨v,hv,fun _ hw => Pitch.unique hw hv ?_ (matchAB.input _)⟩
  change (Actor.lower _ a.actor).Fits
    (A.T.input.app ((b.M.spool h).flexBase.app ((b.cut h l).src.app x)))
  rw [← hx]
  exact a.fits.lower _

end Beacon
lemma Fuel.Sound.beacon [ChartedAPI R.k] [AmpleAPI] [LandAPI S] [Brooke.Bay R]
    (solve : Exchange.LocalSolve) {f : Fuel o} (hf : f.Sound) :
    ∃ b : Beacon o, b.toFuel = f := by
  choose a ha using fun m h => hf.airlock solve (m := m) h
  refine ⟨{
    toFuel := f
    sound := hf
    air := a _
    good := ha _
    room := hf.room
    polar := hf.spool_polarized
    blows := fun h l => ?_
  },rfl⟩
  exact ((fans_forget S l).base (f.M.stair_square h l).flip).blows
    (hf.room _).valid.charted (hf.room _).valid.charted

end Shape.Rattle

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
