module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Measure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Layer.Still

/-!
# A common all-label reservoir gauge

At any sufficiently high plain level the full well gauge, built at zero trait,
works simultaneously for all label settings, depths, fields and traits.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Filter AG Space

variable {R : Roster} {S : Shape R} {A : Ordnance S}


namespace Watermark
variable {F : FieldOver R.toGround} {C : Scene S F} {l : ℕ}
open Layer

lemma full_window (D : Setting R) : D.plaques.extend Set.univ = Set.univ :=
  D.plaques.extend_preimage_diagram isClopen_univ

lemma stone (D : Setting R) : Nonempty D.Stone := by
  have : Nonempty D.D := by
    by_contra n
    have := not_nonempty_iff.mp n
    have h := D.plaques.alg.univ_mem
    have k := D.plaques.add h h (Set.disjoint_left.mpr fun {_} => isEmptyElim ‹D.D›)
    rw [Set.union_self,D.plaques.total] at k
    norm_num at k
  exact this.map D.plaques.diagram

variable {b : Badge S R.home}

def wide (b : Badge S R.home) (D : Setting R) : Surface D S where
  b := b
  U := Set.univ
  f := {
    w := .const 1
    native := .const one_pos
    rat := fun _ _ => ⟨1,(Rat.cast_one ..).symm⟩
    cap := 1 / 4
    pos := by norm_num
    ratio := ⟨1/4,by norm_num⟩ }
  large := D.plaques.alg.univ_mem
  bound := fun _ _ => show 1/4 * (1:ℝ) ≤ 1/2 by norm_num

lemma wide_price {D : Setting R} (x : C.Strings) (i) (j) :
    ((wide b D).basin A.depth).stoneHeight x i =
      (A.reservoirBasin b.coast).stoneHeight x j := by
  simp only [Basin.stoneHeight,Basin.HitStone,Ordnance.reservoirBasin,Surface.basin,wide,
    full_window,Set.mem_univ,one_div,inv_mul_eq_div]

abbrev Gauge (S : Shape R) (l : ℕ) := VHeight ((plain S l).param 0)

structure Brim (b : Badge S R.home) (h : Gauge S l) : Prop where
  nonneg : 0 ≤ h
  support (V : ValEnv R.k) (x : (plain S l).space V.R) (hx) :
    h V ⟨x,hx⟩ ≠ 0 → ptMap (plain S l).base (V.center x) ∈ b.shade l
  pays {A : Ordnance S} {F} {C : Scene S F} {t}
    (act : A.Active C t) (r : Reading A.D (plain S l)) (y : C.Framed) (i) (x) (hx) :
    r.Arrived t y.pilot i x →
    h F.naturalEnv ⟨x,hx⟩ = (A.reservoirBasin b.coast).stoneHeight y.strings i

lemma brim {D : Setting R} {r : Reading D (plain S l)} {h : Gauge S l}
    (k : Keys S) (g : (wide b D).axle.Turns ⟨_,r⟩ 0 h) :
    Brim b h := by
  refine ⟨g.nonneg,g.support,?_⟩
  intro A F C t act s y i x hx ar
  obtain ⟨j⟩ := stone D
  have ar' : r.Arrived t y.pilot j x := by
    refine ⟨ar.param,ar.data,ar.pick.trans (congrArg _ (inj_spBase ?_))⟩
    rw [s.base,r.base]
  exact (g.pays ((wide b D).weather k.pixel k.head act.nonzero act.small act.depth)
    ((wide b D).compatible A.positive (act.boats.mono (half_lt_self A.positive).le))
    y j x hx ar').trans (wide_price ..)

def Springboard (S : Shape R) : Prop :=
  ∀ (D : Setting R) l, (plain S l).Valid ∧ Nonempty (Reading D (plain S l))

def ankle (S : Shape R) : Precision S := fun _ => some 1

lemma eventually_brim [BuildAPI R] [AxleLaw S] [PlumbAxleLaw S]
    (b : Badge S R.home) (D : Setting R)
    (k : Keys S) (sp : Springboard S) (hw : Wakes R) :
    ∀ᶠ l in atTop, ∃ h : Gauge S l, Brim b h ∧
      ∃ M : Model (plain S l) 0, M.Nice ∧ M.Loose (ankle S) ∧ ∃ d, M.Captures h d ∧ M.Yielding d := by
  obtain ⟨u,⟨r⟩⟩ := sp D 0
  let U : Screen D S := ⟨_,r⟩
  have e : U.Exhibits (wide b D).axle.b (wide b D).axle.U := by
    change U.Exhibits _ Set.univ
    intro _ _ _
    simp only [full_window, Set.mem_univ]
  have v := (wide b D).viable k hw
  obtain ⟨l,g⟩ := AxleLaw.turn (wide b D).good v (show U.Valid from u) e
  filter_upwards [eventually_ge_atTop l] with m lm
  obtain ⟨um,⟨rm⟩⟩ := sp D m
  let P : Screen D S := ⟨_,rm⟩
  let f := P.forgetPlain (Nat.zero_le _)
  obtain ⟨h,t⟩ := g P ⟨⟨f,rfl,f.reads_plain ..⟩⟩ um lm 0
  obtain ⟨_,_,_,_,w⟩ := v
  exact ⟨h,brim k t,BuildAPI.build um t.verdant w.ne w.small (t.nudge w _)⟩

end Watermark

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
