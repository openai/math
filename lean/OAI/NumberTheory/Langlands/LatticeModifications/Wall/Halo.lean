module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Badge
public import OAI.NumberTheory.Langlands.LatticeModifications.Ahead

/-!
## The strict rotation diagram on raw special fibres

Carries the matrix map, and the relation on badges in terms of cumulative
frames at the end of each leg.
-/

@[expose] public noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Profile _root_.OAI.NumberTheory.Langlands.Witt

variable {R : Roster} {S : Shape R} {A : R.Alg}

/-- Closed frame through the end of leg `j`. -/
def Badge.posts (b : Badge S A) (i : R.I) (j : (S.profile i).Leg) : R.RatGauge A :=
  R.ratF A (b.g i) *
    (VertexData.map (R.jetRat A) (b.data i)).travel (fun _ => Laurent.pu ..) j.succ

namespace Shape.Rotor

variable (r : S.Rotor)

structure Halo (c : Badge r.dst A) (b : Badge S A) : Prop where
  matrix : c.data = (r.matrix ⊤).app b.data
  steady (i j) : (r.wheel i).k j = 0 →
    c.posts i ((r.wheel i).e j) = b.posts i j
  turn (i j) : (r.wheel i).k j = 1 →
    c.posts i ((r.wheel i).e j) = R.ratF A (b.posts i j)
  idle (i) : (S.profile i).word.length = 0 → c.g i = b.g i

variable {l : ℕ∞}

lemma zero_fits {a : S.Actor l A} (ha : a.Fits 0) (x) :
    (r.actor x a).Fits 0 := by
  rw [← r.input_zero]; exact r.fits_actor ha _

lemma matrix_zero {a : S.Actor l A} (ha : a.Fits 0) (x) :
    (r.matrix l).app (ha.act x) = (r.zero_fits ha x).act ((r.matrix l).app x) :=
  (r.matrix_act ha _).trans (Actor.Fits.act_congr _ r.input_zero)

def matrixMap (l : ℕ∞) : (S.gd l).Map (r.dst.gd l) (r.matrix l) where
  arr := {
    app a := ⟨(r.matrix l).app a.src, _, r.zero_fits a.fits a.src⟩
    naturality _ _ := Reframe.Arrow.ext ((r.matrix l).naturality ..) (r.actor_map ..)
  }
  src _ := rfl
  tgt a := (r.matrix_zero a.fits _).symm
  comp a b e := Reframe.Arrow.ext rfl ((r.actor_mul a.fits _).trans
    (congrArg (fun z => r.actor z b.actor * _) e))

variable {X Y : Space R.k} {G : GD X} {H : GD Y} {l' : ℕ∞}
    {f : X ⟶ S.atlas l} {f' : X ⟶ r.dst.atlas l'}

/-- The special fibre equipped with maps to both raw atlases
sees a strict rotation after truncation. -/
def Payload (F : G.Map (S.gd l) f) (F' : G.Map (r.dst.gd l') f') : Prop :=
  ∃ h : l' ≤ l, F'.arr = F.arr ≫ (S.forgetMap h).arr ≫ (r.matrixMap l').arr

lemma payload_matrix (l : ℕ∞) :
    r.Payload (GD.refl (S.gd l)) (r.matrixMap l) := by
  refine ⟨le_rfl, Space.hom_ext fun A a => ?_⟩
  have e : (S.forgetMap le_rfl).arr.app a = a :=
    Reframe.Arrow.ext (forget_refl _) (Actor.lower_refl _)
  exact congrArg (r.matrixMap l).arr.app e.symm

variable {r} {F : G.Map (S.gd l) f} {F' : G.Map (r.dst.gd l') f'}

lemma Payload.pre (p : r.Payload F F') {b : Y ⟶ X} (B : H.Map G b) :
    r.Payload (B.trans F) (B.trans F') :=
  let ⟨h,e⟩ := p
  ⟨h, congrArg (B.arr ≫ ·) e⟩

lemma Payload.congr (p : r.Payload F F')
    {g g'} {K : G.Map (S.gd l) g} {K' : G.Map (r.dst.gd l') g'}
    (left : F.arr = K.arr) (right : F'.arr = K'.arr) : r.Payload K K' := by
  unfold Payload
  rw [← left,← right]; exact p

lemma Payload.low (p : r.Payload F F') {b : Badge S A} {c : Badge r.dst A}
    (hb : r.Halo c b) (x : X A) (hx : b.low l = f.app x) : c.low l' = f'.app x := by
  obtain ⟨h,e⟩ := p
  have u := F'.src (G.id.app x)
  rw [G.src_id,e, Space.comp_app, Space.comp_app, GD.Map.src,
      GD.Map.src, GD.Map.src,G.src_id,←hx,b.forget_low] at u
  unfold Badge.low
  rw [hb.matrix,←r.matrix_forget]
  exact u

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor
