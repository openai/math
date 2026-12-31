module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Boundary
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Size

/-!
# One stencil problem, and its parametric family of meromorphic frames
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Jasper

set_option autoImplicit false

open Wall Shape Profile _root_.OAI.NumberTheory.Langlands.Witt

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {A : Type} [CommRing A]

structure Booth {R : Roster} (S : Shape R) (F : FieldOver R.toGround)
    (A : Type) [CommRing A] where
  c : S.Center
  C : Scene S F
  hp : 2 < R.p
  q : unitBall F.K
  hq : ‖q‖ < 1
  ne : q ≠ 0
  tag : ∀ j, C.tag j = Tag.standard R.p q hq
  s : c.Charts A
  proper : s.Proper
  f : A →+* F.W
  g : c.Masks F.W

namespace Booth

variable (m : Booth S F A)

abbrev I := m.s.I

abbrev t := Tag.standard R.p m.q m.hq

abbrev face := m.c.face m.C m.t m.tag m.s m.f m.g

abbrev showplace := m.c.showplace m.C m.t m.tag m.s m.f m.g

def P := -Real.log ‖m.q‖

lemma P_pos : 0 < m.P := neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr m.ne) m.hq)

lemma norm_q : ‖m.q‖ = Real.exp (-m.P) := by
  rw [P, neg_neg, Real.exp_log (norm_pos_iff.mpr m.ne)]

variable {Q Q' : Osc F}

def outfit {B : Type} [CommRing B] (k : F.W →+* B) (x : m.I → B) :=
  Pose.map k m.g * m.s.pose (k.comp m.f) x

lemma outfit_id (x : m.I → F.W) :
    m.outfit (.id _) x = m.g * m.s.pose m.f x := rfl

lemma outfit_map {B D : Type} [CommRing B] [CommRing D]
    (k : F.W →+* B) (u : B →+* D) (x : m.I → B) :
    Pose.map u (m.outfit k x) = m.outfit (u.comp k) (u ∘ x) := by
  rw [outfit, map_mul, ← Pose.map_comp, m.s.map_pose, outfit]
  rfl

def pen (Q : Osc F) : F.W →+* Q.WB :=
  WB.of.comp Q.incl.w

lemma pen_osc : pen F.osc = WB.of := rfl

lemma pen_bound (Q : Osc F) (x : F.W) : ‖pen Q x‖ ≤ 1 := WB.norm_of_le_one _

lemma pen_hom (u : Osc.Hom Q Q') : u.wb.comp (pen Q) = pen Q' := by
  have aux : u.wb.comp WB.of = WB.of.comp u.w := RingHom.ext (fun x => u.wb_of x)
  unfold pen
  rw [← RingHom.comp_assoc, aux, RingHom.comp_assoc, ← Osc.Hom.w_comp, u.comp_incl]

lemma uniform (Q : Osc F) (j) :
    (m.C.merTags Q m.c.i).z j = (Q.tag m.t).merZ := by
  rw [Scene.merTags, Tags.mer_z]
  exact congrArg (fun t => (Q.tag t).merZ) (m.tag _)

def sing (Q : Osc F) (x : m.I → Q.WB) : m.C.MerTune Q :=
  m.c.unary (f := fun i => (m.C.merTags Q i).Framed)
    (Pose.play m.s.levels _ _ (m.uniform Q) (m.outfit (pen Q) x))

lemma sing_i (x : m.I → Q.WB) :
    m.sing Q x m.c.i =
      Pose.play m.s.levels _ _ (m.uniform Q) (m.outfit (pen Q) x) := rfl

lemma sing_map (u : Osc.Hom Q Q') (x : m.I → Q.WB) :
    (m.sing Q x).map u = m.sing Q' (u.wb ∘ x) := by
  funext i
  obtain rfl := m.c.eq i
  rw [Scene.MerTune.map, sing_i, sing_i, Pose.play_map (h' := m.uniform Q')]
  have e : (m.C.merTagsHom u m.c.i).base = u.wb := rfl
  rw [e, outfit_map, pen_hom]

/-- A string matches the meromorphic frame at these parameters. -/
def Sync (x : m.I → F.osc.WB) (v : m.C.Strings) :=
  ∀ i, (v i).map (m.C.toMer F.osc i) = (m.sing F.osc x i).string

lemma sync (x : m.I → F.W) : m.Sync (WB.of ∘ x) (m.face x) := by
  intro i
  obtain rfl := m.c.eq i
  let f : (m.C.tags m.c.i).Hom (m.C.merTags F.osc m.c.i) := m.C.toMer F.osc m.c.i
  change ((m.face x) _).map f = _
  rw [sing_i, pen_osc, face, Center.face, Center.enact, Center.unary_i,
    ← Tags.Framed.map_string, Pose.play_map (h' := m.uniform F.osc)]
  have e : f.base = WB.of := rfl
  rw [e, map_mul, m.s.map_pose]
  rfl

lemma Sync.unique {m : Booth S F A} {x : m.I → F.osc.WB} {v w : m.C.Strings}
    (p : m.Sync x v) (q : m.Sync x w) : v = w :=
  funext fun i => Tags.String.map_toMer_injective _ _ ((p i).trans (q i).symm)

/-- The uniform fee for our meromorphic polynomial paths. -/
def Allows (L : ℝ) : Prop :=
  ∀ {Q : Osc F} (x : m.I → Q.WB) {r : ℝ}, 0 ≤ r → (∀ i, ‖x i‖ ≤ Real.exp (2*r)) →
    (m.sing Q x).Size (L*r) ∧ (m.sing Q x).Harbor (L*r) 0

end Booth

end OAI.NumberTheory.Langlands.LatticeModifications.Jasper
