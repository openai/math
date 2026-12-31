module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deployed
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Gunner
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clear
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Asphalt

/-!
# Deployment with explicit exchange data

On a comparison through the exchange Arch, we have this for any `Reflects` as in `Helm`.
At the actual tags, the new frames (target of comparison) are related
by the exchange to the old. We keep an extra digit of the new data:
this simultaneously specifies how frame changes transport,
using `Pitch`.

Thus the comparison between actual chamber models used for Wall,
with this very portico geometry, admits deployment in this sense.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open _root_.CategoryTheory AG Space Ordnance Shape Model Portico

variable {R : Roster} {S : Shape R} {r : S.Rattle} {A : Ordnance S} {B : Ordnance r.dst}
  {O₁ : Layer S} {O₂ : Layer r.dst} {X : A.Cell O₁} {Y : B.Cell O₂}
  {V : Space R.k} {v : V ⟶ X.M.space}

/-- Comparison admits deployment, reading exchange explicitly, using
an extra digit on the target projection. -/
structure Portico.DeployedExchange (Q : Portico X.M Y.M v)
    (g : V ⟶ r.dst.atlas (O₂.level+1)) : Prop where
  high : (O₂.level : ℕ∞) + 1 ≤ O₁.level
  vertices {F : R.Alg} (x : V F) :
    O₂.base.app (Y.M.map.app (Q.tgt.app x)) =
      (r.dst.forget le_self_add).app (g.app x)
  full_source {F : R.Alg} (x : V F) :
    ∃ u, (S.forget le_top).app u = O₁.base.app (X.M.map.app (v.app x))
  full_join {F : R.Alg} (x : V F) (e : S.inputs F) (u : S.atlas ⊤ F) :
    (S.forget le_top).app u = O₁.base.app (X.M.map.app (v.app x)) →
    ∃ w, (r.dst.forget le_top).app w = g.app x ∧
      r.Joins (A.T.adjust A.N (X.M.flexBase.app (v.app x)) e) u w
  relation :
    ∃ rel : ArrowRule O₁ O₂ V, Q.Deployed r.spun rel ∧
      ∀ {F : R.Alg} {q : S.inputs F} {x y a b}, rel q x y a b →
        r.Pitch (r.spun.app q) (Actor.lower high a) (g.app x) (g.app y) b

namespace Portico.Reflects
open Canal Rattle

lemma through_extra {l m n : ℕ} (deep : l ≤ n) (lag : n+3 ≤ m) : (l : ℕ∞)+1+1 ≤ m := by
  exact_mod_cast (show l+1+1 ≤ m by omega)

variable [ChartedAPI R.k] {Q : Portico X.M Y.M v}
  {m n : ℕ} {deep : O₂.level ≤ n} {ab : r.Match A B} {o : r.Spark A} {b : Beacon o}
  {pos : 1 ≤ n} {lag : n+3 ≤ m}
  {σ : Shift X.M v (b.roll ab pos lag).spool (b.roll ab pos lag).src}

/-- Through the same comparison to the roll chart, we can read an extra digit. -/
def extra (_ : Q.Reflects (ebb _ (b.roll ab pos lag).arch deep) σ) :
    V ⟶ r.dst.atlas (O₂.level+1) :=
  σ.via ≫ (b.air (b.roll ab pos lag).one_le).coax.y ≫
    r.dst.forget (le_self_add.trans (through_extra deep lag))

variable [LandAPI S] [LiningAPI R] [VNearAPI R.k]

theorem deployed_roll (h : Q.Reflects (ebb _ (b.roll ab pos lag).arch deep) σ)
    (ex : r.Exact A.N) : Q.DeployedExchange h.extra := by
  let k := (b.roll ab pos lag).one_le
  let c := b.air k
  let i := le_self_add.trans (through_extra deep lag)
  refine ⟨i.trans σ.equivariant.le, ?_, ?_, ?_, ?_⟩
  · intro F x
    let y := c.coax.y.app (σ.via.app x)
    rw [← h.target_vertices x]
    have l : (n : ℕ∞) ≤ m := by exact_mod_cast (show n ≤ m by omega)
    change (r.dst.forget _).app ((r.dst.forget l).app y) =
      (r.dst.forget _).app ((r.dst.forget i).app y)
    rw [forget_forget, forget_forget]
  · intro F x
    have j : (0 : ℕ∞) < O₁.level :=
      lt_of_lt_of_le (by exact_mod_cast k : (0 : ℕ∞) < m) σ.equivariant.le
    obtain ⟨_,u⟩ := jet_surj j (O₁.base.app (X.M.map.app (v.app x)))
    exact ⟨_, (forgetJet le_top _).trans u⟩
  · intro F x e u f
    have f' : (S.forget le_top).app u = c.stack.x.app (σ.via.app x,e) := by
      refine Eq.trans ?_ (source_vertices σ x).symm
      rw [← f, forget_forget]
      rfl
    have j : (0 : ℕ∞) < O₂.level+1 := by positivity
    obtain ⟨w,jw,fw⟩ := b.full_stack k ex _ j (through_extra deep lag) u f'
    refine ⟨w, fw.trans (c.stack_show i _ _), ?_⟩
    rw [← source_parameter σ x]
    exact jw
  · obtain ⟨s⟩ := (b.loose k).flex
    refine ⟨_, h.deployment (b.polar k).toValid ?_ (b.gun ab pos lag ex s), ?_⟩
    · intro F t e
      exact ⟨e ∘ r.perm.symm, Matches.spun (fun j => (ab.offset t e j).symm)⟩
    · rintro F t x y a _ ⟨d,hd,rfl⟩
      have l : (n : ℕ∞)+1 ≤ m := by exact_mod_cast (show n+1 ≤ m by omega)
      change c.coax.signal l .. at hd
      have f := Pitch.lower hd h.ebb_level
      dsimp only at f
      erw [Actor.lower_lower, Actor.lower_lower] at f
      rw [forget_forget, forget_forget] at f
      exact f

end Portico.Reflects

lemma Ordnance.Active.spun_q {F : FieldOver R.toGround} {C : Scene S F} {D : Scene r.dst F}
    {t : unitBall F.K} (h : A.Active C t) (k : B.Active D t) (a : r.Agrees C D) :
    r.spun.app h.q = k.q := by
  apply k.deployed_q
  intro j
  obtain ⟨i,rfl⟩ := r.perm.surjective j
  rw [← a, h.at_q]
  unfold Scene.qVal
  rw [r.spun_matches h.q i]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
