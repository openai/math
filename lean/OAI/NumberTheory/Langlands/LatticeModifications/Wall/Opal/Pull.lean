module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal.Gem
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Air
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.OnMap

/-!
# Loose models under monomial ramification

Increasing precision to e times the old precision while
pulling back by t ↦ t^e. Unary Air argument with the
needed transformation of slack/sways.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal

open _root_.CategoryTheory AG Space Shape Crewed

variable {R : Roster} {S : Shape R}

section

variable {G : Ground} {A : G.Alg} (m : ℕ) (t : G.Coord A) (e : ℕ+)

/-- Compensate for the relaxed margin after monomial pullback. -/
def pad := G.margin m t ^ (e.val - 1)

lemma relaxed (n) :
    G.relaxed m ((G.ram e).app t) n * pad m t e =
    G.relaxed m t (n.map (e * ·)) := by
  cases n with
  | none => exact zero_mul _
  | some n =>
    have h : G.margin m ((G.ram e).app t) = G.margin m t ^ e.val :=
      map_pow (pfrobPow ..) t _
    simp only [Ground.relaxed, Option.map_some]
    rw [h, pad, ← pow_mul, ← pow_add]
    congr 1
    have k : 1 ≤ G.p ^ (m + 1) * n.val :=
      Nat.mul_pos (pow_pos (Fact.out (p := G.p.Prime)).pos _) n.2
    rw [PNat.mul_coe, mul_left_comm (G.p ^ _) e.val]
    generalize G.p ^ (m+1) * n.val = a at *
    obtain (_|a) := a
    · contradiction
    · rw [Nat.add_sub_cancel, Nat.mul_succ, Nat.add_sub_assoc (show 1 ≤ e.val from e.2)]

lemma map_pad {B} (φ : A ⟶ B) :
    G.line.map φ (pad m t e) = pad m (G.line.map φ t) e := by
  erw [pad,pad,← G.map_margin]
  exact map_pow (core.map G.p φ).hom ..

end

variable {O P : Layer S} (T : Trait S) (N : Precision S)

lemma nudge (e : ℕ+) {A} (m : ℕ) (t : R.Coord A) (v : S.inputs A) :
    T.nudge N m ((R.ram e).app t) (attenuate (pad m t e) v) =
      (T.pow e).nudge (amplify e N) m t v := by
  funext i
  dsimp only [Trait.nudge, attenuate]
  rw [← mul_assoc,relaxed]
  exact congrArg (· i + _) (T.eval_pow t e).symm

lemma away (f : O.Map P) : O.job.param.Away P.job.param f.map := by
  intro A x hx
  change IsUnit (core.proj R.p _ (P.t.app (f.map.app x)))
  rw [f.t]
  let t : R.Coord A := O.t.app x
  change IsUnit ((core.proj R.p _).hom (t ^ f.e.val))
  rw [map_pow]
  exact hx.pow _

section

variable (f : O.Map P) {X : O.job.Lift} {Y : P.job.Lift}
  {g : X.space ⟶ Y.space} (over : g ≫ Y.map = X.map ≫ f.map)

include over in
lemma param {A} (x : X.space A) :
    Y.job.t.app (g.app x) = (R.ram f.e).app (X.job.t.app x) := by
  change P.t.app ((g ≫ Y.map).app x) = _
  rw [over]
  exact f.t _

variable (m : ℕ)

variable (g) in
def shiftPad : wind X ⟶ wind Y where
  app x := (g.app x.1, attenuate (pad m (X.job.t.app x.1) f.e) x.2)
  naturality φ x := Prod.ext (g.naturality ..) (by
    change attenuate (pad m (X.job.t.app (X.space.map φ x.1)) _) _ =
      S.inputs.map _ (attenuate _ _)
    erw [map_attenuate, map_pad, ← X.job.t.naturality]
    rfl)

include over

lemma shiftPad_gust {A} (x : wind X A) :
    (gust T N Y m).app ((shiftPad f g m).app x) =
      (gust (T.pow f.e) (amplify f.e N) X m).app x := by
  change T.nudge N m (Y.job.t.app (g.app x.1)) _ = _
  rw [param f over]
  exact nudge ..

def sweepPad : sway (T.pow f.e) (amplify f.e N) X m ⟶ sway T N Y m where
  app u := ⟨(shiftPad f g m).app u.src, Actor.lower f.le u.actor, by
    rw [shiftPad_gust T N f over]
    exact u.fits.lower _⟩
  naturality _ _ := Reframe.Arrow.ext ((shiftPad f g m).naturality ..) (Actor.lower_map ..)

lemma sweepPad_rocked :
    sweepPad T N f over m ≫ rocked T N Y m =
      rocked (T.pow f.e) (amplify f.e N) X m ≫ f.map := by
  ext A u : 2
  exact (P.lift_congr (shiftPad_gust T N f over m u.src) rfl
    (congrArg (·.app u.src.1) over)).trans (f.lift ..).symm

end

variable {T N}

lemma exact_nudge (M : Model O T) (m : ℕ) {A} (x : M.space A) (v : S.inputs A) :
    T.nudge (.exactOnly S) m (M.flexBase.app x) v = M.input.app x := by
  rw [M.input_eq]
  funext i
  change _ + 0 * v i = _
  rw [zero_mul,add_zero]

def actionSlack (M : Model O T) (m : ℕ) : M.Slack (.exactOnly S) m where
  lift x _ a h := M.act.act a x (by rwa [exact_nudge] at h)
  over x v _ _ := (M.equivariant.act ..).trans (O.lift_congr
    ((M.input_eq x).symm.trans (exact_nudge M m x v).symm) rfl rfl)
  natural _ _ _ _ _ := M.act.map_act ..
  specialize _ _ _ _ _ := rfl

variable [AirAPI S] [DeltaAPI R.toGround]

/-- Equivariance by uniqueness, tested on the exact vane. -/
lemma equivariant (f : O.Map P)
    {X : Model O (T.pow f.e)} {Y : Model P T} (x : X.Nice) (y : Y.Polarized)
    {g : X.space ⟶ Y.space} (over : g ≫ Y.map = X.map ≫ f.map) :
    X.act.Equivariant Y.act g := by
  refine ⟨f.le, ?_, ?_⟩
  · intro A u
    rw [X.input_eq,Y.input_eq]
    rw [show Y.flexBase.app (g.app u) = _ from param (X := X.jobLift) (Y := Y.jobLift) f over u]
    exact (T.eval_pow _ f.e).symm
  · intro A a v h
    obtain ⟨m,fine⟩ := ((x.layer.fleet_ready (T.pow f.e) (.exactOnly S)).fine x.noble).exists
    have w := fine _ (List.mem_singleton_self _)
    have eq : (actionSlack X m).drift ≫ g =
        sweepPad T (.exactOnly S) (X := X.jobLift) (Y := Y.jobLift) f over m ≫
          (actionSlack Y m).drift :=
      y.modest.unique (y.layer.fleet_ready T (.exactOnly S)).toClean w.toClean
        (w.away.comp (away f))
        (by rw [Category.assoc, over, ←Category.assoc,
          (actionSlack X m).drift_map])
        (Eq.trans (congrArg (sweepPad T (.exactOnly S)
          (X := X.jobLift) (Y := Y.jobLift) f over m ≫ ·) (actionSlack Y m).drift_map)
          (sweepPad_rocked T (.exactOnly S) (X := X.jobLift) (Y := Y.jobLift) f over m))
    exact congrArg (·.app (A := A) ⟨(v,0),a,by
      change a.Fits ((T.pow f.e).nudge _ _ (X.flexBase.app v) _)
      rwa [exact_nudge]⟩) eq

lemma pullLoose (f : O.Map P) (o : O.Valid)
    {Y : Model P T} (y : Y.Polarized) (s : Y.Loose N) :
    ∃ X : Model O (T.pow f.e), X.Nice ∧ X.Loose (amplify f.e N) ∧
      ∃ a : X.Map Y, a.layer = f ∧ X.act.Equivariant Y.act a.map ∧
        Pulled f.map X.jobLift Y.jobLift a.map := by
  have c := o.fleet_ready (T.pow f.e) (amplify f.e N)
  obtain ⟨Z,g,n,p⟩ :=
    y.modest.pull c.toClean (y.layer.fleet_ready T N).toClean (away f)
  have steps : Steps (T.pow f.e) (amplify f.e N) Z := by
    obtain ⟨m,⟨d,h⟩,fine⟩ := (s.steps.eventually.and (c.fine n)).exists
    have w := fine _ (List.mem_singleton_self _)
    refine ⟨m,p.lift w.toClean _ (sweepPad T N f p.over m ≫ d) w.away ?_⟩
    rw [Category.assoc,h]
    exact sweepPad_rocked ..
  obtain ⟨X,rfl,x,t⟩ := o.model (aloft_iff.mpr ⟨n,steps⟩)
  have h := equivariant f x y p.over
  exact ⟨X,x,t,.ofEquivariant f g h p.over,rfl,h,p⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal
