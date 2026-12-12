module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.ArDeck
public import OAI.NumberTheory.Transcendence.Groups.RSys.Tate
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.MarkNOne

/-! # Arithmetic Nori twist and base-change bookkeeping -/

@[expose] public section
noncomputable section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular
open Groups MumfordTate

variable {a : Type} [Fintype a] [DecidableEq a] {X Y : AQ a}

abbrev ratTate := aTate ratInC ⊥
abbrev twistQ (X : AQ a) : ℤ → AQ a := X.tateTwist ratTate

lemma arH_ratTate [ArDeck] : arH ratTate = archTate ⊥ := by
  refine RSys.ext rfl (funext fun x => gl1.injective ?_)
  rw [gl1_archTate_T]; exact gauge_tateAction x

lemma geom_ratTate : ratTate.geom = nTate :=
  bc_aTate (Subsingleton.elim ..)

lemma arH_twistQ [ArDeck] (X : AQ a) (w) :
    arH (twistQ X w) = (arH X).tateTwist (archTate _) w := by
  rw [← arH_ratTate]
  exact RSys.restrict_tateTwist ..

lemma geom_twistQ (X : AQ a) (w) :
    (twistQ X w).geom = X.geom.tateTwist nTate w := by
  rw [← geom_ratTate]
  exact RSys.restrict_tateTwist ..

lemma ar_twistQ [ArithmeticData] (h : ar X) (w) : ar (twistQ X w) :=
  (tensorClosed_isArNori ..).tateTwist h isArNori_rat_tate _

/-- Arithmetic Nori system becoming one-motivic-generated. -/
structure ArOne (X : AQ a) : Prop where
  ar : Modular.ar X
  one : NOne X.geom

lemma ArOne.dual (h : ArOne X) : ArOne X.dual := ⟨.dual h.ar,.dual h.one⟩

variable [ArDeck]

lemma ArOne.ext (hx : ArOne X) (hy : ArOne Y) (e : arH X = arH Y) : X = Y := by
  have h : X.IsHom Y 1 :=
    lift_arH hx.ar hy.ar hx.one hy.one (by rw [e]; exact RSys.isHom_id _)
  refine RSys.ext (show (arH X).P = (arH Y).P from congrArg RSys.P e) (funext fun g => Units.ext ?_)
  simpa only [Matrix.one_mul, Matrix.mul_one] using h.comm g

lemma ArOne.twist [NGaugeJumps] [NTateTheory] (hx : ArOne X) (w) : ArOne (twistQ X w) := by
  refine ⟨ar_twistQ hx.ar w, ?_⟩
  rw [geom_twistQ]
  exact tensorClosed_nOne.tateTwist hx.one nOne_nTate w

open Cell

lemma geom_single {U : SchFT ℚ} {i : ℤ} (r : (single U).Frames ratInC i a)
    {V : SchFT qbar} (u : SFT.Cart (Sp.map (algebraMap ℚ qbar)) V U)
    {b : Type} [Fintype b] [DecidableEq b] (s : (single V).Frames qbarMap i b) :
    (r.aSys ⊥).geom.Isomorphic s.nsys :=
  r.isomorphic_bc_aSys .val (Subsingleton.elim ..) (Along.isCart_singleCart u) s
end OAI.NumberTheory.Transcendence.MixedTate.Modular
