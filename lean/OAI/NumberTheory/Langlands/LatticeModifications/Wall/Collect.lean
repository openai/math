module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch.Receipts

/-!
# Reading the bare coupon

Compare all shifted depths to reading on the full exceptional.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space _root_.CategoryTheory MulOpposite

private lemma anchor {k : Type} [Field k] {X : Space k} (A : ValEnv k)
    (x : X A.R) (φ : A.R ⟶ CommAlgCat.of k k) :
    A.center x = ratPt (X.map φ x) := by
  rw [ratPt_map, ValEnv.center]
  congr 1
  apply PrimeSpectrum.ext
  symm
  apply IsLocalRing.eq_maximalIdeal
  have surj : Function.Surjective φ.hom.toRingHom := fun y =>
    ⟨_, φ.hom.commutes y⟩
  exact Ideal.comap_isMaximal_of_surjective (K := (⊥ : Ideal k)) _ surj

variable {R : Roster} {S : Shape R}
  {F : FieldOver R.toGround} {t : unitBall F.K}

lemma Model.Arrived.anchor_root {T : Trait S} {D : Setting R} {O : Layer S}
    {M : Model O T} {r : Reading D O} {p : Pilot S F} {d y}
    (hy : M.Arrived r t p d y)
    (ht : 0 < -Real.log ‖t‖) :
    (hy.touch ht).center = ptMap M.farm.spIncl (ratPt hy.root.pt) := by
  erw [ptMap_ratPt]
  exact anchor (F.valEnv ht) y F.red

namespace Shape.Center.Latch
variable {c : S.Center} {n : ℕ+} {C : Scene S F}
  {A : Ordnance S} {X : A.Rig} (L : c.Latch A.T n)
  (B : A.Body) {q : X.cell.Over L.M}

include B in
lemma face_shift {y : X.farm.special.space R.home}
    (hy : ratPt y ∈ X.farm.supp (L.cloak.face q))
    {b : Badge S R.home} {d} (hb : X.r.pick b.inspector d = X.farm.special.map.app y) :
    ∃ j : R.JAll, (j • b).White := by
  obtain ⟨z,hz,-⟩ := L.over_face B hy
  apply L.badge b
  refine ⟨(L.cloak.Q.twistMap q.le).app z,?_⟩
  rw [← comp_app,(L.cloak.Q.twist_pullback q.le).w,comp_app,hz,← hb]
  unfold Reed.focus
  rw [comp_app,show X.O.reed.base = X.O.spBase from rfl,X.r.base,forget_forget]
  rfl

variable (ha : A.Active C t) (prec : A.N = .exactOnly S)

include ha prec in
lemma scene_exact : C.At (A.T.eval t) := by
  obtain ⟨e,h⟩ := ha.compatible
  have z : A.T.offset A.N t e = A.T.eval t := by
    funext i
    rw [prec]
    unfold Trait.offset
    change _ + 0 * _ = _
    simp
  exact z ▸ h

section

open Classical in
/-- A latch reading the White condition accurately on a specific common-tag scene. -/
@[expose] def Seen {T : Trait S} (L : c.Latch T n) (t : unitBall F.K)
    (C' : Scene S F) (σ : Tag R.p F.K) (eq : ∀ j, C'.tag j = σ) : Prop :=
  ∀ (x : C'.Framed) (y : L.M.space F.ring), L.M.param.val y = (t : F.ring) →
    (L.M.map.app y).2 = (S.forget le_top).app x.pilot.data →
    ∀ (w : unitBall F.K), L.cloak.e.ideal.val y = Ideal.span {(w : F.ring)} →
      c.depth C' σ eq ((n:ℕ) * (-Real.log ‖t‖)) x.strings =
        if x.pilot.badge.White then -Real.log ‖w‖ else 0

variable {C' : Scene S F}
  (σ : Tag R.p F.K) (eq : ∀ j, C'.tag j = σ)
  (cal : X.M.Calibrated X.r t C)
  (x : C.Framed) {d y} (hy : X.M.Arrived X.r t x.pilot d y)
  (here : L.Seen t C' σ eq)
  (x' : C'.Framed) (hp : x'.pilot = x.pilot)
include ha here hp

set_option backward.isDefEq.respectTransparency.types false in
open Classical in
lemma depth_shift (j : R.JAll) :
    c.depth C' σ eq ((n:ℕ) * A.depth) (j • x'.strings) =
      if (j • x.pilot.badge).White
      then -Real.log ‖t‖ * (hy.touch cal.pos).eval (L.cloak.face q) else 0 := by
  obtain ⟨w,-,i,h⟩ :=
    (L.cloak.total_vertical q).exists_ord_imprint (F.valEnv cal.pos) y
      (hy.touch cal.pos).hx
  rw [← Scene.Framed.strings_smul, ← ha.depth,
    here _ (q.phi.map.app y) ((q.param y).trans hy.param) _ w,
    Scene.Framed.pilot_smul, hp, Pilot.smul_badge]
  · change (hy.touch cal.pos).eval (L.cloak.face q) =
      -Real.log (@Norm.norm (unitBall F.K) _ w) / -Real.log ‖t‖ at h
    rw [h,mul_div_cancel₀ _ cal.pos.ne']
  · rw [Drape.total,EStamp.pull_ideal] at i; exact i
  · rw [q.base,hy.data,forget_forget,Scene.Framed.pilot_smul,hp]; rfl

variable {L} {v : Set (L.cloak.Q.twist X.O.reed q.le).space.Pt}
  (f : L.cloak.Handle q v)

include B cal
include hy in
lemma pay {U} (s : L.Selects X.r q.le U v) :
    X.M.read X.r t x.strings d f.fee = c.toll C' σ eq U ((n:ℕ) * A.depth) x'.strings d := by
  classical
  rw [cal.read_spec x hy,LinearMap.smul_apply,smul_eq_mul]
  have look : X.r.pick x.pilot.badge.inspector d = X.farm.special.map.app hy.root.pt := rfl
  have check (h : ratPt hy.root.pt ∈ X.farm.supp (L.cloak.face q))
      (j : R.JAll) (w : (j⁻¹ • x.pilot.badge).White) :
      ratPt hy.root.pt ∈ X.farm.supp f.fee ↔ op j • d ∈ U := by
    apply s.test_fee B f h w
    rw [Badge.smul_inspector]
    rw [X.r.shift,MulOpposite.op_inv, inv_smul_smul, look]
  have r := hy.anchor_root cal.pos
  have p := f.portion B
  have u := B.day X.cell
  have step := depth_shift (q := q) L ha σ eq cal x hy here x' hp
  have nn := mul_nonneg cal.pos.le ((hy.touch cal.pos).eval_nonneg f.eff.effective)
  apply le_antisymm
  · by_cases h : ratPt hy.root.pt ∈ X.farm.supp f.fee
    · have m := supp_fee_subset B f h
      obtain ⟨j,w⟩ := L.face_shift B m look
      have w' : ((j⁻¹)⁻¹ • x.pilot.badge).White := by simpa only [inv_inv]
      refine le_trans ?_ (((toll_le_iff ..).mp le_rfl).2 _ ((check m _ w').mp h))
      rw [step,ite_eq_left w',u.eval_hit p r h]
    · rw [u.eval_miss r f.eff h,mul_zero]
      exact toll_nonneg ..
  · refine (toll_le_iff ..).mpr ⟨nn,fun j hj => ?_⟩
    rw [step]
    split
    · rename_i w
      by_cases h : ratPt hy.root.pt ∈ X.farm.supp (L.cloak.face q)
      · rw [u.eval_hit p r ((check h _ w).mpr hj)]
      · rw [u.eval_miss r p.total h,mul_zero]
        exact nn
    · exact nn

/-- Read on active at `x`, meter on common tag at `x'`. -/
lemma Priced.read_at {U e} (p : L.Priced U X e) (l : A.D.Stone) :
    X.M.read X.r t x.strings l e = c.toll C' σ eq U ((n:ℕ)*A.depth) x'.strings l := by
  obtain ⟨-, _, _, g, s, rfl⟩ := p
  obtain ⟨_, h⟩ := (cal.unique x.pilot l).exists
  exact pay B ha σ eq cal x h here x' hp g s

end

variable {L}
  (σ : Tag R.p F.K) (eq : ∀ j, C.tag j = σ)
  (cal : X.M.Calibrated X.r t C)
  (here : C.At (A.T.eval t))
include B ha cal here

lemma Priced.read {U e} (p : L.Priced U X e) (z : C.Strings) (l : A.D.Stone) :
    X.M.read X.r t z l e = c.toll C σ eq U ((n:ℕ) * A.depth) z l := by
  obtain ⟨a,rfl⟩ := Scene.strings_surjective z
  exact p.read_at B ha σ eq cal a (L.read C σ eq t ha.nonzero ha.small here) a rfl _

end Shape.Center.Latch
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
