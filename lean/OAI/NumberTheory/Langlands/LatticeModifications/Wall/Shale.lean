module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallPlateau
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Pennon
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Footprint
import OAI.NumberTheory.Langlands.AG.Crystal
import OAI.NumberTheory.Langlands.SpacePullback

/-! # Construction of PlateauAPI -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space _root_.CategoryTheory Filter

variable {R : Roster} {S : Shape R} {O : Layer S}
  {F : FieldOver R.toGround} {D : Setting R}
  {t : unitBall F.K} {r : Reading D O}
  {T : Trait S} {M : Model O T}

namespace Model

lemma edge_eval {N} {s : M.FlexLift N} (lin : ∀ L, Nonempty (Pennon s L))
    (V : ValEnv R.k) {x y : M.space V.R} {e a}
    (h : s.Edge e a x y) (hx : M.param.val x ≠ 0) (hy) :
    VDivR.eval V x hx = VDivR.eval V y hy := by
  refine RealCoeff.ext (fun d => ?_)
  rw [VDivR.eval_of,VDivR.eval_of]
  induction d with | div L =>
    obtain ⟨p⟩ := lin L
    exact VLine.height_transport V hx hy L L rfl rfl (p.act h) (p.bij h).2
      (p.act (h.map V.ι)) (fun u => (p.natural h V.ι u).symm) (p.frame ..)

lemma ne (ht : 0 < -Real.log ‖t‖) : t ≠ 0 := by rintro rfl; simp at ht

variable [ChartedAPI R.k]

lemma table (h : M.Valid) : M.deck.Valid := by
  have sq : IsPullback (𝟙 _) M.deck.project M.map prod.fst :=
    isPullback_of_app rfl (fun _ _ _ g _ => g)
      (fun _ x _ e => ⟨x,rfl,Prod.ext e (funext fun i => i.elim)⟩)
  exact ⟨h.layer,h.charted,h.proper.base sq,h.iso.base sq,h.dense⟩

variable [Deck.PlayAPI R]

lemma arrives (h : M.Valid) (ht : 0 < -Real.log ‖t‖) p d : ∃! x, M.Arrived r t p d x := by
  obtain ⟨x,hx,u⟩ := Deck.PlayAPI.unique (table h) r ht d p (fun i => i.elim)
  exact ⟨x,hx.layer,fun _ g => u _ ⟨g,fun i => i.elim⟩⟩

attribute [local instance] UFrame.externalAlg

lemma flat (hs : Sounding R.toGround) (hm : PerfectQP (R.meadow Empty))
    (h : M.Valid) (ht : 0 < -Real.log ‖t‖) (e : VDivR M.param) :
    ∀ᶠ δ in atTop, ∀ p p' : Pilot S F, Pilot.Aligned δ p p' →
      ∀ d, M.measure r t p d e = M.measure r t p' d e := by
  have ev : ∀ᶠ δ in atTop, M.deck.Keeps r t (fun x y => ∀ hx hy,
      VDivR.eval (F.valEnv ht) x hx e = VDivR.eval (F.valEnv ht) y hy e) δ := by
    refine (table h).keeps hs hm (ne ht) ?_
    intro U I d a b X Z hX hZ eq
    have nz := (Deck.PlaySeq.tval I hX).trans_ne (I.sees t (ne ht))
    have := I.vc.valuation
    have : IsLocalRing (U.up F.ring) :=
      inferInstanceAs (IsLocalRing (U.up (F.valEnv ht).R))
    have ll := IsLocalHom.of_surjective I.send.hom.toRingHom I.surj
    have : IsLocalHom I.send.hom := ⟨ll.1⟩
    exact @VDivR.crystal _ U _ _ _ _ _ (F.valEnv ht) I.S _ I.send _ this _ _ X Z hX hZ eq nz e
  filter_upwards [ev] with δ keep p z hp d
  have u := arrives (r := r) h ht p d
  have v := arrives (r := r) h ht z d
  obtain ⟨x,hx⟩ := u.exists
  obtain ⟨y,hy⟩ := v.exists
  erw [measure_spec ht u hx,measure_spec ht v hy,LinearMap.smul_apply,LinearMap.smul_apply]
  exact congrArg (_ • ·) (keep p z hp d (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
    x y ⟨hx,fun i => i.elim⟩ ⟨hy,fun i => i.elim⟩ (hx.touch ht).hx (hy.touch ht).hx)

end Model

open Model Shape

public lemma shale (R : Roster) [ChartedAPI R.k] [Deck.PlayAPI R]
    (hs : Sounding R.toGround)
    (hm : ∀ (σ : Type) [Finite σ], PerfectQP (R.meadow σ))
    (hp : ∀ {S : Shape R} {O : Layer S} {T : Trait S} {N : Precision S}
      {M : Model O T}, M.Nice → ∀ {m : ℕ} (s : M.Slack N m) (L : VLine M.param),
        Nonempty (Pennon s.toFlex L)) : PlateauAPI R where
  deck := table
  plateau h _ _ _ _ := flat hs (hm Empty) h.toValid
  park hy _ _ _ _ ht := hy.parks hs (hm _) (Model.ne ht)
  invariant {S A O M} v loose {D} r {F t C} h p {a} ha d := by
    have ht : 0 < -Real.log ‖t‖ := h.depth.symm ▸ A.positive
    obtain ⟨m,s⟩ := loose
    obtain ⟨s⟩ := s
    obtain ⟨x,hx⟩ := (arrives (r := r) v.toValid ht p d).exists
    have hy := hx.lift h ha s.toFlex
    rw [measure_spec ht (arrives v.toValid ht ..) hy,measure_spec ht (arrives v.toValid ht ..) hx]
    have fits : (Actor.lower (show (O.level:ℕ∞) ≤ ⊤ from le_top) a).Fits
        (A.T.adjust A.N (M.flexBase.app x) h.drift) := by rw [hx.flexBase]; exact ha.lower _
    refine (congrArg (_ • ·) (edge_eval (hp v s) (F.valEnv ht) (e := h.drift)
      (a := Actor.lower le_top a) ?_ (hx.touch ht).hx (hy.touch ht).hx)).symm
    exact ⟨fits,rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
