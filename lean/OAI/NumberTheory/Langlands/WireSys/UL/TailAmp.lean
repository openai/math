module

public import OAI.NumberTheory.Langlands.PackOn.Install
public import OAI.NumberTheory.Langlands.WireSys.UL

/-!
# Tail ultraproduct lends an amplifier

Given chart presentations embedding into systems varying along an ultrafilter
(charts getting large), the ultraproduct contains the entire amplifier.
No density assumed.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.WireSys.UL

open Filter Classical

variable {N : Ac} [Tensor N] {I : Type*} {U : UFrame I} {T : I → WireSys N}
    {P R : WireSys N} (V : UL U T R)

section

variable {d : I → Prop}
    (f : ∀ i, d i → P.Emb (T i))

private def fill {X} (p : P.pred X) (i : I) : (T i).pred X :=
  if hi : d i then f i hi p else ⊥

private theorem fill_eq {X} {i} (hi : d i) (p : P.pred X) :
    fill f p i = f i hi p := dite_eq_left hi


private def partialDiag (h : ∀ᶠ i in U.f, d i) : P.Emb R where
  app p := V.cls (fill f p)
  app_top := by
    intros
    rw [← V.cls_top]
    exact V.cls_congr (h.mono fun i hi => by
      simp only [fill_eq f hi]
      exact (f i hi).app_top)
  app_bot := by
    intros
    rw [← V.cls_bot]
    exact V.cls_congr (h.mono fun i hi => by
      simp only [fill_eq f hi]
      exact (f i hi).app_bot)
  app_inf := by
    intros
    rw [← V.cls_inf]
    exact V.cls_congr (h.mono fun i hi => by
      simp only [fill_eq f hi]
      exact (f i hi).app_inf ..)
  app_sup := by
    intros
    rw [← V.cls_sup]
    exact V.cls_congr (h.mono fun i hi => by
      simp only [fill_eq f hi]
      exact (f i hi).app_sup ..)
  app_map := by
    intros
    rw [← V.cls_map]
    exact V.cls_congr (h.mono fun i hi => by
      simp only [fill_eq f hi]
      exact (f i hi).app_map ..)
  app_pre := by
    intros
    rw [← V.cls_pre]
    exact V.cls_congr (h.mono fun i hi => by
      simp only [fill_eq f hi]
      exact (f i hi).app_pre ..)
  app_cyl := by
    intros
    rw [← V.cls_cyl]
    exact V.cls_congr (h.mono fun i hi => by
      simp only [fill_eq f hi]
      exact (f i hi).app_cyl ..)
  rk_app p := by
    refine tendsto_nhds_unique (V.tendsto_rk _) (tendsto_const_nhds.congr' ?_)
    exact h.mono fun i hi => by
      dsimp only
      rw [fill_eq f hi, Emb.rk_app]

end

open scoped Ac

variable {S : Store} {B : ChartBook S} {K : PackOn B N} {c : I → B.Chart}

/-- The ultraproduct along growing charts contains an amplifier. The
second law computes closing by installing into those charts (the hypothesis
on representatives need only hold eventually). -/
public theorem tail_amp (d : K.Small P.mass) (t : Tendsto c U.f B.tails)
    (e : ∀ i, (P.spectate _ (d (c i))).Emb (T i)) :
    ∃ A : P.Amplifier K R,
      (∀ {X} (p : P.pred X), A.base p = V.cls (fun i => e i (P.ten.lcyl _ p))) ∧
      ∀ j {X} (p : P.pred (K.bat j ⊗ₒ X)) (q : ∀ i, (T i).pred X),
        (∀ᶠ i in U.f, ∀ h, q i = e i (K.put P h p)) →
          A.close j p = V.cls q := by
  let incl (i) (_ : True) := (e i).comp (P.spectateEmb _ _)
  let r (j i) (h : B.loc j ≤ B.loc (c i)) := (e i).comp (K.putEmb P d h)
  have ev (j) : ∀ᶠ i in U.f, B.loc j ≤ B.loc (c i) := t.eventually (B.eventually_le j)
  refine ⟨{
    small := d
    base := partialDiag V incl (eventually_true _)
    hide j := partialDiag V (r j) (ev j)
    hide_install {j k l} s X p := by
      apply V.cls_congr
      refine (ev l).mono fun i h => ?_
      rw [fill_eq (r l) h, fill_eq (r k) (s.right_le.trans h)]
      apply congrArg (e i).app
      change K.put P h _ = K.put P (s.right_le.trans h) p
      rw [← K.put_eq P s, K.put_put]
    hide_lcyl j X p := by
      apply V.cls_congr
      refine (ev j).mono fun i h => ?_
      rw [fill_eq (r j) h, fill_eq incl trivial]
      apply congrArg (e i).app
      exact K.install_lcyl P _ _
  }, ?_, ?_⟩
  · intro X p
    apply V.cls_congr
    exact Eventually.of_forall fun _ => fill_eq incl trivial p
  · intro j X p q h
    apply V.cls_congr
    exact ((ev j).and h).mono fun i hi => (fill_eq (r j) hi.1 p).trans (hi.2 hi.1).symm

end OAI.NumberTheory.Langlands.WireSys.UL
