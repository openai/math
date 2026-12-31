module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ProductSecants
public import OAI.NumberTheory.Langlands.RankQuot
import OAI.NumberTheory.Langlands.WireSys.RightAct.ProductLaw
import OAI.NumberTheory.Langlands.WireSys.ULExist
import OAI.NumberTheory.Langlands.WireSys.UL.ULHom
import OAI.NumberTheory.Langlands.WireSys.AttainedSub
import OAI.NumberTheory.Langlands.WireSys.UL.ULFull

/-!
# Eliminating an axis by duplication
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}

open Filter Topology

namespace Duplicate

variable [T.product.Valid] [T.SecantLaws]

def first : J ↪ Option J := ⟨some, Option.some_injective _⟩

open Classical in
def second (y : J) : J ↪ Option J :=
  ⟨fun j => if j = y then none else some j, by
    intro i j e
    dsimp only at e
    split_ifs at e with h k k
    · exact h.trans k.symm
    · exact Option.some.inj e⟩

def move (T : Tower B) (n : ℕ) : T.Z := (.ofAdd n,1)

variable {S : WireSys B.R.N} (Q : UL UFrame.omega (fun _ => T.prod J) S)

private theorem duplicate (x : J) :
    ∃ e : (T.prod (Option J)).Emb S, (e.comp (T.reindex first) = Q.diag) ∧
      (∀ {X} (q : T.unary.pred X), e (T.axis none q) =
        Q.cls fun n => T.axis x (T.D.action.act (move T n) q)) := by
  let f : Option J → J := fun j => j.getD x
  let z (n : ℕ) : Option J → T.Z
    | some _ => 1
    | none => move T n
  have hz : T.EscapesOn f z UFrame.omega.f := by
    have h : Tendsto (fun n : ℕ => (n : ℝ)) UFrame.omega.f atTop :=
      tendsto_natCast_atTop_atTop.mono_left UFrame.omega_le_atTop
    rintro (_|i) (_|j) he ne
    · contradiction
    · simpa [z,move]
    · simpa [z,move]
    · exact (ne (congrArg some (show i = j from he))).elim
  obtain ⟨e,he⟩ := (hz.secant Q).exists
  refine ⟨e,T.product.hom_ext ?_,he none⟩
  intro j _ q
  change e (T.reindex first (T.axis j q)) = _
  rw [T.reindex_axis, he]
  change Q.cls (fun _ => T.axis j (T.D.action.act 1 q)) = _
  simp only [RightAct.act_one_app, UL.diag_app]
  rfl

variable [RankQuotients.{0}]

theorem second_eq {p : (T.prod J).pred X} (hp : (T.const y).mem p) :
    T.reindex (second y) p = T.reindex first p := by
  obtain ⟨_,⟨Q⟩⟩ := (bdd_const UFrame.omega (T.prod J)).exists_ul
  obtain ⟨e,h,h'⟩ := duplicate Q y
  have h₂ : e.comp (T.reindex (second y)) = Q.lift fun n => T.actAt y (move T n) := by
    apply T.product.hom_ext
    intro j _ q
    change e (T.reindex _ (T.axis j q)) = Q.cls fun n =>
      (T.product.action J).act (T.here y (move T n)) (T.product.axis j q)
    simp_rw [T.reindex_axis, T.product.act_axis]
    by_cases ne : j = y
    · subst j
      rw [show second y y = none from ite_eq_left rfl, h']
      simp only [here_self]
      rfl
    rw [show second y j = first j from ite_eq_right ne, ← T.reindex_axis]
    simp only [T.here_ne ne, RightAct.act_one_app]
    exact show (e.comp (T.reindex first)) (T.axis j q) = Q.diag (T.axis j q) from h ▸ rfl
  apply e.injective
  change (e.comp (T.reindex (second y))) p = (e.comp (T.reindex first)) p
  rw [h, h₂, UL.lift_app, UL.diag_app]
  exact congrArg Q.cls (funext fun n => T.mem_const.mp hp _)

/-- Fold the duplicate onto a remaining axis. -/
theorem eliminate [Nonempty I] (f : I ↪ J) (hf : ∀ j, j ≠ y → j ∈ Set.range f)
    {p : (T.prod J).pred X} (hp : (T.const y).mem p) :
    (T.reindex f).range.mem p := by
  obtain ⟨_,⟨P⟩⟩ := (bdd_const UFrame.omega (T.prod I)).exists_ul
  obtain ⟨_,⟨Q⟩⟩ := (bdd_const UFrame.omega (T.prod J)).exists_ul
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  obtain ⟨e,h,h'⟩ := duplicate Q (f i)
  let g := P.mapEmb Q (fun _ => T.reindex f)
  have h₂ : g.range.mem (Q.diag p) := by
    rw [← h, Emb.comp_app, ← second_eq hp]
    have := P.attained
    let e' := e.comp (T.reindex (second y))
    have hr : ⊤ ≤ e'.comap g.range := by
      rw [← T.product.generated]
      refine Sub.attain_le (iSup_le ?_) (e'.attainClosed_comap g.attainClosed_range)
      rintro j _ _ ⟨q,rfl⟩
      change g.range.mem (e (T.reindex _ (T.axis j q)))
      rw [T.reindex_axis]
      by_cases ne : j = y
      · rw [ne, show second y y = none from ite_eq_left rfl, h']
        refine ⟨P.cls (fun n => T.axis i (T.D.action.act (move T n) q)), ?_⟩
        simp only [g, UL.mapEmb_cls, reindex_axis]
      obtain ⟨k,rfl⟩ := hf _ ne
      rw [show second y (f k) = first (f k) from ite_eq_right ne, ← T.reindex_axis]
      refine ⟨P.diag (T.axis k q), ?_⟩
      simp only [g, UL.diag_app, UL.mapEmb_cls, reindex_axis]
      rw [← T.reindex_axis first]
      exact show Q.diag (T.axis (f k) q) = (e.comp (T.reindex first)) (T.axis (f k) q) from h ▸ rfl
    exact hr (p := p) trivial
  obtain ⟨q,hq⟩ := h₂
  obtain ⟨r,rfl⟩ := P.surj q
  simp only [g, UL.mapEmb_cls, UL.diag_app, Q.eq_iff] at hq
  exact ((T.reindex f).metricClosed_range X).mem_of_tendsto
    (tendsto_iff_dist_tendsto_zero.mpr hq) (Eventually.of_forall fun n => ⟨_,rfl⟩)

end Duplicate
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
