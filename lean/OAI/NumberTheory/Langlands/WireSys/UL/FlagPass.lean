module

public import OAI.NumberTheory.Langlands.WireSys.FlagSpec
public import OAI.NumberTheory.Langlands.WireSys.Echo.FlagEcho
public import OAI.NumberTheory.Langlands.WireSys.UL
public import OAI.NumberTheory.Langlands.RankUL.ULRankLimit
public import OAI.NumberTheory.Langlands.ScoreRep
import OAI.NumberTheory.Langlands.RankLimit.ScoreRepClosed
import OAI.NumberTheory.Langlands.RankedMoments

/-! Representative compatibility for placements on flags. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WireSys.UL
open Filter _root_.Topology

variable {C : Ac} [Tensor C] {S D T : WireSys C} {I : Type} {U : UFrame I} {X : C}
variable {R : I → WireSys C} [∀ i, (R i).Complete]
variable [S.Complete] [D.Complete] [T.Complete]

section

variable (Q : UL U R T)

abbrev Rep (x : ∀ i, (R i).Flag X) (y : T.Flag X) :=
  (Q.rankLimit X).Rep x y

lemma rep_exact (x : ∀ i, (R i).Flag X) (y : T.Flag X)
    (h : ∀ r, y.ge r = Q.cls fun i => (x i).ge r)
    (hl : ∀ᶠ i in U.f, (x i).law = y.law) :
    Q.Rep x y where
  hasScore := ⟨fun r => (y.gt_le_ge r).trans_eq (h r), fun r => (h r).ge⟩
  moment := tendsto_const_nhds.congr' (by
    filter_upwards [hl] with i hi
    rw [one_mul, Score.pair_self_eq_integral, Score.pair_self_eq_integral, hi])

lemma tendsto_flag_dist {x y : ∀ i, (R i).Flag X} {a b : T.Flag X}
    (hx : Q.Rep x a) (hy : Q.Rep y b) :
    Tendsto (fun i => dist (x i) (y i)) U.f (𝓝 (dist a b)) := by
  simpa using hx.tendsto_dist hy

lemma rep_spec (e : S.Emb T) (g : ∀ i, S.Spec (R i))
    (h : ∀ x : S.pred X, e x = Q.cls fun i => (g i).sp x)
    (x : S.Flag X) :
    Q.Rep (fun i => (g i).flag x) (e.flag x) :=
  Q.rep_exact _ _ (fun _ => h _) (Eventually.of_forall fun _ =>
    (Spec.law_flag _ x).trans (e.spec.law_flag x).symm)

end

lemma rep_echo {J Z : Type} {l : Filter Z} [CountableInterFilter l]
    {v : Filter J} {π : I → J} {z : I → Z}
    (hz : Tendsto (fun i => (π i,z i)) U.f (v.curry l))
    {A : WireSys C} [A.Complete]
    (Q : UL U (fun _ => D) T)
    (e : S.Emb T) (g : J → S.Spec A) (f : A.Echo D l)
    (h : ∀ x : S.pred X, e x = Q.cls fun i => f.rep ((g (π i)).sp x) (z i))
    (x : S.Flag X) :
    Q.Rep (fun i => f.flag ((g (π i)).flag x) (z i)) (e.flag x) := by
  have go (p : J → Z → Prop) (hp : ∀ j, ∀ᶠ a in l, p j a) :
      ∀ᶠ i in U.f, p (π i) (z i) :=
    hz.eventually (show ∀ᶠ x in v.curry l, p x.1 x.2 from
      (show ∀ᶠ j in v, ∀ᶠ a in l, p j a from Eventually.of_forall hp))
  apply Q.rep_exact
  · intro r
    refine (h (x.ge r)).trans (Q.cls_congr ?_).symm
    exact go _ (fun j => (f.cut _).score2_ge ((g j).flag x) r)
  · have hh := go _ (fun j => (f.cut _).score2_law ((g j).flag x))
    filter_upwards [hh] with i hi
    exact hi.trans ((Spec.law_flag _ x).trans (e.spec.law_flag x).symm)

end OAI.NumberTheory.Langlands.WireSys.UL
