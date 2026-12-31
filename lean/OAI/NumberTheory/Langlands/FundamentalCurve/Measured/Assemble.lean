module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Lab.Transfer
public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.TilePrices.Read
import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.PriceExists

/-!
# From root measurement to an audience
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Measured

open CategoryTheory Forms Sites

variable {k : Type} [Field k]
  {R B : CommAlgCat.{0} k} {G : Type} {L : Lab R G} {d : Deco B} {f : B ⟶ R}

public lemma Lab.Measurement.wide (M : L.Measurement)
    (hc : FppfClosed B) (hu : ∀ b ∈ d.denom, IsUnit (f b))
    (hs : d.Sees (fun b => L.S.size L.rt (f b))) (s) :
    Wide d (f ≫ M.A.inc s) := by
  apply wide_of_sees hc (fun b hb => (hu b hb).map (M.A.inc s).hom)
  apply hs.mono zero_lt_one
  intro b
  rw [one_mul,ConcreteCategory.comp_apply,M.A.locus_inc]
  exact (M.m.P.mono inf_le_right).trans (M.m.mass_D _)

variable [Uncountable k] [Points k] [Points.HeightAPI k] [HaveOmega k] [RatPSD.StepAction]

namespace Lab.Measurement
variable (M : L.Measurement)

public lemma reads {s} (hf : Wide d (f ≫ M.A.inc s)) :
    Reads f (M.T.act (M.A.inc s)) (fun p => M.hear s ((L.q L.rt).of p)) (M.T.read hf) := by
  simp_rw [M.hear_of]
  exact M.T.reads hf f _ rfl

lemma audience (hf : Wide d (f ≫ M.A.inc ⊤)) :
    Nonempty (Audience d f L.S L.q L.rt) := by
  choose g e using fun (x : B) (h : IsUnit (f x)) => (principal_toAway B x).exists_lift f h

  have eq x h : toAway B x ≫ g x h ≫ M.A.inc ⊤ = f ≫ M.A.inc ⊤ := by
    rw [← Category.assoc,e]
  exact ⟨{
    K := M.T.H ⊤
    act := M.T.act (M.A.inc ⊤)
    hear := M.hear ⊤
    contract := M.hear_le ⊤
    hear_act := M.hear_act ⊤
    descend := fun _ => L.descend _
    descend_of := L.descend_of
    reflect := M.reflect
    read := M.T.read hf
    reads := M.reads hf
    readL := fun x h => M.T.read (hf.away (eq x h))
    readsL := by
      intro x h f' sq
      have ef : f' = g x h := by rw [← cancel_epi (toAway B x),sq,e]
      subst f'
      exact M.reads _
    res := fun x h y => (M.T.map_read hf (d.hom_push _) _ (eq x h) y).symm }⟩

end Lab.Measurement

variable (k) in
public theorem haveAudience : HaveAudience k where
  exists_audience := by
    intro A R G d f S a q _ rt hc hu hs hm ht he
    let L : Lab R G := ⟨S,rt,a,ht,hm⟩
    have eq : q = L.q := funext he
    subst q
    have := havePrices k
    obtain ⟨M⟩ := HavePrices.exists_measurement L
    exact M.audience (M.wide hc hu hs _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Measured
