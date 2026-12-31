module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Mail
public import OAI.NumberTheory.Langlands.BUP.UltraAPI
public import OAI.NumberTheory.Langlands.Price.PostageLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Knot.JointRead
import OAI.NumberTheory.Langlands.PriceBand
import OAI.NumberTheory.Langlands.Price.D

/-! Pass postage inequalities through Joint ultralimits. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak

open DG _root_.CategoryTheory Filter Topology Knot

public theorem mail_proof [BUP.Law] [Price.PostageLaw] : MailLaw where
  iso {k S T x y y'} good e h p := by
    simpa only [Price.postage, Price.allowance, T.price.bandHigh_iso good.capped.charge _ _ e,
      T.price.r_iso _ e] using h p
  bridge {S V T k f x y I U} _ {z} _ g _ o j path p := by
    have ty : Tendsto (fun i => V.price.postage V.pay p (z i)) U.f
        (𝓝 (T.price.postage T.pay p y)) :=
      (j.read_band (fun _ => g) _ _).const_mul 8
    have ta : Tendsto (fun i => V.price.allowance k p (z i)) U.f
        (𝓝 (T.price.allowance k p y)) :=
      ((j.read_r p).add (j.read_r (p-1/2))).const_mul _
    have eq : V.price.postage V.pay p (f.obj x) = S.price.postage S.pay p x := by
      rw [Price.postage, Price.postage, o.read_band g]
    rw [← eq]
    exact le_of_tendsto_of_tendsto' (ty.const_sub _).norm ta
      (fun i => Price.PostageLaw.path g.complete g.capped (path i) p)
  limit s t a b h := Price.PostageLaw.transfer s.complete t.complete s.capped t.capped a b
    (fun p n => h n p)

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
