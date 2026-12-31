module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Coeff
public import OAI.NumberTheory.Langlands.BUP.Gather.CoeffPanel
public import OAI.NumberTheory.Langlands.LatticeModifications.Operator
public import OAI.NumberTheory.Langlands.Probe.Show
public import OAI.NumberTheory.Langlands.BookUtil
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic

/-!
# Coefficients: venue change and mixing
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Test
open _root_.CategoryTheory DG Lab Filter


variable [Probe.PricingAPI] [Probe.ComparisonAPI] [TariffLaw] [OperatorLaw] [PianoLaw]
    {ι : Type} {S : Test ι} {d : ℕ} (r : S.Rich d)
include r

theorem coeff_show (M N : Metal) (F : M.C ⟶ N.C) {c : ℝ}
    (f g) (p : M.price.Complete) (q : N.price.Complete)
    (h : F.Shows M.price N.price c) :
    (S.venue M.price f).Leg (S.venue N.price g) S.cone (.id ι) (.id ι) (F.diag S.T.bar) c := by
  refine Venue.Leg.of_shows ⟨r.finite, _, (r.priced p).bench⟩
    ⟨r.finite, _, (r.priced q).bench⟩ ?_
  intro z hz
  obtain ⟨σ,_,n,s,α,w,a,rfl,b⟩ := r.operator hz
  have l := (a.display r ⟨_,p⟩ b.mem hz (h:=f)).of_iso
    (α.barMap.pull M.C).hArr.symm
  have v := (a.display r ⟨_,q⟩ b.mem hz (h:=g)).of_iso
    (α.barMap.pull N.C).hArr.symm
  apply DMap.shows_of_trans (DMap.shows_one.mpr v)
  rw [F.diag_pull,mul_comm]
  exact (DMap.shows_one.mpr l).trans (Probe.shows_diag n p q h b.mem)

variable [BookLaw] [Price.InitialAPI] [BUP.Law] [Price.Brody] [Probe.FundingAPI]
open BUP.Gather

set_option backward.isDefEq.respectTransparency.types false in
theorem coeff_mix {I : Type} {U : UFrame I} [U.CI] (M : I → Metal)
    (p : ∀ i, (M i).price.Complete) (K : BUP U _) (h f g) : S.Mixes M K h f g := by
  let P : BUP.Firms (fun i => (M i).C) := fun i => ⟨_,p i⟩
  let V := fun i => S.venue (P i).val (f i)
  let W := S.venue (BUP.Matches.firm h).val g
  let V' := Venue.mix U V
  let L := (Catalog.family U V).bup
  have crew : Venue.Crew U V := ⟨inferInstance,r.finite,d,.of_forall fun i => (r.priced (p i)).bench⟩
  have test {z} (hz : z ∈ S.cone.tube) :
      Builds L K ∧ (map L K).Shows (V'.P.price z) (W.P.price z) 1 := by
    obtain ⟨σ,_,n,s,α,w,a,rfl,b⟩ := r.operator hz
    have l := crew.stock.inPrint.family_matches hz
    have m := BUP.MatchesNow.panel_rational n (P:=P) h b.mem
    have t := builds α b.generates h l m (fun i => a.display r (P i) b.mem hz)
    refine ⟨t,?_⟩
    have e : V'.P.price (s.route w) = BUP.Matches.fare l := crew.stock.inPrint.family_price hz
    rw [e]
    exact shows α l m (fun i => a.display r (P i) b.mem hz) t
      (a.display r (BUP.Matches.firm h) b.mem hz)
      (BUP.MatchesNow.reports_rational (P:=P) h b.mem m)
  have b := (test S.cone.base_mem).1
  have sw : W.Staffed := ⟨r.finite, _, (r.priced (BUP.Matches.firm h).2).bench⟩
  exact ⟨map L K, Venue.Leg.of_shows crew.mix sw (fun _ hz => (test hz).2), b.via,b.lift⟩

omit r in
theorem coeff : CoeffLaw where
  showLeg r := coeff_show r
  mixes r := coeff_mix r

end OAI.NumberTheory.Langlands.LatticeModifications.Test
