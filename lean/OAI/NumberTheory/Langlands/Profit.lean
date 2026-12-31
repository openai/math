module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pricing.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pricing.Restrict
public import OAI.NumberTheory.Langlands.RankHomScore
public import OAI.NumberTheory.Langlands.WireSys.RankHom
import OAI.NumberTheory.Langlands.CutTilt.CutTiltNear
import OAI.NumberTheory.Langlands.Degree.HN

/-!
# Profit comparisons

* Recognizing when slopes are preserved.
* Restricted vs unrestricted pricing.
* Extending profit preservation by density.
-/

public section

namespace OAI.NumberTheory.Langlands

theorem RankHom.mapScore_hn_of_le
    {L M : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    [CompleteLattice M] [Ranked M] [CutOK M]
    {D : Degree L} {E : Degree M} (f : RankHom L M)
    (hs : f.scale = 1)
    (hle : ∀ t, D (D.hn.ge t) ≤ E (f (D.hn.ge t)))
    (hp : E.profit ≤ D.profit) :
    f.mapScore D.hn = E.hn := by
  refine Degree.IsHN.eq fun t => (E.net_le_profit ..).antisymm ?_
  refine le_trans (EReal.coe_le_coe_iff.mpr (hp t)) ?_
  rw [← D.net_hn_ge, f.ge_mapScore, Degree.net, Degree.net, f.rk_apply, hs, one_mul]
  exact add_le_add (hle t) le_rfl

variable {C : Ac} [Tensor C] {V W : WireSys C} {A : C}

theorem WireSys.Emb.bonus_app (f : V.Emb W) (J : CutTilt (V.pred A)) (p : V.pred A) :
    (J.refMap f.app).bonus (f p) = J.bonus p :=
  J.bonus_refMap_eq _ _ _ (by intro x _; rw [← f.app_inf, f.rk_app])

namespace ArithmeticIntersections.Elim.Pricing

variable {S : Symbols C} [V.Complete] [W.Complete]

section Restrict
variable (P : Pricing S W) (f : V.Emb W) (x : S.sym A) (J : CutTilt (V.pred A))

theorem restrict_tilt (p : V.pred A) :
    (P.restrict f).tilt x J p = P.tilt x (J.refMap f.app) (f p) := by
  simp only [tilt, Degree.add_apply, restrict_degree, CutTilt.degree_apply, f.bonus_app]

theorem restrict_profit_le :
    ((P.restrict f).tilt x J).profit ≤ (P.tilt x (J.refMap f.app)).profit := by
  refine fun t => Degree.profit_le _ fun p => ?_
  rw [Degree.net, P.restrict_tilt, ← f.rk_app p]
  exact Degree.net_le_profit ..

theorem restrict_hn (h : ((P.restrict f).tilt x J).profit =
    (P.tilt x (J.refMap f.app)).profit) :
    (f.rankHom A).mapScore ((P.restrict f).tilt x J).hn =
      (P.tilt x (J.refMap f.app)).hn :=
  (f.rankHom A).mapScore_hn_of_le rfl (fun _ => (P.restrict_tilt ..).le) h.ge

end Restrict

theorem profit_eq_closure (P : Pricing S V) (Q : Pricing S W) (f : V.Emb W)
    (x : S.sym A) {ι : Type*} (g : ι → V.pred A)
    (eqn : ∀ K : CutTilt ι, (P.tilt x (K.refMap g)).profit =
      (Q.tilt x ((K.refMap g).refMap f.app)).profit)
    (J : CutTilt (V.pred A)) (h : J.Uses (· ∈ closure (Set.range g))) :
    (P.tilt x J).profit = (Q.tilt x (J.refMap f.app)).profit := by
  funext t
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨K, hk⟩ := J.exists_near_map g h (half_pos he)
  rw [zero_add, ← add_halves ε]
  refine (abs_sub_le _ ((P.tilt x (K.refMap g)).profit t) _).trans (add_le_add ?_ ?_)
  · exact hk.abs_profit_sub_le _ _
  · rw [eqn]
    exact (hk.symm.isometry f.app f.dist_app).abs_profit_sub_le _ _

end ArithmeticIntersections.Elim.Pricing
end OAI.NumberTheory.Langlands
