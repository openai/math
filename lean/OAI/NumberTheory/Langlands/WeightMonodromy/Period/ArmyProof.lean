module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Army
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Pier
public import OAI.NumberTheory.Langlands.WeightMonodromy.PackLaw
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Target
public import OAI.NumberTheory.Langlands.Panel.EvalAPI
public import OAI.NumberTheory.Langlands.Panel.Session.SessionAPI
public import OAI.NumberTheory.Langlands.SessionFrame

import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Pier.Moored.MoorReceipt
import OAI.NumberTheory.Langlands.WeightMonodromy.Playback
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Manifest.Cash
import OAI.NumberTheory.Langlands.VisibleCp

/-!
# Proof of the arithmetic input

Choose a threshold first; for every clock above it we can work at each
tick on the pier, with a diagram and chamber. That gives the manifest.
Playback handles realization and grading, leaving the desk argument
for budget.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open Sight _root_.Filter

public theorem proveMuster [EN.Env]
    [Panel.Session.API] [Panel.BookAPI] [Panel.Session.FrameAPI] [Panel.EvalAPI]
    [CutRepAPI] [Sparse.PackingAPI]
    (sm : SmoothingAPI.{0}) (site : Sight.Target)
    (sp : Sparse.Theorem) (pick : PierAPI) :
    MusterAPI := by
  obtain ⟨b,-,build⟩ := site
  obtain ⟨d,-,enough⟩ := sp
  intro c hc
  obtain ⟨t₀,ht⟩ := eventually_atTop.1 ((pick c hc).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max b d))))
  refine ⟨t₀,fun h h₀ => ?_⟩
  let r : Run := ⟨h,c⟩
  have stage (i) : ∃ A : Cabinet (r.Page i) r.P.p (r.divisor i)⁻¹,
      ∃ q : Receipt r.c (r.t i) A.signals, q.OK ∧ q.lens.Jensen q.ρ A.bank := by
    obtain ⟨⟨p,hp⟩,hi⟩ := ht _ (h₀ i)
    obtain ⟨D,wild,sparse,see⟩ := build _ hp.setup.request c.P.p p.v
      (congrArg Subtype.val (p.K.p_visible p.α)) p.addr (p.K.localProj p.α)
      (p.K.localCp p.α) (p.K.norm_localCp p.α)
      (fun g x => by rw [GField.localCp_incl, GField.localCp_incl, GField.localCp_localProj])
      (r.Page i) _ (inv_pos.mpr (r.divisor_pos i))
    obtain ⟨hb,hd⟩ := max_le_iff.mp (hi.trans hp.T)
    have moored : p.Moored D.diagram :=
      ⟨hp,r.t_pos i,D.valid,wild p.v,
        enough hd hp.setup D.valid D.bounded hb (wild p.v)⟩
    obtain ⟨A,⟨C⟩⟩ := see p.post.x (by rw [p.width_post]; exact moored.H_pos)
    exact ⟨A,moored.receipt D.rate_eq sparse C⟩
  choose army get ok jensen using stage
  let A : r.Army := army
  let m : A.files := ⟨get,ok⟩
  exact m.mustered sm m.cashbox jensen

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
