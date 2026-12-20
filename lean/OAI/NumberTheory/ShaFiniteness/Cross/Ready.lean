module

public import OAI.NumberTheory.ShaFiniteness.Cross.Reference
public import OAI.NumberTheory.ShaFiniteness.FS.Width
import OAI.NumberTheory.ShaFiniteness.Cross.Stability

/-!
# Ready masks

Enlargements along the mesh are calibrated well-defined subbundles.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Cross.Run
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits Stage Stage.Obj Function

variable {D : Script} [TapeTheory] [FlagTheory.{1}]
    {S : FS D} {p q : Nat.Primes} {R : S.Dose p} {s : S.menu} {d : ℝ}
    (r : Run R s q d)

lemma ev_insert (i : Fin r.grid.n) :
    (r.path.ev i.castSucc).comp (r.path.insert i) =
      ((S.slot s).vert (D.pow q d)).comp (r.path.ev i.succ) :=
  Hom.ext fun x => DFunLike.congr_fun
    (S.ev_send s (D.good_pow q r.pos.le) (D.wc_pow _ r.pos.le (r.step_eq i).le))
    (r.includeMap i.succ x)

lemma stable_trace {M : (S.slot s).obj.Cut} (h : (S.slot s).Stable M)
    (u : FinEmb D.K p) {P : ℝ} (hP : 0 ≤ P) :
    (r.path.bar ⟨p,u⟩ hP).Stable (R.bar s u P M) := by
  refine r.path.stable_trace r.ev_insert (h q d) _ (fun i => ?_) hP
  obtain ⟨t,ht⟩ := r.facts.unit r.ne d (r.time i.succ) (r.time i.castSucc) u
  obtain ⟨g,hg⟩ := r.facts.unit r.ne (-d) (r.time i.castSucc) (r.time i.succ) u
  exact ⟨_,t,g,ht,hg,(S.slot s).vert_pow_left q d⟩

structure Ready (M : (S.slot s).obj.Cut) : Prop where
  cal (j) : (S.slot s).Cal (r.slide M j)
  good (j) : (S.slot s).Good (r.slide M j)

namespace Ready
variable [BasicPriceTheory] {r} {M : (S.slot s).obj.Cut}

lemma ok (h : r.Ready M) : r.Ok M where
  anti := r.anti_slide M
  zero := r.slide_zero M
  last := r.slide_last M
  stable j := r.path.stable_of r.ev_insert ((h.cal j).stable q d)
    ((S.slot s).vert_pow_bijective q d).1
  good j k := (WC.Bundle.good_modify ((S.slot s).can (r.time j))
    (h := S.bases_fin R.hist s)).mpr ((h.good k).can _)
  hit i := r.hit M i

lemma stable (h : r.Ready M) : (S.slot s).Stable M :=
  (r.slide_last M) ▸ (h.cal _).stable

end Ready
end OAI.NumberTheory.ShaFiniteness.Cross.Run
