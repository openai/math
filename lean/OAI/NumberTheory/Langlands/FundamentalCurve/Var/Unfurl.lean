module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Herald
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Swing
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# High penalty against anchored target
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {m n : Machine D.P} {E F : N}

variable {w w' : Ctx Noise} {V : Voice D} {g : Gallery D}
variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [LengthComplete C]

open scoped Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Matching Ranked Filter Topology
variable {ι : Type}

lemma covers_full {X : N} (u : Sb (X ⊗ₒ E)) (c : Check F)
    (e : len N c.code = len N F) (p : c.map.Epic) :
    covers u c = wing u ⊤ := by
  have m := (len_faithful N).monic_of_rk (((len N).rk_epic p).trans e)
  have n : (X ◁ₐ (E ◁ₐ c.map)).Monic :=
    (IsoA.refl _).hom_monic.tensor ((IsoA.refl _).hom_monic.tensor m)
  rw [covers, ← n.pull_push (wing u ⊤), Wings.wing_pushR,Mor.push_top,p.range]

variable {T : Rule m E}

lemma Arc.Anchored.unfurl_extra (ht : D.Anchored T) (i : m.Emb n) (c : Loom D.P n.A)
    (away : ∀ j t a, (c.lab j).hook t ≠ i.a a) :
    (unfurl n c E).hom.push (T _ (i.trans (.take n c))) =
      sail (D.S.link n c) E ⊓ wing (T _ i) ⊤ := by
  rw [ht.extra _ _ away, (unfurl ..).hom_monic.push_inf, unfurl_apply]
  congr 1
  rw [tote,wing, ← Mor.seq_push]
  apply congrArg (fun f => Mor.push f _)
  unfold unfurl hatch leanRight Machine.onTake
  strings

lemma Voice.Sale.penalty {A : Shape} {p : V.Air A} {k r : ℝ} {x : Plug D.P A}
    (sale : V.Sale p k r x) (ht : D.Anchored T) (i : m.Emb n) (h : D.Green n)
    (f : A.pos ↪ n.A.pos) (away : ∀ a b, f a ≠ i.a b) :
    V.report i p f (k - D.cost n (V.col p) f) [(r.toNNReal,T)] =
      rk (T _ (i.trans (.take n (.leaf (x.plug f))))) / D.S.total n := by
  let J : Folio _ := [((0,r),T n i)]
  have pr : 0 ≤ r := sale.payout ▸ (len N).nonneg _
  have fit : J.Fits r := by simp [J,Folio.Fits,pr]
  have e : J.fees = [(r.toNNReal,T n i)] := by simp [J,Folio.fees]
  change V.bid _ _ _ _ [(r.toNNReal,T n i)] = _
  rw [← e,sale.quote _ J h (by simp [J]; exact ht.formula.le ..) fit]
  congr 1
  obtain ⟨a,b⟩ := D.meter.window (x := x.stamp) ⟨sale.individual, le_refl _,pr,sale.payout.ge⟩
  rw [sub_zero] at a
  rw [← rk_iso (unfurl _ _ E) (T _ _), ht.unfurl_extra _ _ (fun _ _ b => away _ b)]
  simp only [Meter.run, J, List.foldr_cons,List.foldr_nil]
  erw [covers_full _ _ (a.trans sale.payout.symm) b]

end OAI.NumberTheory.Langlands.FundamentalCurve.Var
