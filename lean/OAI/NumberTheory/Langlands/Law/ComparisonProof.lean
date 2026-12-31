module

public import OAI.NumberTheory.Langlands.Law.Comparison
public import OAI.NumberTheory.Langlands.Law.Swap.API
public import OAI.NumberTheory.Langlands.Transverse.Balance
import OAI.NumberTheory.Langlands.Law.Compare.CompareFinite
import OAI.NumberTheory.Langlands.UFrame.BatteryStep
import OAI.NumberTheory.Langlands.Mixing
import OAI.NumberTheory.Langlands.ULPlan.Eventually

/-! # Stable isomorphism from equality of laws -/

namespace OAI.NumberTheory.Langlands.Law

open scoped Ac
open Filter

variable {C A : Ac.{0}} {F G : AF C A}

private theorem of_patch (t : ∀ x, Mor (F x) (G x)) (u : ∀ x, Mor (G x) (F x))
    (h : ∀ ⦃x y⦄ (f : Mor x y),
      F.map f = t x ≫ₐ G.map f ≫ₐ u y ∧ G.map f = u x ≫ₐ F.map f ≫ₐ t y) :
    Nonempty (AI F G) := by
  have k x := h (aid x)
  simp only [F.map_aid,G.map_aid,Mor.aid_seq] at k
  refine ⟨⟨fun x => ⟨t x,u x,(k x).1.symm,(k x).2.symm⟩, ?_⟩⟩
  intro x y f
  change _ ≫ₐ t y = t x ≫ₐ _
  rw [(h f).1,Mor.seq_assoc,Mor.seq_assoc,← (k y).2,Mor.seq_aid]

variable [Tensor A] [Abel A] [Measured A] [TensorMeasured A]

theorem BatteryIso.of_two (rich : BatteryRich A)
    {X Y} (x : len A X = 1) (y : len A Y = 1)
    (h : Nonempty (AI (amp F X) (amp G Y))) : BatteryIso F G := by
  obtain ⟨e⟩ := h
  obtain ⟨D,d,⟨f⟩⟩ := rich.match_iso X Y (x.trans y.symm)
  exact ⟨X ⊗ₒ D,by rw [len_tObj,x,d,mul_one],⟨
    (amp.assoc F X D).symm.trans ((e.post _).trans
      ((amp.assoc G Y D).trans (amp.change G f.symm)))⟩⟩

variable [Serre.Available.{0}] [QLinear A] [AllLengths A] [Transverse.ApproxAPI]

namespace Compare

theorem by_limit {I : Type} (U : UFrame I) [U.CI]
    (J : I → Finset (Arr C)) (hj : ∀ a, ∀ᶠ i in U.f, a ∈ J i)
    (h : ∀ i, ∃ V : Bool → A, (∀ s, len A (V s) = 1) ∧
      patch (amp F (V false)) (amp G (V true)) (J i)) :
    StableIso F G := by
  choose v w t u h using h
  let P := U.ranked (fun _ => A)
  let V s := P.obj (fun i => v i s)
    ⟨1, Eventually.of_forall (fun i => (w i s).le)⟩
  have m s : len _ (V s) = 1 :=
    tendsto_nhds_unique (U.ranked_transfers _ (V s))
      (tendsto_const_nhds.congr (fun i => (w i s).symm))
  let lift (H : AF C A) (s) := amp (H.seq (U.rankedDiag A)) (V s)
  have eq (H : AF C A) (s) {x y} (f : Mor x y) :
      (lift H s).map f = P.map (lift H s x) (lift H s y)
        (fun i => (amp H (v i s)).map f) := by
    change (U.rankedDiag A).map (H.map f) ▷ₐ V s = _
    rw [U.rankedDiag_map,← P.map_aid,← P.map_tensor]
    rfl
  let L := lift F false
  let R := lift G true
  refine ⟨_,U,BatteryIso.of_two (U.ranked_batteryRich _) (m false) (m true)
    (of_patch (F := lift F false) (G := lift G true)
      (fun x => P.map (L x) (R x) (fun i => t i x))
      (fun x => P.map (R x) (L x) (fun i => u i x)) ?_)⟩
  intro x y f
  rw [eq,eq]
  rw [← P.map_seq,← P.map_seq,← P.map_seq,← P.map_seq]
  constructor
  · exact P.map_congr_ae _ _ ((hj ⟨x,y,f⟩).mono (fun i a => (h i f a).1))
  · exact P.map_congr_ae _ _ ((hj ⟨x,y,f⟩).mono (fun i a => (h i f a).2))

theorem compare [Swap.API] (seed : HasSeed A) (h : own F = own G) :
    StableIso F G := by
  classical
  let U := UFrame.omega
  suffices k : StableIso (F.seq (U.rankedDiag A)) (G.seq (U.rankedDiag A)) by
    obtain ⟨_,W,r,h⟩ := k.flatten
    refine ⟨_,W,?_⟩
    rw [← r.rankedDiag_seq A]
    exact h
  let H : Bool → AF C A := fun s => cond s G F
  have g : ∀ a b, own (H a) = own (H b) := by
    rintro (_|_) (_|_)
    exacts [rfl,h,h.symm,rfl]
  let V : UFrame (Finset (Arr C)) := ⟨Ultrafilter.of atTop⟩
  exact by_limit (V.prod U) Prod.fst
    (fun a => (V.prodFst U).eventually_iff.mpr
      (Ultrafilter.of_le atTop (eventually_finset_mem_atTop a)))
    (fun i => patch_exists U seed H g i.1)

end Compare

public theorem proveComparison [Swap.API] :
    ComparisonAPI where
  compare hs _ _ h := Compare.compare hs h

end OAI.NumberTheory.Langlands.Law

