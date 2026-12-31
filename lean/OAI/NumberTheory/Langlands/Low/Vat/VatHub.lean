module

public import OAI.NumberTheory.Langlands.Low.Vat.VatRun
public import OAI.NumberTheory.Langlands.Cloud.ThroughCloud
import OAI.NumberTheory.Langlands.AF.AFGraph
import OAI.NumberTheory.Langlands.WireSys.Amplifier.AmpLever

/-!
The hub embeds each passive port into the intrinsic vat tap. Also:
handles and scalar centrality.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Low.Vat

open CategoryTheory.Langlands

open scoped Ac
noncomputable section

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C] [TauDepth C] [LocalCore C]
    [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    {F : TFun N (FB C)} {S : Store.{0}} {B : ChartBook S}
    {K : PackOn B N} (M : Vat F K) {c d : ℝ} {X Y : N}

variable (hd : 0 < d)

abbrev dance :=
  (M.full hd).controller_dances (quiet F hd)

abbrev hub : (port F hd).Emb (M.tap hd) :=
  (M.amp hd).base

lemma close_lcyl (i) (p : Sb (win d (F X))) :
    M.close hd i (lcyl F hd _ p) = (M.hub hd).sb p :=
  (M.amp hd).close_lcyl i p

lemma free (p : Sb (win d (F X))) :
    (M.ctrl hd).Supports ⊥ ((M.hub hd).sb p) := by
  rw [← M.close_lcyl hd B.empty]
  have h : (M.ctrl hd).Supports ((Store.Hom.id S).region (B.loc B.empty)) _ :=
    (M.dance hd).support B.empty (lcyl F hd (K.bat B.empty) p)
  rw [B.loc_empty] at h
  exact h

lemma tau_hub (s : ℝ) (X : N) :
    (M.hub hd).map (tau s ((eval F d) X)) = tau s (M.W.eval d X) := by
  apply (M.W.eval d).graphSb_inj.mp
  rw [← (M.hub hd).graph, ← M.close_lcyl hd B.empty]
  change M.close hd _ (lcyl F hd _ (tg F (AF.id _) d s X)) = _
  rw [lcyl_tg]
  exact M.close_tg hd _ _ _

lemma tau_wr (s : ℝ) (X Y : N) :
    (M.tap hd).active.wr (tau s (M.W.eval d X)) Y = tau s (M.W.eval d (X ⊗ₒ Y)) := by
  rw [← M.tau_hub hd s X, ← (M.hub hd).map_wr, wr_tau, tau_hub]

lemma tau_move (s : ℝ) (X : N) (m : S.Move) :
    (M.ctrl hd).stored.move m (tau s (M.W.eval d X)) = tau s (M.W.eval d X) := by
  rw [← M.tau_hub hd]
  have h := M.free hd ((eval F d).graphSb (X := X) (Y := X) (tau s _))
  rw [(M.hub hd).graph, (M.ctrl hd).supports_graph_iff] at h
  exact (h (show S.Agree ⊥ m 1 by simp [Store.Agree])).trans ((M.ctrl hd).stored.move_one _)

variable [DirectedStore S]

lemma hasHandles : M.run.HasHandles := by
  intro r hr
  obtain ⟨i, rfl⟩ := B.exists_loc hr
  have L d (hd : 0 < d) := (M.amp hd).lever_handle (M.full hd) (M.ctrl hd) (M.dance hd) i
  let f : M.W.Mat (K.bat i) (K.bat i) := M.key i (tBraid ..).hom
  have e d (hd : 0 < d) : M.W.coeff f d = (M.amp hd).lever i := M.coeff_key hd ..
  have h : rank F (K.bat i) = 1 := by
    rw [← port_rank F zero_lt_one, ← Porthole.mass_eq]
    exact (M.amp zero_lt_one).small i
  refine ⟨_, h, f, ?_, ?_, ?_⟩
  · intro m n a
    change M.ticks.move m _ = M.ticks.move n _
    refine M.ext_coeff fun d hd => ?_
    rw [M.coeff_move hd,M.coeff_move hd,e d hd]
    exact (L d hd).supports a
  · refine M.ext_coeff fun d hd => ?_
    rw [M.W.coeff_seq,M.W.coeff_aid,e d hd]
    exact (L d hd).invol
  · intro X Y g m n a
    let A := M.ticks.active
    change M.ticks.move m (A.wl X f ≫ₐ A.wr g _ ≫ₐ A.wl Y f) =
      M.ticks.move n (A.wl X f ≫ₐ A.wr g _ ≫ₐ A.wl Y f)
    unfold A
    refine M.ext_coeff fun d hd => ?_
    rw [M.coeff_move hd,M.coeff_move hd,M.W.coeff_seq,M.W.coeff_seq,M.coeff_wl hd,
      M.coeff_wr hd,M.coeff_wl hd,e d hd]
    exact (L d hd).release _ a

@[instance_reducible] def cloud : Cloud where
  N := N
  C := M.D
  W := M.W
  S := S
  R := M.run
  handles := M.hasHandles

instance : M.cloud.Central where
  toTau := inferInstanceAs (Tau M.D)
  tau_range' s X := tau_range s (C := M.D) X
  tau_ker' s X := tau_ker s (C := M.D) X
  wr' d s X Y := by
    change (M.ops d).1.wr _ _ = _
    rcases le_or_gt d 0 with h|h
    · exact ((M.zero h _).eq_to _).trans ((M.zero h _).eq_to _).symm
    rw [M.ops_eq h]
    exact M.tau_wr h s X Y
  move' d s m X := by
    change (M.ops d).2.move m _ = _
    rcases le_or_gt d 0 with h|h
    · exact ((M.zero h _).eq_to _).trans ((M.zero h _).eq_to _).symm
    rw [M.ops_eq h]
    exact M.tau_move h s X m

end
end OAI.NumberTheory.Langlands.Low.Vat
