module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Detection.API
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointCore
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveShadow
public import OAI.NumberTheory.Langlands.FundamentalCurve.HavePricing
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveHeat.HeatAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap.HaveApart
public import OAI.NumberTheory.Langlands.ResolutionResolution
import OAI.NumberTheory.Langlands.HeckeLFunctions.Detection.Loss
import OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.UnaryInfra
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.LevelPrice
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.MeterRun
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.FundamentalCurve.WireBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic

/-!
# Single-leg detector
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Detection

open FundamentalCurve Shadow Pairing Overlap Forms ArithmeticIntersections Arith
open scoped Ac

section

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
  {W : Wires A k} [W.Laws] {P : Pool W.Live} {d : Model k P}
  {F : W.Frame d} {s : Scores A d.R} [s.Play d]

lemma admits (h : F.Good s) (w : P.Word) {x : d.Rˣ}
    (m : x.val ∈ d.onWord w.rows) (a : s.Strict x) (b : s.Strict (x⁻¹).val) :
    ∃ e : IsoA w.obj w.obj, Admits W.score.Strict e ∧ F.put w e.hom = x := by
  obtain ⟨f,hf⟩ := h.exists_put w m
  obtain ⟨g,hg⟩ := h.exists_put w (s.inv_mem m)
  let e : IsoA w.obj w.obj :=
    ⟨f, g, by apply h.inj w; rw [h.seq,hg,hf,h.aid]; exact x.inv_val,
     by apply h.inj w; rw [h.seq,hf,hg,h.aid]; exact x.val_inv⟩
  rw [← hf] at a
  rw [← hg] at b
  exact ⟨e, ⟨(h.pres w).strict_iff.mp a, (h.pres w).strict_iff.mp b,
    fun p => p.seq p, fun p => p.rat⟩, hf⟩

lemma apart [HaveApart] {R : Arith} (h : F.Good s) (r : Rider W R)
    (reads : r.Reads) (tens : r.Tensorial)
    (foreign : ∀ {X Y} (f : Mor X X) (g : Mor Y Y),
      W.score.Strict f → W.score.Strict g → r.Foreign f g)
    {I J} {x y : d.Rˣ} (hd : Disjoint I J)
    (mx : x.val ∈ d.onWord I) (my : y.val ∈ d.onWord J)
    (ax : s.Strict x) (bx : s.Strict (x⁻¹).val)
    (ay : s.Strict y) (by' : s.Strict (y⁻¹).val) :
    F.Apart s x y := by
  obtain ⟨w,rfl⟩ := P.exists_word I
  obtain ⟨v,rfl⟩ := P.exists_word J
  obtain ⟨f,a,e⟩ := admits h w mx ax bx
  obtain ⟨g,b,k⟩ := admits h v my ay by'
  exact HaveApart.apart h r reads tens w v hd a b foreign e k

end

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K] (L : T.Level)

section

abbrev rider : Rider L.wires B.R := ⟨L.engine.gen, L.engine.form⟩

abbrev frame (X : B.R.NG) : Arith.Frame (B.R.ng X) :=
  ⟨_, (B.R.ofNG X).iso, (B.R.ofNG X).isBundle⟩

theorem tensorial [L.Running] : (rider L).Tensorial := by
  intro X Y
  refine ⟨IsoA.refl _, ?_, fun f g => ?_⟩
  · exact (Form.reframe_refl _).trans (Tower.Level.Running.form_tensor (L := L) X Y)
  · exact (Mor.seq_aid (L.engine.gen.map f ⊗ₐ L.engine.gen.map g)).trans (Mor.aid_seq _).symm

theorem foreign [HavePointCore] [L.CoreScores] {X Y : B.R.NG}
    (f : Mor X X) (g : Mor Y Y) (hf : L.wires.score.Strict f) (hg : L.wires.score.Strict g) :
    (rider L).Foreign f g :=
  ⟨frame X, frame Y, rfl, rfl, loss L hf hg⟩

end

variable [HaveLevelScores] [HaveExtraScores] [HaveSupply] [HaveCompression]
  [HaveManyScalars] [HavePricing] [HaveHeat] [HaveApart] [HavePointCore]
  [ResolutionAPI false] [Axes.Criterion]

public theorem single : Single where
  one L := by
    rename_i B _ _ T _ _ _ _
    intro H m a
    have : L.Running := L.running
    let : Scores.Play (W := L.wires.Live) B.model L.score :=
      (Tower.Level.CoreScores.play (L := L))
    have h : L.frame.Heats L.score := HaveHeat.heats L.frame_good L.engine_valid L.priced
    refine Axes.has_one L.wires (Equiv.refl _) L.frame a
      (inferInstance : L.score.MeanBound) (inferInstance : L.score.Sylvester)
      inferInstance L.frame_good L.stable L.kerSplit h ?_
    intro I J x y
    apply apart L.frame_good (rider L) (fun p => L.engine_valid.pole p)
      (tensorial L) (foreign L)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Detection
