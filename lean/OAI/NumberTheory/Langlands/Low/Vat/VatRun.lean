module

public import OAI.NumberTheory.Langlands.Low.Vat.VatOps
public import OAI.NumberTheory.Langlands.InnerSlide
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.GraphSquare

/-! Assembling the through dynamics. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Low.Vat

open CategoryTheory.Langlands

open scoped Ac
noncomputable section

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C] [TauDepth C] [LocalCore C]
    [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    {F : TFun N (FB C)} {S : Store.{0}} {B : ChartBook S}
    {K : PackOn B N} (M : Vat F K) {c d : ℝ} {X Y : N}

lemma ext_coeff {f g : M.W.Mat X Y} (h : ∀ d : ℝ, 0 < d → M.W.coeff f d = M.W.coeff g d) :
    f = g :=
  M.W.coeff_ext_cofinal fun d =>
    ⟨_, le_max_left d 1,h _ (lt_of_lt_of_le zero_lt_one (le_max_right d _))⟩

def key (i) (f : Mor (K.bat i ⊗ₒ X) (K.bat i ⊗ₒ Y)) : M.W.Mat X Y :=
  M.closeMat i (F.map f)

lemma coeff_key (hd : 0 < d) (i) (f : Mor (K.bat i ⊗ₒ X) (K.bat i ⊗ₒ Y)) :
    M.W.coeff (M.key i f) d = (M.amp hd).tick i f :=
  M.coeff_closeMat hd i _

def keyIso (i) (e : IsoA (K.bat i ⊗ₒ X) (K.bat i ⊗ₒ Y)) :
    IsoA (M.W.wire X) (M.W.wire Y) where
  hom := M.key i e.hom
  inv := M.key i e.inv
  hom_inv := M.ext_coeff fun d hd => by
    rw [M.W.coeff_seq,M.W.coeff_aid,M.coeff_key hd,M.coeff_key hd]
    exact ((M.amp hd).tickIso i e).hom_inv
  inv_hom := M.ext_coeff fun d hd => by
    rw [M.W.coeff_seq,M.W.coeff_aid,M.coeff_key hd,M.coeff_key hd]
    exact ((M.amp hd).tickIso i e).inv_hom

lemma coeff_wr (hd : 0 < d) (f : M.W.Mat X Y) (Z) :
    M.W.coeff (M.ticks.active.wr f Z) d =
      (M.tap hd).ten.active.wr (M.W.coeff f d) Z := by
  rw [M.ticks.coeff_wr]
  change (M.ops d).1.wr _ _ = _
  rw [M.ops_eq hd]

lemma coeff_wl (hd : 0 < d) (f : M.W.Mat X Y) (Z) :
    M.W.coeff (M.ticks.active.wl Z f) d =
      (M.tap hd).ten.active.wl Z (M.W.coeff f d) := by
  rw [M.ticks.coeff_wl]
  change (M.ops d).1.wl _ _ = _
  rw [M.ops_eq hd]

lemma coeff_move (hd : 0 < d) (f : M.W.Mat X Y) (m) :
    M.W.coeff (M.ticks.move m f) d =
      (M.ctrl hd).stored.move m (M.W.coeff f d) := by
  rw [M.ticks.coeff_move]
  change (M.ops d).2.move _ _ = _
  rw [M.ops_eq hd]

lemma inner : M.ticks.Inner := by
  intro r t m h
  obtain ⟨i,rfl⟩ := B.exists_loc t
  have g : B.Sends m i i := h.tiny_perm t
  refine ⟨M.keyIso i ((tRight (tUnit N)).iso (K.ren g)), ?_, ?_⟩
  · intro j k e
    refine M.ext_coeff fun d hd => ?_
    rw [M.coeff_move hd, M.coeff_move hd]
    dsimp only [keyIso]
    rw [M.coeff_key hd]
    have hs := ((M.full hd).controller_dances (quiet F hd)).tick_support
      (i := i) ((K.ren g).hom ▷ₐ tUnit N)
    exact ((M.ctrl hd).supports_graph_iff ..).mp hs e
  · intro X Y f
    refine M.ext_coeff fun d hd => ?_
    dsimp only [keyIso]
    rw [M.W.coeff_seq, M.W.coeff_seq, M.coeff_wr hd, M.coeff_wl hd, M.coeff_wl hd,
      M.coeff_wr hd, M.coeff_key hd, M.coeff_move hd]
    let u := (M.amp hd).tick i ((K.ren g).hom ▷ₐ tUnit N)
    let G := (tRight (tUnit N)).seq (M.W.eval d)
    let T := (M.tap hd).ten
    let a : AT G G := ⟨fun _ => T.active.wl _ u, fun f => (T.active.wl_natural f u).symm⟩
    refine ((a.graphSb_inc (X := X) (Y := Y) ..).mp ?_).symm
    unfold G
    rw [← TensorPP.cyl_graph, ← TensorPP.cyl_graph, ← (M.ctrl hd).move_graph]
    rw [ctrl, (M.full hd).controller_run]
    exact le_of_eq ((M.full hd).slide_inner_cyl h g _)

def run [DirectedStore S] : M.W.Running S :=
  M.ticks.mkRunning M.inner

end
end OAI.NumberTheory.Langlands.Low.Vat
