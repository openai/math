module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.TensorEstimate
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Cell

/-!
# Cell tensoring
-/

@[expose] public noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ShiftedLattice
variable {ι : Type} {W : Env ι} {d e : Bulk ι} {X Y Z : Frame ι}

namespace Rep

variable {R S : Reg ι}

lemma Small.prodR {p : Rep W R.bulk R} {q : Rep W S.bulk S}
    (h : p.Small) (k : q.Small) : (p.prodR q).Small :=
  (h.prod k).rescale _

lemma Small.accurate [HasInterchange] {p : Rep W d X} {q : Rep W e Y}
    (h : p.Small) (k : q.Small) : p.Accurate q := by
  obtain ⟨_,_,ha,hm,h⟩ := h
  obtain ⟨_,_,hb,hn,k⟩ := k
  exact accurate_small p q ha hm h hb hn k

variable [Sound] [HasInterchange]

lemma Small.prod_push {p : Rep W d X} {q : Rep W e Y}
    (h : p.Small) (k : q.Small) (hy : DimFits W e Y)
    (Z : Frame ι) (M : Mats Z X) (hm : ∀ i, Surj (M i)) :
    ((p.push Z M hm).prod q).lat =
    (p.prod q).lat.push (Z.prod Y) (fun i => M i ⊗ₖ 1)
      (fun i => (hm i).kron Surj.one) := by
  obtain ⟨N,hn,r⟩ := split_surj M hm
  have s := h.pull Z N hn
  exact prod_push_aux p q hy Z M hm N hn r (h.accurate k) (s.accurate k)
    ((h.guardAlong s M).accurate k) ((h.merge s M).accurate k)

variable {p p' : Rep W R.bulk R} {q q' : Rep W S.bulk S}

omit [HasInterchange] in
lemma prodR_origin (W : Env ι) (R S : Reg ι) :
    ((origin W R).prodR (origin W S)).lat = Presentation.origin W (R.prod S) :=
  eq_track (fun _ => PP.track_wires 0)

open Set MeasureTheory in
lemma thin_prodR (a : p'.Accurate q') (h : Thin p.lat p'.lat) (k : Thin q.lat q'.lat) :
    Thin (p.prodR q).lat (p'.prodR q').lat := by
  obtain ⟨f, hf, bf⟩ := h
  obtain ⟨g, hg, bg⟩ := k
  refine ⟨fun s => f (1/2*s) + g (1/2*s), ?_, ?_⟩
  · have sc (f : ℝ → ℝ) (h : IntegrableOn f (Ioi 0)) :
        IntegrableOn (fun s => f (1/2*s)) (Ioi 0) :=
      (integrableOn_Ioi_comp_mul_left_iff f 0 (by norm_num)).mpr (by rwa [mul_zero])
    exact (sc f hf).add (sc g hg)
  · intro s hs
    have h := call_prodR_le p q a (1/2*s) (1/2*s)
    rw [show 1/2*s + 1/2*s = s by ring] at h
    rw [map_add]
    exact h.trans (add_le_add (bf _ (by positivity)) (bg _ (by positivity)))

lemma same_prodR (a : p.Accurate q) (b : p'.Accurate q')
    (h : Same p.lat p'.lat) (k : Same q.lat q'.lat) :
    Same (p.prodR q).lat (p'.prodR q').lat :=
  ⟨thin_prodR b h.1 k.1,thin_prodR a h.2 k.2⟩

end Rep

variable [Sound] [HasInterchange] {R S T : ThermalReg W.thermalScale}

namespace Cell

variable {x x' : Cell W R} {y : Cell W S}

lemma tensor_exists (x : Cell W R) (y : Cell W S) :
    ∃ z : Cell W (R.prod S), ∀ {p : Rep W R.bulk R} {q : Rep W S.bulk S},
      p.Accurate q → p.lat = x.val → q.lat = y.val → z.val = (p.prodR q).lat := by
  obtain ⟨p,hp,ex⟩ := x.small
  obtain ⟨q,hq,ey⟩ := y.small
  have a := hp.accurate hq
  refine ⟨⟨⟨(p.prodR q).lat,?_⟩, (hp.prodR hq).lat⟩,
    fun {_ _} b h k => Rep.prodR_congr a b (ex.trans h.symm) (ey.trans k.symm)⟩
  rw [← Rep.prodR_origin]
  apply Rep.same_prodR ((Rep.small_origin ..).accurate (Rep.small_origin ..)) a
  · rw [ex]; exact x.same
  · rw [ey]; exact y.same

/-- Tensor cells. -/
def tensor (x : Cell W R) (y : Cell W S) : Cell W (R.prod S) :=
  (tensor_exists x y).choose

lemma tensor_val_accurate {p : Rep W R.bulk R} {q : Rep W S.bulk S}
    (a : p.Accurate q) (ex : p.lat = x.val) (ey : q.lat = y.val) :
    (x.tensor y).val = (p.prodR q).lat :=
  (tensor_exists x y).choose_spec a ex ey

lemma tensor_val {p : Rep W R.bulk R} {q : Rep W S.bulk S}
    (hp : p.Small) (hq : q.Small) (ex : p.lat = x.val) (ey : q.lat = y.val) :
    (x.tensor y).val = (p.prodR q).lat :=
  tensor_val_accurate (hp.accurate hq) ex ey

lemma cellO_tensor_cellO (W : Env ι) (R S : ThermalReg W.thermalScale) :
    (cellO W R).tensor (cellO W S) = cellO W (R.prod S) := by
  apply ext
  rw [tensor_val (Rep.small_origin ..) (Rep.small_origin ..) rfl rfl]
  exact Rep.prodR_origin ..

variable (x x' y)

lemma vol_tensor : vol (x.tensor y) = vol x + vol y := by
  obtain ⟨p,hp,ex⟩ := x.small
  obtain ⟨q,hq,ey⟩ := y.small
  rw [← liftH_inj (H := RealGerm W.U), map_add, liftH_vol, liftH_vol, liftH_vol,
    tensor_val hp hq ex ey, (hp.accurate hq).vol_prodR, ex, ey]

lemma shift_tensor (s : ℝ) :
    (shift x s).tensor y = shift (x.tensor y) s := by
  obtain ⟨p,hp,ex⟩ := x.small
  obtain ⟨q,hq,ey⟩ := y.small
  apply ext
  rw [val_shift, tensor_val hp hq ex ey, tensor_val (hp.shift s) hq _ ey]
  · exact Rep.prodR_shift ..
  · rw [Rep.shift_lat, ex, val_shift]

lemma inf_tensor :
    (x ⊓ x').tensor y = x.tensor y ⊓ x'.tensor y := by
  obtain ⟨p,hp,ex⟩ := x.small
  obtain ⟨p',hp',ex'⟩ := x'.small
  obtain ⟨q,hq,ey⟩ := y.small
  apply ext
  rw [val_inf, tensor_val hp hq ex ey, tensor_val hp' hq ex' ey,
    tensor_val (hp.guardAlong hp' 1) hq _ ey]
  · exact Rep.prodR_inf ..
  · rw [Rep.guardAlong_lat, ex, ex', Lat.guardAlong_one, val_inf]

lemma sup_tensor :
    (x ⊔ x').tensor y = x.tensor y ⊔ x'.tensor y := by
  obtain ⟨p,hp,ex⟩ := x.small
  obtain ⟨p',hp',ex'⟩ := x'.small
  obtain ⟨q,hq,ey⟩ := y.small
  apply ext
  rw [val_sup, tensor_val hp hq ex ey, tensor_val hp' hq ex' ey,
    tensor_val (hp.merge hp' 1) hq _ ey]
  · exact Rep.prodR_sup p p' q (hp.accurate hq) (hp'.accurate hq)
      ((hp.guardAlong hp' 1).accurate hq) ((hp.merge hp' 1).accurate hq)
  · rw [Rep.merge_lat, ex, ex', Lat.merge_one, val_sup]
