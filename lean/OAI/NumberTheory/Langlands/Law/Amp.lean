module

public import OAI.NumberTheory.Langlands.LawObservations
public import OAI.NumberTheory.Langlands.TensorBattery
public import OAI.NumberTheory.Langlands.ATBasic

/-!
# Amplification of diagrams

For definiteness, spectator on the right.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Law

open CategoryTheory.Langlands

open scoped Ac

variable {A B C : Ac.{0}} [Tensor A]

abbrev amp (F : AF C A) (W : A) := F.seq (tRight W)

variable (F : AF C A)

namespace amp

def braid (W : A) : AI (amp F W) (F.seq (tLeft W)) :=
  ⟨fun _ => tBraid .., fun _ => tBraid_nat ..⟩

def change {W V : A} (e : IsoA W V) : AI (amp F W) (amp F V) :=
  ⟨fun _ => (tLeft _).iso e, fun _ => (wr_seq_wl ..).trans (wl_seq_wr ..).symm⟩

def unit : AI (amp F (tUnit A)) F :=
  ⟨fun _ => tRUnit _, fun _ => tRUnit_nat _⟩

def assoc (W V : A) : AI (amp (amp F W) V) (amp F (W ⊗ₒ V)) :=
  ⟨fun _ => tAssoc .., fun f => by
    have h := tAssoc_nat (F.map f) (aid W) (aid V)
    rw [tMap_aid] at h
    exact h⟩

def post [Tensor B] (W : A) (j : TFun A B) :
    AI (amp (F.seq j.toAF) (j W)) ((amp F W).seq j.toAF) :=
  ⟨fun X => j.mul (F X) W, fun f => by
    have h := j.mul_nat (F.map f) (aid W)
    rw [j.map_aid] at h
    exact h⟩

end amp

def AmpIso (F G : AF C A) (W : A) : Prop := Nonempty (AI (amp F W) (amp G W))

variable {F} {G : AF C A} {W V : A}

theorem AmpIso.of_ai (e : AI F G) : AmpIso F G W := ⟨e.post _⟩

theorem AmpIso.symm (h : AmpIso F G W) : AmpIso G F W :=
  Nonempty.map AI.symm h

theorem AmpIso.trans {H} (h : AmpIso F G W) (k : AmpIso G H W) : AmpIso F H W :=
  let ⟨e⟩ := h
  let ⟨d⟩ := k
  ⟨e.trans d⟩

theorem AmpIso.fits (h : AmpIso F G W) (f : FitsIn W V) : AmpIso F G V :=
  let ⟨e⟩ := h
  let ⟨X,⟨d⟩⟩ := f
  let i (F) := (amp.assoc F W X).trans (amp.change F d)
  ⟨(i F).symm.trans ((e.post _).trans (i G))⟩

theorem AmpIso.post [Tensor B] (h : AmpIso F G W) (j : TFun A B) :
    AmpIso (F.seq j.toAF) (G.seq j.toAF) (j W) :=
  let ⟨e⟩ := h
  ⟨(amp.post F W j).trans ((e.post j.toAF).trans (amp.post G W j).symm)⟩

variable [Abel A] [Measured A]

def BatteryIso (F G : AF C A) : Prop := ∃ W, len A W = 1 ∧ AmpIso F G W

variable [TensorMeasured A]

theorem BatteryIso.of_ai (e : AI F G) : BatteryIso F G :=
  ⟨_, len_tUnit A, AmpIso.of_ai e⟩

omit [TensorMeasured A] in
theorem BatteryIso.symm (h : BatteryIso F G) : BatteryIso G F :=
  let ⟨_,w,e⟩ := h
  ⟨_,w,e.symm⟩

theorem BatteryIso.trans {H} (h : BatteryIso F G) (k : BatteryIso G H) :
    BatteryIso F H :=
  let ⟨W,w,e⟩ := h
  let ⟨V,v,d⟩ := k
  ⟨W ⊗ₒ V, by rw [len_tObj,w,v,mul_one], (e.fits (.left ..)).trans (d.fits (.right ..))⟩

omit [TensorMeasured A] in
theorem BatteryIso.post [Tensor B] [Abel B] [Measured B]
    (h : BatteryIso F G) (j : TFun A B) (hj : j.toAF.Scales 1) :
    BatteryIso (F.seq j.toAF) (G.seq j.toAF) :=
  let ⟨W,w,e⟩ := h
  ⟨_, (hj.len_eq W).trans w,e.post j⟩

theorem observe_amp (F : AF C A) (j : AF B A) (W : A) (t) :
    observe (amp F W) j t = len A W * observe F j t := by
  let H := (tensorBi A).pre F j
  let e : BiAI ((tensorBi A).pre (F.seq (tLeft W)) j) (H.post (tLeft W)) :=
    ⟨fun _ _ => tAssoc .., fun _ _ => tAssoc_nat ..⟩
  rw [observe_iso (amp.braid ..) (.refl _), observe, observeBi_iso e]
  exact observeBi_post _ (tLeft_scales W) t

theorem observe_battery (F : AF C A) (j : AF B A) (w : len A W = 1) :
    observe (amp F W) j = observe F j :=
  funext fun _ => by rw [observe_amp,w,one_mul]

theorem BatteryIso.observe_eq (h : BatteryIso F G) (j : AF B A) :
    observe F j = observe G j := by
  obtain ⟨W,w,⟨e⟩⟩ := h
  rw [← observe_battery F j w, observe_iso e (.refl _), observe_battery _ _ w]

end OAI.NumberTheory.Langlands.Law
