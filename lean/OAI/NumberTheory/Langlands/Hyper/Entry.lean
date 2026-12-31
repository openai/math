module

public import OAI.NumberTheory.Langlands.Hyper.Family.Probes
public import OAI.NumberTheory.Langlands.Hyper.Extn.Obstruction

/-!
# Connecting classes in probe extensions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {L : Type} [AddCommGroup L] [Module k L]
  (T : Trial k C L) {J : GrothendieckTopology C}

/-- Lifted constant presheaf. -/
abbrev fixed (k : Type) [Field k] (C : Type 1) [SmallCategory C]
    (L : Type) [AddCommGroup L] [Module k L] :=
  Sys.const k C (ULift L)

def point : L →ₗ[k] (scalars k C).Hom (fixed k C L) where
  toFun x := Sys.Hom.mk (fun _ =>
    ULift.moduleEquiv.symm.toLinearMap.comp (ULift.moduleEquiv.toLinearMap.smulRight x))
    (fun _ _ => rfl)
  map_add' x y := Cycle.ext fun _ t => ULift.ext _ _ (smul_add t.down x y)
  map_smul' c x := Cycle.ext fun _ t => ULift.ext _ _ (smul_comm t.down c x)

@[simp] lemma point_app (x : L) (X : C) (t) :
    (point (k := k) x).app X t = ULift.up (t.down • x) := rfl

namespace Trial

def projection : T.M.Hom (fixed k C L) :=
  Sys.Hom.mk (fun X => ULift.moduleEquiv.symm.toLinearMap.comp (T.p X))
    (fun _ _ => congrArg ULift.up (T.natural ..).symm)

namespace Good

variable {T} (h : T.Good J)

def extn : Extn J T.A T.M (fixed k C L) where
  i := T.i
  p := T.projection
  inj := h.inj
  zero X x := congrArg ULift.up (T.zero X x)
  exact _ _ e := h.exact (congrArg ULift.down e)
  surj x := (h.surj _ x.down).mono (fun _ _ => Exists.imp fun _ => congrArg ULift.up)

variable [CharZero k]

/-- Connecting map for labels. -/
def boundary : L →ₗ[k] ExtOne J (scalars k C) T.A :=
  h.extn.boundary.comp point

lemma boundary_zero {W : Submodule k L} (s : T.Solve W) (w : W) :
    h.boundary w.val = 0 := by
  let v : (scalars k C).Hom T.M :=
    Sys.Hom.mk (fun X => ULift.moduleEquiv.toLinearMap.smulRight (s.y X w)) (by
      intro X Y u t
      change T.M.res u (t.down • _) = _
      rw [map_smul,s.natural]; rfl)
  refine h.extn.boundary_zero _ v fun X t => ?_
  change ULift.up (T.p X (t.down • s.y X w)) = _
  rw [map_smul,s.over]; rfl

end Good
end Trial

namespace Family

variable
  {Q F : Type} [AddCommGroup Q] [Module k Q] [AddCommGroup F] [Module k F]
  (P : Family k Q F L)

/-- Scalar probing pattern of degree i. -/
structure Slot (i : ℤ) where
  t : F →ₗ[k] k
  single : P.args.Single i t

variable [CharZero k] {P} {i : ℤ}

namespace Slot

variable (a : P.Slot i)


section

variable {X : C} {V : Type*} [AddCommGroup V] [Module k V]
  (q : V →ₗ[k] Q) (m : V →ₗ[k] T.M.obj X)
  (h : ∀ x f, P.b (q x) f = a.t f • T.p X (m x))

include h in
/-- Make rank-one packets using the slot. -/
def make : V →ₗ[k] P.packets T X :=
  P.build T q
    { toFun := fun x => a.t.smulRight (m x)
      map_add' := by intros; ext; simp [smul_add]
      map_smul' := fun c x => LinearMap.ext fun f => by
        change a.t f • m (c • x) = _
        rw [map_smul,smul_comm]; rfl }
    (fun x => Grade.Single.limited (i := i) (fun t f => by
      change a.t _ • m x = _
      rw [a.single,smul_eq_mul,mul_smul]; rfl))
    (fun x f => (map_smul (T.p X) (a.t f) (m x)).trans (h x f).symm)

@[simp] lemma label_make (x) : P.label T (a.make T q m h x) = q x := rfl

@[simp] lemma valF_make (x f) :
    P.valF T (a.make T q m h x) f = a.t f • m x := rfl

lemma homog_make {x} (hx : P.gr.Homog i (q x)) :
    (P.packetGr T X).Homog i (a.make T q m h x) :=
  (P.packet_homog T).mpr ⟨hx,fun t f => by
    rw [valF_make,valF_make,a.single,smul_eq_mul,mul_smul]⟩

end

def part (X) : T.A.obj X →ₗ[k] P.packets T X :=
  a.make T 0 (T.i.app X) (by simp [T.zero])

@[simp] lemma label_part (X x) : P.label T (a.part T X x) = 0 := rfl

lemma valF_part (X x f) : P.valF T (a.part T X x) f = a.t f • T.i.app X x := rfl

lemma homog_part (X x) : (P.packetGr T X).Homog i (a.part T X x) :=
  a.homog_make T _ _ _ (P.gr.homog_zero i)

lemma part_natural {X Y} (u : X ⟶ Y) (x) :
    P.res T u (a.part T Y x) = a.part T X (T.A.res u x) :=
  P.packets_ext T rfl fun _ => by rw [valF_res,valF_part,valF_part,map_smul,T.i.natural]

variable {B : Type} [Ring B] [Algebra k B] {b : Signed k B} (r : Attach b.dga P.gr)

/-- Placement of kernel coefficients among the generators. -/
def entry : Cycle (T.A.single 0) (P.ext T r).V.coeff i :=
  .mk (fun X => (Free.gen _ _).comp (a.part T X))
    (fun u x => ((P.ext T r).tower.res_gen u _).trans
      (congrArg (Free.gen _ _) (a.part_natural T u x)))
    (fun X t x => by
      rw [T.A.homog_single,zpow_zero,one_smul]
      exact ((Free.degree_gen _ _).pres (a.homog_part T X x)) t)
    (fun X x => by
      rw [T.A.d_single,LinearMap.zero_apply,map_zero]
      refine (((P.ext T r).tower.rel X).d_gen _).trans ?_
      change Free.base b (P.packetGr T X) (r.d 0) = 0
      rw [map_zero,map_zero])

lemma entry_app (X x) :
    (a.entry T r).app X x = Free.gen _ _ (a.part T X x) := rfl

variable {T} (g : T.Good J)

/-- Placed connecting class. -/
def mark : L →ₗ[k] RingH J (P.ext T r).V :=
  RingH.ofH.toLinearMap ∘ₗ H.post (a.entry T r) ∘ₗ (Submodule.subtype _) ∘ₗ g.boundary

lemma mark_apply (l) :
    a.mark r g l = RingH.ofH (H.post (a.entry T r) (g.boundary l).val) := rfl

lemma homog_mark (l) : (RingH.signed J _).Homog (i+1) (a.mark r g l) := by
  rw [add_comm]
  exact (H.degree_post _).homog (g.boundary l).prop

lemma mark_zero {W : Submodule k L} (s : T.Solve W) (w : W) :
    a.mark r g w.val = 0 := by
  rw [mark_apply,g.boundary_zero s]
  simp

variable {l : L} {q : Q} (h : ∀ f, P.b q f = a.t f • l)

include h in
def fiberPacket (X) : g.extn.fiber (point l) X →ₗ[k] P.packets T X :=
  a.make T
    ((ULift.moduleEquiv.toLinearMap.smulRight q).comp ((LinearMap.fst ..).comp
      (g.extn.fiber (point l) X).subtype))
    ((LinearMap.snd ..).comp (g.extn.fiber (point l) X).subtype)
    (fun x f => by
      have e : T.p X x.val.2 = x.val.1.down • l := congrArg ULift.down x.prop
      change P.b (x.val.1.down • q) f = _ • T.p X x.val.2
      rw [map_smul,LinearMap.smul_apply,h,e,smul_comm])

lemma fiberPacket_natural {X Y : C} (v : X ⟶ Y) (x) :
    P.res T v (a.fiberPacket g h Y x) =
      a.fiberPacket g h X (g.extn.fiberRes (point l) v x) :=
  P.packets_ext T rfl fun f => map_smul (T.M.res v) (a.t f) _

lemma fiberPacket_kernel (X x) :
    a.fiberPacket g h X (g.extn.fiberIn (point l) X x) = a.part T X x :=
  P.packets_ext T (zero_smul k q) fun _ => rfl

include h in
/-- The obstruction formula: a placed connecting class represented by a
rank-one packet label equals minus the differential of that label in the base. -/
theorem mark_eq (hq : P.gr.Homog i q) :
    a.mark r g l = - (P.ext T r).base.cls J (r.d q) := by
  rw [← map_neg]
  have hd : b.Homog (i+1) (-r.d q) := by
    rw [← neg_one_smul k (r.d q)]; exact (r.degree.homog hq).smul _
  obtain ⟨t,et,ht⟩ := (P.ext T r).base.rep J hd
  rw [← et,mark_apply,Trial.Good.boundary,LinearMap.comp_apply]
  suffices w : g.extn.Comparison (point l) (a.entry T r) t by rw [w.formula]
  refine ⟨fun X => (Free.gen _ _).comp (a.fiberPacket g h X), ?_, ?_, ?_, ?_⟩
  · intro X Y u x
    refine ((P.ext T r).tower.res_gen u _).trans ?_
    exact congrArg (Free.gen _ _) (a.fiberPacket_natural g h u x)
  · intro X x
    exact (Free.degree_gen _ _).pres (a.homog_make T _ _ _ (hq.smul x.val.1.down))
  · intro X x
    refine (((P.ext T r).tower.rel X).d_gen _).trans ?_
    rw [t.app_scalars,ht]
    dsimp only
    rw [map_neg,smul_neg,neg_neg, ← map_smul]
    change Free.base b (P.packetGr T X) (r.d (x.val.1.down • q)) = _
    rw [map_smul]; rfl
  · intro X x
    rw [LinearMap.comp_apply,fiberPacket_kernel]
    rfl

end Slot
end Family
end OAI.NumberTheory.Langlands.Hyper
