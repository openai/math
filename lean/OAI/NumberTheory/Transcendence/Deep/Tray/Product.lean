module

public import OAI.NumberTheory.Transcendence.Deep.Tray.Induce
public import OAI.NumberTheory.Transcendence.Deep.Tray.Residue
public import OAI.NumberTheory.Transcendence.Deep.CDGASh.Raw
import Mathlib.Algebra.Group.Pi.Units

/-!
# Products of PD trays

`Tray.family` uses `CDGA.family`. Product on all the sets: total,
degree zero, PD ideal, logs, residue ring and monoid. Also product
of frames `Tray.Frame.family`.

For the universal tray construction.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence

open Function

variable {ι : Type*}

namespace CDGA
variable (A : ι → CDGA)

/-- Degree zero commutes with products. -/
def familyDeg0 : (∀ i, (A i).deg0) ≃+* (family A).deg0 where
  toFun x := ⟨fun i => x i, fun i => (x i).property⟩
  invFun y i := (familyEval A i).f0 y
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp] lemma familyEval_familyDeg0 (x : ∀ i, (A i).deg0) (i) :
    (familyEval A i).f0 (familyDeg0 A x) = x i := rfl

lemma familyDeg0_apply (x : ∀ i, (A i).deg0) (i) :
    (familyDeg0 A x : family A) i = x i := rfl

lemma familyDeg0_symm (x : (family A).deg0) (i) :
    (familyDeg0 A).symm x i = (familyEval A i).f0 x := rfl

lemma familyDeg0_ext {x y : (family A).deg0}
    (h : ∀ i, (familyEval A i).f0 x = (familyEval A i).f0 y) : x = y :=
  (familyDeg0 A).symm.injective (funext h)

lemma familyDeg0_unit {x : (family A).deg0} :
    IsUnit x ↔ ∀ i, IsUnit ((familyEval A i).f0 x) := by
  rw [← isUnit_map_iff (familyDeg0 A).symm, Pi.isUnit_iff]
  rfl

end CDGA

namespace Tray
namespace Frame
variable (T : ι → Frame)

lemma familyJoint :
    Joint T (CDGA.familyEval (fun i => (T i).toCDGA)) where
  inj := fun h => funext h
  shadow x := by
    choose a ha using fun i => (T i).shadow (x i)
    exact ⟨CDGA.familyDeg0 _ a, ha⟩
  dp n x _ := ⟨CDGA.familyDeg0 _ (fun i => (T i).pd n ((CDGA.familyEval _ i).f0 x)),
    fun _ => rfl⟩

/-- Product frame. -/
abbrev family : Frame := (familyJoint T).frame

abbrev familyEval (i) : (family T).Hom (T i) :=
  (familyJoint T).hom i

abbrev familyDeg0 : (∀ i, (T i).deg0) ≃+* (family T).deg0 :=
  CDGA.familyDeg0 _

lemma family_mem_F {n x} :
    x ∈ (family T).F n ↔ ∀ i, x i ∈ (T i).F n := Iff.rfl

lemma family_mem_J {x} :
    x ∈ (family T).J ↔ ∀ i, (familyEval T i).f0 x ∈ (T i).J := Iff.rfl

lemma familyDeg0_mem_J {x} :
    familyDeg0 T x ∈ (family T).J ↔ ∀ i, x i ∈ (T i).J := Iff.rfl

lemma family_at {L} (h : ∀ i, (T i).At L) : (family T).At L :=
  (familyJoint T).atLevel h

lemma family_unitOK (h : ∀ i, (T i).UnitOK) : (family T).UnitOK :=
  fun _ hx => (CDGA.familyDeg0_unit _).mpr fun i => h i ((family_mem_J T).mp hx i)

/-- PD ideal commutes with products. -/
def familyJ : (∀ i, (T i).J) ≃+ (family T).J where
  toFun x := ⟨familyDeg0 T (fun i => x i), fun i => (x i).property⟩
  invFun y i := (familyEval T i).j y
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

lemma familyJ_apply (x) (i) : (familyEval T i).j (familyJ T x) = x i := rfl

lemma familyJ_symm (x) (i) : (familyJ T).symm x i = (familyEval T i).j x := rfl

variable {T} {B : Frame}

abbrev toFamily (φ : ∀ i, B.Hom (T i)) : B.Hom (family T) :=
  (familyJoint T).lift (CDGA.toFamily fun i => (φ i).toCDGA) φ (fun _ => rfl)

lemma familyEval_toFamily (φ : ∀ i, B.Hom (T i)) (i) :
    (familyEval T i).comp (toFamily φ) = φ i := rfl

lemma family_hom_ext {φ ψ : B.Hom (family T)}
    (h : ∀ i, (familyEval T i).comp φ = (familyEval T i).comp ψ) : φ = ψ :=
  Hom.ext fun x => funext fun i => Hom.congr_f (h i) x

end Frame
section

variable (T : ι → Tray)

abbrev familyFrame : Frame := Frame.family fun i => (T i).toFrame

abbrev familyDeg0 : (∀ i, (T i).deg0) ≃+* (familyFrame T).deg0 :=
  CDGA.familyDeg0 _

abbrev familyFrameEval (i) : (familyFrame T).Hom (T i) :=
  Frame.familyEval (fun j => (T j).toFrame) i

@[implicit_reducible]
def familyLog : Prelog (familyFrame T).deg0 where
  M := ∀ i, (T i).log.M
  α := (familyDeg0 T).toRingHom.toMonoidHom.comp
    (MonoidHom.pi fun i => (T i).log.α.comp (Pi.evalMonoidHom _ i))

lemma family_isLog : (familyLog T).IsLog := by
  intro u
  let v i := Units.map (familyFrameEval T i).f0.toMonoidHom u
  exact ⟨fun i => (T i).isLog.unit (v i),
    CDGA.familyDeg0_ext _ fun i => (T i).isLog.α_unit (v i),
    fun m hm => funext fun i => (T i).isLog.eq_unit
      (congrArg (familyFrameEval T i).f0 hm)⟩

def familyDlog (m : (familyLog T).M) : familyFrame T :=
  fun i => (T i).dlog (m i)

/-- Product tray. -/
abbrev family : Tray where
  toFrame := familyFrame T
  unitOK := Frame.family_unitOK _ fun i => (T i).unitOK
  log := familyLog T
  isLog := family_isLog T
  cancel := by unfold familyLog; dsimp; infer_instance
  dlog := familyDlog T
  dlog_mem _ i := (T i).dlog_mem _
  d_dlog _ := funext fun i => (T i).d_dlog _
  dlog_mul _ _ := funext fun i => (T i).dlog_mul _ _
  d_α _ := funext fun i => (T i).d_α _

lemma family_at {L} (h : ∀ i, (T i).At L) : (family T).At L :=
  Frame.family_at _ h

/-- Evaluation. -/
def familyEval (i) : (family T).Hom (T i) where
  toFrame := familyFrameEval T i
  log := ⟨Pi.evalMonoidHom _ i, fun _ => rfl⟩
  map_dlog _ := rfl

lemma familyEval_f (x) (i) : (familyEval T i).f x = x i := rfl

lemma familyEval_f0 (x) (i) : (familyEval T i).f0 (familyDeg0 T x) = x i := rfl

lemma familyEval_map (m) (i) : (familyEval T i).map m = m i := rfl

variable {T} {B : Tray}

/-- Universal property. -/
def toFamily (φ : ∀ i, B.Hom (T i)) : B.Hom (family T) where
  toFrame := Frame.toFamily fun i => (φ i).toFrame
  log := ⟨MonoidHom.pi fun i => (φ i).map,
    fun _ => CDGA.familyDeg0_ext _ fun i => (φ i).comm _⟩
  map_dlog _ := funext fun i => (φ i).map_dlog _

@[simp] lemma familyEval_toFamily (φ : ∀ i, B.Hom (T i)) (i) :
    (familyEval T i).comp (toFamily φ) = φ i := rfl

lemma family_hom_ext {φ ψ : B.Hom (family T)}
    (h : ∀ i, (familyEval T i).comp φ = (familyEval T i).comp ψ) : φ = ψ :=
  Hom.ext (fun x => funext fun i => Hom.congr_f (h i) x)
    (fun m => funext fun i => Hom.congr_map (h i) m)

lemma toFamily_f (φ : ∀ i, B.Hom (T i)) (x) (i) :
    (toFamily φ).f x i = (φ i).f x := rfl

lemma toFamily_f0 (φ : ∀ i, B.Hom (T i)) (x) :
    (toFamily φ).f0 x = familyDeg0 T (fun i => (φ i).f0 x) := rfl

lemma toFamily_map (φ : ∀ i, B.Hom (T i)) (m) (i) :
    (toFamily φ).map m i = (φ i).map m := rfl

end

/-! ## Residue commutes with products -/

section
variable (T : ι → Tray)

lemma family_red_ring {x y} :
    (family T).red0 x = (family T).red0 y ↔
      ∀ i, (T i).red0 ((familyEval T i).f0 x) = (T i).red0 ((familyEval T i).f0 y) := by
  simp only [red_eq, ← map_sub]
  rfl

lemma family_red_map {m n} :
    (family T).redM m = (family T).redM n ↔
      ∀ i, (T i).redM ((familyEval T i).map m) = (T i).redM ((familyEval T i).map n) := by
  refine ⟨fun h i => (familyEval T i).map_red_eq h, fun h => ?_⟩
  let δ := Frame.familyJ _ fun i => (T i).ratio (h i)
  refine (red_eq_iff_twist _).mpr ⟨δ, funext fun i => ?_⟩
  change (familyEval T i).map m = (familyEval T i).map (_ * _)
  rw [map_mul, Hom.map_twist]
  exact (T i).ratio_spec (h i)

lemma family_res_ring_ext {x y : (family T).res.A}
    (e : ∀ i, (familyEval T i).res.ring x = (familyEval T i).res.ring y) :
    x = y := by
  obtain ⟨x, rfl⟩ := (family T).red_ring_surjective x
  obtain ⟨y, rfl⟩ := (family T).red_ring_surjective y
  rw [family_red_ring]
  simpa only [Hom.res_red_ring] using e

lemma family_res_map_ext {m n : (family T).res.M}
    (e : ∀ i, (familyEval T i).res.map m = (familyEval T i).res.map n) :
    m = n := by
  obtain ⟨m, rfl⟩ := (family T).red_map_surjective m
  obtain ⟨n, rfl⟩ := (family T).red_map_surjective n
  rw [family_red_map]
  simpa only [Hom.res_red_map] using e

/-- Residue commutes with products: ring. -/
def familyResRing : (∀ i, (T i).res.A) ≃+* (family T).res.A :=
  (RingEquiv.ofBijective (RingHom.pi fun i => (familyEval T i).res.ring)
    ⟨fun _ _ e => family_res_ring_ext T (congrFun e), by
      intro x
      choose y hy using fun i => (T i).red_ring_surjective (x i)
      exact ⟨(family T).red0 (familyDeg0 T y),
        funext fun i => ((familyEval T i).res_red_ring _).trans (hy i)⟩⟩).symm

/-- Residue commutes with products: logs. -/
def familyResMap : (∀ i, (T i).res.M) ≃* (family T).res.M :=
  (MulEquiv.ofBijective (MonoidHom.pi fun i => (familyEval T i).res.map)
    ⟨fun _ _ e => family_res_map_ext T (congrFun e), by
      intro m
      choose n hn using fun i => (T i).red_map_surjective (m i)
      exact ⟨(family T).redM n,
        funext fun i => ((familyEval T i).res_red_map _).trans (hn i)⟩⟩).symm

@[simp] lemma familyResRing_symm (x) (i) :
    (familyResRing T).symm x i = (familyEval T i).res.ring x := rfl

@[simp] lemma familyResMap_symm (m) (i) :
    (familyResMap T).symm m i = (familyEval T i).res.map m := rfl

@[simp] lemma familyResRing_apply (x) (i) :
    (familyEval T i).res.ring (familyResRing T x) = x i :=
  congrFun ((familyResRing T).symm_apply_apply x) i

@[simp] lemma familyResMap_apply (m) (i) :
    (familyEval T i).res.map (familyResMap T m) = m i :=
  congrFun ((familyResMap T).symm_apply_apply m) i

lemma familyRes_α (m) :
    (family T).res.α (familyResMap T m) = familyResRing T (fun i => (T i).res.α (m i)) :=
  family_res_ring_ext T fun i => by
    rw [← (familyEval T i).res.comm, familyResMap_apply, familyResRing_apply]

variable {T} {P : PLRing}

lemma family_res_ext {f g : P.Hom (family T).res}
    (e : ∀ i, (familyEval T i).res.comp f = (familyEval T i).res.comp g) :
    f = g :=
  PLRing.Hom.ext
    (RingHom.ext fun x => family_res_ring_ext T fun i => PLRing.Hom.congr_ring (e i) x)
    (MonoidHom.ext fun m => family_res_map_ext T fun i => PLRing.Hom.congr_map (e i) m)

/-- Map into residue of product. -/
def toFamilyRes (f : ∀ i, P.Hom (T i).res) : P.Hom (family T).res where
  ring := (familyResRing T).toRingHom.comp (RingHom.pi fun i => (f i).ring)
  log := ⟨(familyResMap T).toMonoidHom.comp (MonoidHom.pi fun i => (f i).map),
    fun m => (familyRes_α T _).trans
      (congrArg (familyResRing T) (funext fun i => (f i).comm m))⟩

lemma toFamilyRes_ring (f : ∀ i, P.Hom (T i).res) (x) :
    (toFamilyRes f).ring x = familyResRing T (fun i => (f i).ring x) := rfl

lemma toFamilyRes_map (f : ∀ i, P.Hom (T i).res) (m) :
    (toFamilyRes f).map m = familyResMap T (fun i => (f i).map m) := rfl

@[simp] lemma familyEval_toFamilyRes (f : ∀ i, P.Hom (T i).res) (i) :
    (familyEval T i).res.comp (toFamilyRes f) = f i :=
  PLRing.Hom.ext (RingHom.ext fun _ => familyResRing_apply T _ i)
    (MonoidHom.ext fun _ => familyResMap_apply T _ i)

lemma toFamily_res {B : Tray} (φ : ∀ i, B.Hom (T i)) :
    (toFamily φ).res = toFamilyRes (fun i => (φ i).res) :=
  family_res_ext fun i => by
    rw [familyEval_toFamilyRes, ← Hom.comp_res, familyEval_toFamily]
end
end Tray
end OAI.NumberTheory.Transcendence
