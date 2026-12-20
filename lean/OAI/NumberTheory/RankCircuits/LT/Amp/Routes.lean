module

public import OAI.NumberTheory.RankCircuits.LT.Amp.Integral
public import OAI.NumberTheory.RankCircuits.LT.Base.Signal

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
variable {p : Nat.Primes}

abbrev B.diagG (r : Row) : GL2 K →* GL2 (B K r) := GL2.map (B.diag r)
abbrev B.mapG (r : Row) (f : K →+* L) := GL2.map (B.map r f)

abbrev Ade.diagG : GL2 K →* GL2 (Ade K) := GL2.map Ade.diag
abbrev Ade.getG (r : Row) : GL2 (Ade K) →* GL2 (B K r) := GL2.map (Ade.get r)
abbrev Ade.mapG (f : K →+* L) := GL2.map (Ade.map f)

abbrev Spot.diagG (v : Spot K r) := GL2.map v.diag
abbrev Spot.readG (v : Spot K r) := GL2.map v.read
abbrev Place.readG (v : Place K) := GL2.map v.read
abbrev Spot.mapG {v : Spot K r} {w : Spot L r} (f : K →+* L) (h : w.under f = v) :=
  GL2.map (Spot.map f h)

namespace Ade

def postG (r : Row) : GL2 (B K r) →* GL2 (Ade K) :=
  GL.slot (send r) (post r) post_eq

variable (f : K →+* L)

@[simp] lemma getG_diagG (r : Row) (x : GL2 K) :
    getG r (diagG x) = B.diagG r x := by ext : 1 <;> simp

@[simp] lemma getG_mapG (r : Row) (x : GL2 (Ade K)) :
    getG r (mapG f x) = B.mapG r f (getG r x) := by ext : 1 <;> simp

@[simp] lemma mapG_diagG (x : GL2 K) :
    mapG f (diagG x) = diagG (GL2.map f x) := by ext : 1 <;> simp

lemma ext_getG {x y : GL2 (Ade K)} (h : ∀ r, getG r x = getG r y) : x = y :=
  GL2.ext (ext fun r => congrArg a (h r)) (ext fun r => congrArg b (h r))
    (ext fun r => congrArg c (h r)) (ext fun r => congrArg d (h r))

lemma ext_readG {x y : GL2 (Ade K)}
    (h : ∀ v : Place K, v.readG x = v.readG y) : x = y :=
  GL2.ext (ext_place fun v => congrArg a (h v)) (ext_place fun v => congrArg b (h v))
    (ext_place fun v => congrArg c (h v)) (ext_place fun v => congrArg d (h v))

lemma continuous_getG (r : Row) : Continuous (getG r (K := K)) := by fun_prop
lemma continuous_mapG : Continuous (mapG f) := by fun_prop

@[fun_prop] lemma continuous_postG (r : Row) : Continuous (postG r (K := K)) :=
  GL.continuous_slot _ _ post_eq (continuous_send r) (continuous_post r)

variable (x : GL2 (B K r)) (z : B K r) (u : (B K r)ˣ)

@[simp] lemma postG_a : (postG r x).a = post r x.a := rfl
@[simp] lemma postG_b : (postG r x).b = send r x.b := rfl
@[simp] lemma postG_c : (postG r x).c = send r x.c := rfl
@[simp] lemma postG_d : (postG r x).d = post r x.d := rfl
@[simp] lemma det_postG : det (postG r x) = postU r (det x) :=
  GL.det_slot _ _ post_eq x

@[simp] lemma postG_scalar : postG r (scalar u) = scalar (postU r u) := by ext : 1 <;> simp
@[simp] lemma postG_diagA : postG r (diagA u) = diagA (postU r u) := by ext : 1 <;> simp
@[simp] lemma postG_diagD : postG r (diagD u) = diagD (postU r u) := by ext : 1 <;> simp
@[simp] lemma postG_upper : postG r (upper z) = upper (send r z) := by ext : 1 <;> simp
@[simp] lemma postG_lower : postG r (lower z) = lower (send r z) := by ext : 1 <;> simp

@[simp] lemma getG_postG : getG r (postG r x) = x := by ext : 1 <;> simp

lemma getG_postG_of_ne {q : Row} (h : q ≠ r) (x : GL2 (B K r)) :
    getG q (postG r x) = 1 := by
  ext : 1 <;> simp [post_apply_of_ne h, send_apply_of_ne h]

@[simp] lemma mapG_postG : mapG f (postG r x) = postG r (B.mapG r f x) := by
  refine ext_getG fun q => ?_
  by_cases h : q = r
  · subst q; simp
  simp [getG_postG_of_ne h]

end Ade

namespace B

lemma continuous_mapG (r : Row) (f : K →+* L) : Continuous (mapG r f) := by fun_prop

@[simp] lemma mapG_diagG (r : Row) (f : K →+* L) (x : GL2 K) :
    mapG r f (diagG r x) = diagG r (GL2.map f x) := by ext : 1 <;> simp

lemma ext_readG {x y : GL2 (B K r)}
    (h : ∀ v : Spot K r, v.readG x = v.readG y) : x = y :=
  GL2.ext (ext_spot fun v => congrArg a (h v)) (ext_spot fun v => congrArg b (h v))
    (ext_spot fun v => congrArg c (h v)) (ext_spot fun v => congrArg d (h v))

end B

namespace Spot

section
variable {v : Spot K r} {w : Spot L r} (f : K →+* L) (h : w.under f = v)

lemma continuous_mapG : Continuous (mapG f h) := by fun_prop

@[simp] lemma mapG_diagG (x : GL2 K) :
    mapG f h (v.diagG x) = w.diagG (GL2.map f x) := by ext : 1 <;> simp

@[simp] lemma mapG_readG (x : GL2 (B K r)) :
    mapG f h (v.readG x) = w.readG (B.mapG r f x) := by ext : 1 <;> simp

@[simp] lemma mapG_place_readG (x : GL2 (Ade K)) :
    mapG f h (v.place.readG x) = w.place.readG (Ade.mapG f x) := by
  rw [show v.place.readG x = v.readG (Ade.getG r x) from rfl, mapG_readG, ← Ade.getG_mapG]
  rfl
end

variable (v : Spot K r)

def postG : GL2 v.F →* GL2 (B K r) :=
  GL.slot v.send v.post v.post_eq

lemma continuous_readG : Continuous v.readG := by fun_prop

@[simp] lemma readG_diagG (x : GL2 K) : v.readG (B.diagG r x) = v.diagG x := by
  ext : 1 <;> simp

@[fun_prop] lemma continuous_postG : Continuous v.postG :=
  GL.continuous_slot _ _ _ v.continuous_send v.continuous_post

variable (x : GL2 v.F) (z : v.F) (u : v.Fˣ)

@[simp] lemma postG_a : (v.postG x).a = v.post x.a := rfl
@[simp] lemma postG_b : (v.postG x).b = v.send x.b := rfl
@[simp] lemma postG_c : (v.postG x).c = v.send x.c := rfl
@[simp] lemma postG_d : (v.postG x).d = v.post x.d := rfl
@[simp] lemma det_postG : det (v.postG x) = v.postU (det x) :=
  GL.det_slot _ _ v.post_eq x

@[simp] lemma postG_scalar : v.postG (scalar u) = scalar (v.postU u) := by ext : 1 <;> simp
@[simp] lemma postG_diagA : v.postG (diagA u) = diagA (v.postU u) := by ext : 1 <;> simp
@[simp] lemma postG_diagD : v.postG (diagD u) = diagD (v.postU u) := by ext : 1 <;> simp
@[simp] lemma postG_upper : v.postG (upper z) = upper (v.send z) := by ext : 1 <;> simp
@[simp] lemma postG_lower : v.postG (lower z) = lower (v.send z) := by ext : 1 <;> simp

@[simp] lemma readG_postG : v.readG (v.postG x) = x := by ext : 1 <;> simp

variable {v}
lemma readG_postG_of_ne {q : Spot K r} (h : q ≠ v) (x : GL2 v.F) :
    q.readG (v.postG x) = 1 := by
  ext : 1 <;> simp [read_post_of_ne h, read_send_of_ne h]

end Spot

namespace Place

variable (v : Place K)

lemma readG_def (x : GL2 (Ade K)) :
    v.readG x = v.spot.readG (Ade.getG v.row x) := rfl

def postG : GL2 v.F →* GL2 (Ade K) :=
  (Ade.postG v.row).comp v.spot.postG

lemma postG_def (x : GL2 v.F) :
    v.postG x = Ade.postG v.row (v.spot.postG x) := rfl

lemma continuous_readG : Continuous v.readG := by fun_prop

@[simp] lemma readG_diagG (x : GL2 K) : v.readG (Ade.diagG x) = v.spot.diagG x := by
  ext : 1 <;> simp

@[fun_prop] lemma continuous_postG : Continuous v.postG :=
  (Ade.continuous_postG _).comp v.spot.continuous_postG

variable (x : GL2 v.F) (z : v.F) (u : v.Fˣ)

@[simp] lemma postG_a : (v.postG x).a = v.post x.a := rfl
@[simp] lemma postG_b : (v.postG x).b = v.send x.b := rfl
@[simp] lemma postG_c : (v.postG x).c = v.send x.c := rfl
@[simp] lemma postG_d : (v.postG x).d = v.post x.d := rfl
@[simp] lemma det_postG : det (v.postG x) = v.postU (det x) := by
  rw [postG_def, Ade.det_postG, Spot.det_postG]
  rfl

@[simp] lemma postG_scalar : v.postG (scalar u) = scalar (v.postU u) := by ext : 1 <;> simp
@[simp] lemma postG_diagA : v.postG (diagA u) = diagA (v.postU u) := by ext : 1 <;> simp
@[simp] lemma postG_diagD : v.postG (diagD u) = diagD (v.postU u) := by ext : 1 <;> simp
@[simp] lemma postG_upper : v.postG (upper z) = upper (v.send z) := by ext : 1 <;> simp
@[simp] lemma postG_lower : v.postG (lower z) = lower (v.send z) := by ext : 1 <;> simp

@[simp] lemma readG_postG : v.readG (v.postG x) = x := by ext : 1 <;> simp

variable {v}
lemma readG_postG_of_ne {q : Place K} (h : q ≠ v) (x : GL2 v.F) :
    q.readG (v.postG x) = 1 := by
  ext : 1 <;> simp [read_post_of_ne h, read_send_of_ne h]

end Place

end OAI.NumberTheory.RankCircuits.LT
