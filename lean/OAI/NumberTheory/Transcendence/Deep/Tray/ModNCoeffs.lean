module

public import OAI.NumberTheory.Transcendence.Deep.Tray.ModN
public import OAI.NumberTheory.Transcendence.Deep.TraySh.PLDiagramGeom

/-!
# Strict reduction modulo N on diagrams

Also on charts; and descent of charts through quotients.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

attribute [local implicit_reducible] Geom.id Geom.comp Sites.Map.id Sites.Map.comp

variable {I : Type*} [Category* I] {J : Type*} [Category* J]
variable {S T U : Sites J}

namespace PLRingCoeffs

section
variable (P : PLRingCoeffs S) (n : ℕ)

/-- Strict reduction mod `n`. -/
@[implicit_reducible]
def modN : PLRingCoeffs S where
  obj i := (P.obj i).modN n
  move f := (P.move f).modN n
  move_id i := by
    rw [PLRingSh.Map.modN_arrow, move_id, PLRingSh.Arrow.modN_id]
  move_comp f g := by
    rw [PLRingSh.Map.modN_arrow, move_comp, PLRingSh.Arrow.modN_comp]
    rfl

lemma modN_obj (i) : (P.modN n).obj i = (P.obj i).modN n := rfl

lemma modN_move {i j} (f : i ⟶ j) : (P.modN n).move f = (P.move f).modN n := rfl

lemma modN_isLog (i) : ((P.modN n).obj i).log.IsLog :=
  (P.obj i).modN_isLog n

lemma modN_kill (i p) : (n : ((P.modN n).obj i).A p) = 0 :=
  (P.obj i).modN_kill n p

def mkModN : P.Hom (P.modN n) where
  app i := (P.obj i).mkModN n
  naturality f := PLRingSh.Arrow.modN_mk (P.move f).arrow n

lemma mkModN_app (i) : (P.mkModN n).app i = (P.obj i).mkModN n := rfl

lemma isModN : (P.mkModN n).IsModN n :=
  fun i => (P.obj i).isModN n

lemma reindex_modN (F : I ⥤ J) :
    (P.modN n).reindex F = (P.reindex F).modN n := rfl

lemma reindex_mkModN (F : I ⥤ J) :
    (P.mkModN n).reindex F = (P.reindex F).mkModN n := rfl

end

variable {P : PLRingCoeffs S} {Q : PLRingCoeffs T} {R : PLRingCoeffs U}
variable {d : T.Map S} {e : U.Map T}

namespace Map

def modN (u : Map d P Q) (n : ℕ) : Map d (P.modN n) (Q.modN n) where
  app i := (u.app i).modN n
  naturality f := by
    simp only [modN_move, PLRingSh.Map.modN_arrow, ← PLRingSh.Arrow.modN_comp,
      u.naturality]

lemma modN_app (u : Map d P Q) (n : ℕ) (i) :
    (u.modN n).app i = (u.app i).modN n := rfl

lemma reindex_modN (u : Map d P Q) (n : ℕ) (F : I ⥤ J) :
    (u.modN n).reindex F = (u.reindex F).modN n := rfl

@[simp] lemma modN_pre_mk (u : Map d P Q) (n : ℕ) :
    (u.modN n).pre (P.mkModN n) = u.post (Q.mkModN n) :=
  Map.ext (funext fun i => PLRingSh.Map.modN_pre_mk (u.app i) n)

@[simp] lemma modN_id (n : ℕ) : (id P).modN n = id _ :=
  Map.ext (funext fun _ => PLRingSh.Map.modN_id n)

lemma modN_comp (v : Map e Q R) (u : Map d P Q) (n : ℕ) :
    (v.comp u).modN n = (v.modN n).comp (u.modN n) :=
  Map.ext (funext fun i => PLRingSh.Map.modN_comp (v.app i) (u.app i) n)

lemma modN_pre {P' : PLRingCoeffs S} (u : Map d P Q) (v : P'.Hom P) (n : ℕ) :
    (u.pre v).modN n = (u.modN n).pre (v.modN n) :=
  Map.ext (funext fun i => PLRingSh.Map.modN_pre (u.app i) (v.app i) n)

lemma modN_post {Q' : PLRingCoeffs T} (u : Map d P Q) (v : Q.Hom Q') (n : ℕ) :
    (u.post v).modN n = (u.modN n).post (v.modN n) :=
  Map.ext (funext fun i => PLRingSh.Map.modN_post (u.app i) (v.app i) n)

end Map

namespace Arrow

@[implicit_reducible]
def modN (u : P.Arrow Q) (n : ℕ) : (P.modN n).Arrow (Q.modN n) :=
  (u.toMap.modN n).arrow

lemma modN_base (u : P.Arrow Q) (n : ℕ) : (u.modN n).base = u.base := rfl

lemma modN_app (u : P.Arrow Q) (n : ℕ) (i) :
    (u.modN n).app i = (u.app i).modN n := rfl

@[simp] lemma modN_id (n : ℕ) : (id P).modN n = id _ :=
  congrArg Map.arrow (Map.modN_id n)

lemma modN_comp (v : Q.Arrow R) (u : P.Arrow Q) (n : ℕ) :
    (v.comp u).modN n = (v.modN n).comp (u.modN n) :=
  congrArg Map.arrow (Map.modN_comp v.toMap u.toMap n)

@[simp] lemma modN_mk (u : P.Arrow Q) (n : ℕ) :
    (u.modN n).comp (P.mkModN n).arrow = (Q.mkModN n).arrow.comp u := by
  rw [modN, ← Map.pre_arrow, Map.modN_pre_mk, Map.post_arrow, Map.toMap_arrow]

end Arrow

@[simp] lemma Map.modN_arrow (u : Map d P Q) (n : ℕ) :
    (u.modN n).arrow = u.arrow.modN n := rfl

section
variable (P) {m n : ℕ} (h : m ∣ n)

/-- Change modulus. -/
def lowerN : (P.modN n).Hom (P.modN m) :=
  (P.isModN n).ofApp (P.modN_isLog m) (P.mkModN m)
    (fun i => (P.obj i).lowerN h)
    (fun i => (P.obj i).lowerN_mk h)

lemma lowerN_app (i) : (P.lowerN h).app i = (P.obj i).lowerN h := rfl

lemma reindex_lowerN (F : I ⥤ J) :
    (P.lowerN h).reindex F = (P.reindex F).lowerN h := rfl

lemma lowerN_isModN : (P.lowerN h).IsModN m :=
  fun i => (P.obj i).lowerN_isModN h

@[simp] lemma lowerN_pre_mk : (P.lowerN h).pre (P.mkModN n) = P.mkModN m :=
  Map.IsQuot.ofApp_pre ..

@[simp] lemma lowerN_mk :
    (P.lowerN h).arrow.comp (P.mkModN n).arrow = (P.mkModN m).arrow :=
  Map.IsQuot.ofApp_comp ..

@[simp] lemma lowerN_refl (h : n ∣ n) : P.lowerN h = .id _ :=
  Map.ext (funext fun i => (P.obj i).lowerN_refl h)

lemma lowerN_pre {k : ℕ} (g : n ∣ k) :
    (P.lowerN h).pre (P.lowerN g) = P.lowerN (h.trans g) :=
  Map.ext (funext fun i => (P.obj i).lowerN_pre h g)

lemma lowerN_comp {k : ℕ} (g : n ∣ k) :
    (P.lowerN h).arrow.comp (P.lowerN g).arrow = (P.lowerN (h.trans g)).arrow := by
  rw [← Map.pre_arrow, lowerN_pre]

variable {P}

lemma lowerN_post_modN (u : Map d P Q) :
    (u.modN n).post (Q.lowerN h) = (u.modN m).pre (P.lowerN h) :=
  Map.ext (funext fun i => PLRingSh.lowerN_post_modN h (u.app i))

lemma lowerN_natural (u : P.Arrow Q) :
    (Q.lowerN h).arrow.comp (u.modN n) = (u.modN m).comp (P.lowerN h).arrow := by
  rw [Arrow.modN, Arrow.modN, ← Map.post_arrow, lowerN_post_modN, Map.pre_arrow]

end

end PLRingCoeffs

variable {A B : PLRing}

namespace PLRingSh.Chart
variable {X : Site} {Y : Site} {P : PLRingSh X} {Q : PLRingSh Y} {d : Geom Y X}

section
variable {f : A.Hom B} {K : Ideal A.A} (h : f.IsQuot K) (hp : P.log.IsLog)
include h hp

lemma quotExt {a b : Chart B P} (e : a.pre f = b.pre f) : a = b :=
  Chart.ext (funext fun p => h.ext (hp p) (congrFun (congrArg stalk e) p))

lemma quotCancel {a b : Chart B P} : a.pre f = b.pre f ↔ a = b :=
  ⟨quotExt h hp, fun e => e ▸ rfl⟩

variable (a : Chart A P)

section
variable (k : ∀ p, B.Hom (P.stalk p)) (e : ∀ p, (k p).comp f = a.stalk p)

def quotLiftOf : Chart B P :=
  (const X B).post <| (Map.const_isQuot X h).ofStalk hp a.toMap k e

lemma quotLiftOf_stalk (p) : (a.quotLiftOf h hp k e).stalk p = k p := rfl

@[simp] lemma quotLiftOf_pre : (a.quotLiftOf h hp k e).pre f = a :=
  Chart.ext (funext e)
end

variable (l : ∀ p, K ≤ RingHom.ker (a.stalk p).ring)

def quotLift : Chart B P :=
  a.quotLiftOf h hp (fun p => h.lift (hp p) (a.stalk p) (l p)) (fun _ => h.lift_comp ..)

lemma quotLift_stalk (p) :
    (a.quotLift h hp l).stalk p = h.lift (hp p) (a.stalk p) (l p) := rfl

@[simp] lemma quotLift_pre : (a.quotLift h hp l).pre f = a := quotLiftOf_pre ..

end

abbrev quotLiftN {f : A.Hom B} {n : ℕ} (h : f.IsModN n) (hp : P.log.IsLog)
    (a : Chart A P) (l : ∀ p, (n : P.A p) = 0) : Chart B P :=
  a.quotLift h hp (fun p => (PLRing.Hom.span_nat_le_ker (a.stalk p) n).mpr (l p))

/-- Reduction mod `n` of the chart. -/
def modN (a : Chart A P) (n : ℕ) : Chart (A.modN n) (P.modN n) :=
  (a.post (P.mkModN n)).quotLiftOf (A.isModN n) (P.modN_isLog n)
    (fun p => (a.stalk p).modN n)
    (fun p => (a.stalk p).modN_mk n)

lemma modN_stalk (a : Chart A P) (n : ℕ) (p) :
    (a.modN n).stalk p = (a.stalk p).modN n := rfl

@[simp] lemma modN_mk (a : Chart A P) (n : ℕ) :
    (a.modN n).pre (A.mkModN n) = a.post (P.mkModN n) :=
  quotLiftOf_pre ..

lemma IsStrict.modN {a : Chart A P} (h : a.IsStrict) (n : ℕ) :
    (a.modN n).IsStrict :=
  fun p => (a.stalk p).modN_strict n (h p)

lemma modN_pre (a : Chart A P) (f : B.Hom A) (n : ℕ) :
    (a.pre f).modN n = (a.modN n).pre (f.modN n) :=
  Chart.ext (funext fun p => (a.stalk p).modN_comp f n)

lemma modN_post (a : Chart A P) (u : P.Map Q d) (n : ℕ) :
    (a.post u).modN n = (a.modN n).post (u.modN n) :=
  Chart.ext (funext fun p => (u.stalk p).modN_comp (a.stalk (d p)) n)

lemma modN_square {a : Chart A P} {b : Chart B Q} {u : P.Map Q d} {f : A.Hom B}
    (e : a.post u = b.pre f) (n : ℕ) :
    (a.modN n).post (u.modN n) = (b.modN n).pre (f.modN n) := by
  rw [← modN_post, e, modN_pre]

lemma modN_lower (a : Chart A P) {m n : ℕ} (h : m ∣ n) :
    (a.modN n).post (P.lowerN h) = (a.modN m).pre (A.lowerN h) :=
  Chart.ext (funext fun p => PLRing.lowerN_natural h (a.stalk p))

end PLRingSh.Chart

namespace PLRingCoeffs.Chart
variable {P : PLRingCoeffs S} {Q : PLRingCoeffs T} {d : T.Map S}

section
variable {f : A.Hom B} {K : Ideal A.A} (h : f.IsQuot K)
  (hp : ∀ i, (P.obj i).log.IsLog)
include h hp

lemma quotExt {a b : Chart B P} (e : a.pre f = b.pre f) : a = b :=
  Chart.ext (funext fun i =>
    PLRingSh.Chart.quotExt h (hp i) (congrFun (congrArg app e) i))

lemma quotCancel {a b : Chart B P} : a.pre f = b.pre f ↔ a = b :=
  ⟨quotExt h hp, fun e => e ▸ rfl⟩

variable (a : Chart A P)

section
variable (k : ∀ i, PLRingSh.Chart B (P.obj i))
  (e : ∀ i, (k i).pre f = a.app i)

def quotLiftOf : Chart B P where
  app := k
  naturality {i j} g := by
    apply PLRingSh.Chart.quotExt h (hp i)
    rw [PLRingSh.Chart.post_pre, e, e, a.naturality]

lemma quotLiftOf_app (i) : (a.quotLiftOf h hp k e).app i = k i := rfl

@[simp] lemma quotLiftOf_pre : (a.quotLiftOf h hp k e).pre f = a :=
  Chart.ext (funext e)
end

variable (l : ∀ i p, K ≤ RingHom.ker ((a.app i).stalk p).ring)

def quotLift : Chart B P :=
  a.quotLiftOf h hp (fun i => (a.app i).quotLift h (hp i) (l i))
    (fun _ => PLRingSh.Chart.quotLift_pre ..)

lemma quotLift_app (i) :
    (a.quotLift h hp l).app i = (a.app i).quotLift h (hp i) (l i) := rfl

@[simp] lemma quotLift_pre : (a.quotLift h hp l).pre f = a := quotLiftOf_pre ..

end

abbrev quotLiftN {f : A.Hom B} {n : ℕ} (h : f.IsModN n)
    (hp : ∀ i, (P.obj i).log.IsLog)
    (a : Chart A P) (l : ∀ i p, (n : (P.obj i).A p) = 0) : Chart B P :=
  a.quotLift h hp (fun i p =>
    (PLRing.Hom.span_nat_le_ker ((a.app i).stalk p) n).mpr (l i p))

/-- Reduction mod `n` of the chart. -/
def modN (a : Chart A P) (n : ℕ) : Chart (A.modN n) (P.modN n) :=
  (a.post (P.mkModN n)).quotLiftOf (A.isModN n) (P.modN_isLog n)
    (fun i => (a.app i).modN n)
    (fun i => (a.app i).modN_mk n)

lemma modN_app (a : Chart A P) (n : ℕ) (i) :
    (a.modN n).app i = (a.app i).modN n := rfl

@[simp] lemma modN_mk (a : Chart A P) (n : ℕ) :
    (a.modN n).pre (A.mkModN n) = a.post (P.mkModN n) :=
  quotLiftOf_pre ..

lemma reindex_modN (a : Chart A P) (n : ℕ) (F : I ⥤ J) :
    (a.modN n).reindex F = (a.reindex F).modN n := rfl

lemma modN_pre (a : Chart A P) (f : B.Hom A) (n : ℕ) :
    (a.pre f).modN n = (a.modN n).pre (f.modN n) :=
  Chart.ext (funext fun i => (a.app i).modN_pre f n)

lemma modN_post (a : Chart A P) (u : Map d P Q) (n : ℕ) :
    (a.post u).modN n = (a.modN n).post (u.modN n) :=
  Chart.ext (funext fun i => (a.app i).modN_post (u.app i) n)

lemma modN_square {a : Chart A P} {b : Chart B Q} {u : Map d P Q} {f : A.Hom B}
    (e : a.post u = b.pre f) (n : ℕ) :
    (a.modN n).post (u.modN n) = (b.modN n).pre (f.modN n) := by
  rw [← modN_post, e, modN_pre]

lemma modN_lower (a : Chart A P) {m n : ℕ} (h : m ∣ n) :
    (a.modN n).post (P.lowerN h) = (a.modN m).pre (A.lowerN h) :=
  Chart.ext (funext fun i => (a.app i).modN_lower h)

end PLRingCoeffs.Chart

end OAI.NumberTheory.Transcendence
