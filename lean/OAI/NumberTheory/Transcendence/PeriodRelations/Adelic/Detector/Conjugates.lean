module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PeriodCross
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Sys

/-!
# Between embeddings

A Rope is a gauge isomorphism from fiber functor at one embedding
to that at another. Like usual gauges (automorphisms), we just spell
out the conditions in terms of coordinates on cells.

This file builds on the extensive existing material on gauges,
jumps and realization compatibility; see also FiniteMeasurement.Relay
(for compatibility with étale transports).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Detector
open AlgebraicGeometry CategoryTheory MonoidalCategory Matrix Module
open Cell Groups

variable {K : Type} [Field K] {s t u : K →+* ℂ}
variable {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

variable {X : Cell (SchFT K)} {i : ℤ}

abbrev Floats (P : GL m ℂ) (Q : GL n ℂ) (B C : Matrix n m ℂ) :=
  C * P.val = Q.val * B

namespace Floats

lemma id (A : Matrix n m ℂ) : Floats 1 1 A A := by simp [Floats]

variable {P P' : GL m ℂ} {Q Q' : GL n ℂ} {A B C : Matrix n m ℂ}

lemma trans (h : Floats P Q A B) (h' : Floats P' Q' B C) :
    Floats (P' * P) (Q' * Q) A C := by
  rw [Floats,Units.val_mul,Units.val_mul,← Matrix.mul_assoc,h',
    Matrix.mul_assoc,h,Matrix.mul_assoc]

lemma symm (h : Floats P Q A B) : Floats P⁻¹ Q⁻¹ B A := by
  rw [Floats,← Matrix.one_mul A,← Units.inv_mul Q,
    Matrix.mul_assoc _ Q.val,← h, Matrix.mul_assoc, Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one]

lemma map (h : Floats P Q A B) (σ : GalC) :
    Floats (GeneralLinearGroup.map σ.toRingHom P) (GeneralLinearGroup.map σ.toRingHom Q) (A.map σ.toRingHom) (B.map σ.toRingHom) := by
  have e := congrArg (fun x => x.map σ.toRingHom) h
  rwa [Matrix.map_mul,Matrix.map_mul] at e

lemma gal {A B : Matrix n m ℚ}
    (h : Floats P Q (A.map (algebraMap ℚ ℂ)) (B.map (algebraMap ℚ ℂ))) (σ : GalC) :
    Floats (GeneralLinearGroup.map σ.toRingHom P) (GeneralLinearGroup.map σ.toRingHom Q) (A.map (algebraMap ℚ ℂ)) (B.map (algebraMap ℚ ℂ)) := by
  have e (x : Matrix n m ℚ) : (x.map (algebraMap ℚ ℂ)).map σ.toRingHom =
      x.map (algebraMap ℚ ℂ) := by ext; simp
  simpa only [e] using h.map σ

lemma jump {A B : Matrix n m ℚ} {C : Matrix n m K}
    (h : Floats P Q (A.map (algebraMap ℚ ℂ)) (C.map s))
    (h' : Floats P' Q' (B.map (algebraMap ℚ ℂ)) (C.map t))
    {σ : GalC} (he : ∀ x, σ (s x) = t x) :
    Floats (P'⁻¹ * GeneralLinearGroup.map σ.toRingHom P) (Q'⁻¹ * GeneralLinearGroup.map σ.toRingHom Q)
      (A.map (algebraMap ℚ ℂ)) (B.map (algebraMap ℚ ℂ)) := by
  refine trans ?_ h'.symm
  have hh := h.map σ
  rwa [show (A.map (algebraMap ℚ ℂ)).map σ.toRingHom = A.map (algebraMap ℚ ℂ) by ext; simp,
    show (C.map s).map σ.toRingHom = C.map t from Matrix.ext fun _ _ => he _] at hh

end Floats

structure Rope (s t : K →+* ℂ) where
  mat {X : Cell (SchFT K)} {i : ℤ} {m : Type} [DecidableEq m] [Fintype m]
    (a : X.BBasis s i m) (b : X.BBasis t i m) : GL m ℂ
  pull {X Y : Cell (SchFT K)} {i : ℤ} {m n : Type}
    [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n] (p : Y ⟶ X)
    (a : X.BBasis s i m) (b : Y.BBasis s i n)
    (a' : X.BBasis t i m) (b' : Y.BBasis t i n) :
    Floats (mat a a') (mat b b') (pullMat s p a b) (pullMat t p a' b')
  shift {X : Cell (SchFT K)} {i j k : ℤ} {m n : Type}
    [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n] (h : k+j=i)
    (a : (X.shift k).BBasis s i m) (b : X.BBasis s j n)
    (a' : (X.shift k).BBasis t i m) (b' : X.BBasis t j n) :
    Floats (mat a a') (mat b b') (shiftMat s h a b) (shiftMat t h a' b')
  cross {X Y : Cell (SchFT K)} {i j k : ℤ} {l m n : Type}
    [DecidableEq l] [Fintype l] [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
    (h : i+j=k)
    (a : X.BBasis s i l) (b : Y.BBasis s j m) (c : (X ⊗ Y).BBasis s k n)
    (a' : X.BBasis t i l) (b' : Y.BBasis t j m) (c' : (X ⊗ Y).BBasis t k n) :
    Floats (glTens (mat a a', mat b b')) (mat c c')
      (crossMat s h a b c) (crossMat t h a' b' c')

namespace Rope

lemma change (r : Rope s t) (a : X.BBasis s i m) (b : X.BBasis s i n)
    (a' : X.BBasis t i m) (b' : X.BBasis t i n) :
    Floats (r.mat a a') (r.mat b b')
      ((b.toMatrix a).map (algebraMap ℚ ℂ)) ((b'.toMatrix a').map (algebraMap ℚ ℂ)) := by
  have h := r.pull (𝟙 X) a b a' b'
  simp only [pullMat,pullB,pullS_id,LinearMap.toMatrixOver,LinearMap.toMatrix_eq_basisToMatrix] at h
  exact h

abbrev symm (r : Rope s t) : Rope t s where
  mat a b := (r.mat b a)⁻¹
  pull p _ _ _ _ := Floats.symm (r.pull p ..)
  shift h _ _ _ _ := Floats.symm (r.shift h ..)
  cross h a b c a' b' c' := by
    have g := (r.cross h a' b' c' a b c).symm
    rw [← map_inv] at g
    exact g

abbrev gal (r : Rope s t) (σ : GalC) : Rope s t where
  mat a b := GeneralLinearGroup.map σ.toRingHom (r.mat a b)
  pull p _ _ _ _ := Floats.gal (r.pull p ..) σ
  shift h _ _ _ _ := Floats.gal (r.shift h ..) σ
  cross h _ _ _ _ _ _ := by rw [← map_glTens]; exact Floats.gal (r.cross h ..) σ

variable [Geo.Comparison]

abbrev alt (t : K →+* ℂ) (a : X.BBasis s i m) : X.BBasis t i m :=
  (Frames.ofD t (Frames.ofB a).d).b

def trans (r : Rope s t) (q : Rope t u) : Rope s u where
  mat a b := q.mat (alt t a) b * r.mat a (alt t a)
  pull p _ _ _ _ := Floats.trans (r.pull p ..) (q.pull p ..)
  shift h _ _ _ _ := Floats.trans (r.shift h ..) (q.shift h ..)
  cross h a b c a' b' c' := by
    have g := (r.cross h a b c (alt t a) (alt t b) (alt t c)).trans
      (q.cross h _ _ _ a' b' c')
    rw [← map_mul] at g
    exact g

lemma trans_mat (r : Rope s t) (q : Rope t u) (a : X.BBasis s i m)
    (b : X.BBasis t i m) (c : X.BBasis u i m) :
    (r.trans q).mat a c = q.mat b c * r.mat a b := by
  have g := (r.change a a (alt t a) b).trans (q.change (alt t a) b c c)
  simp only [Floats,Basis.toMatrix_self,Matrix.map_one _ (map_zero _) (map_one _),
    one_mul,mul_one] at g
  exact Units.ext g

abbrev reframe (a : X.BBasis s i m) (b : X.BBasis t i m) : X.Frames t i m :=
  ⟨b,(Frames.ofB a).d⟩

def jump (σ : GalC) (h : ∀ x, σ (s x) = t x) : Rope s t where
  mat a b := (reframe a b).period⁻¹ * GeneralLinearGroup.map σ.toRingHom (Frames.ofB a).period
  pull p a b a' b' := Floats.jump
    (Frames.period_pull p (Frames.ofB a) (Frames.ofB b))
    (Frames.period_pull p (reframe a a') (reframe b b')) h
  shift d a b a' b' := Floats.jump
    (Frames.period_shift d (Frames.ofB a) (Frames.ofB b))
    (Frames.period_shift d (reframe a a') (reframe b b')) h
  cross d a b c a' b' c' := by
    have g := Floats.jump
      (Frames.period_cross d (Frames.ofB a) (Frames.ofB b) (Frames.ofB c))
      (Frames.period_cross d (reframe a a') (reframe b b') (reframe c c')) h
    rw [map_glTens,← map_inv,← map_mul] at g
    exact g

lemma jump_mat (σ : GalC) (h : ∀ x, σ (s x) = t x)
    (a : X.Frames s i m) (b : X.Frames t i m) (hd : a.d = b.d) :
    (jump σ h).mat a.b b.b = b.period⁻¹ * GeneralLinearGroup.map σ.toRingHom a.period := by
  have f := Frames.period_change (Frames.ofB a.b) a
  rw [hd] at f
  have g := Floats.jump f (Frames.period_change (reframe a.b b.b) b) h
  simp only [Floats,reframe,Frames.ofB_b,Basis.toMatrix_self,Matrix.map_one _ (map_zero _) (map_one _),one_mul,mul_one] at g
  exact Units.ext g

def ident (s : K →+* ℂ) : Rope s s :=
  jump (.refl _) fun _ => rfl

lemma ident_mat (a : X.BBasis s i m) : (ident s).mat a a = 1 := by
  erw [ident, ← Frames.ofB_b a, jump_mat _ _ _ _ rfl,
    inv_mul_eq_one]
  exact (Units.ext (Matrix.ext fun _ _ => rfl))

def ofGauge (g : Gauge s) : Rope s s where
  mat a b := (ident s).mat a b * g.gl _ _ a
  pull p a b a' b' := Floats.trans (P := g.gl _ _ a) (Q := g.gl _ _ b)
    (g.pull_matrix p a b) ((ident s).pull p a b a' b')
  shift d a b a' b' := Floats.trans (P := g.gl _ _ a) (Q := g.gl _ _ b)
    (g.shift_matrix d a b) ((ident s).shift d a b a' b')
  cross d a b c a' b' c' := by
    have h := Floats.trans (P := glTens (g.gl _ _ a, g.gl _ _ b)) (Q := g.gl _ _ c)
      (g.cross_matrix d a b c) ((ident s).cross d a b c a' b' c')
    rw [← map_mul] at h
    exact h

lemma ofGauge_mat (g : Gauge s) (a : X.BBasis s i m) :
    (ofGauge g).mat a a = g.gl _ _ a := by
  change (ident s).mat .. * _ = _
  rw [ident_mat, one_mul]

def coords (r : Rope s s) : Gauge.Coords s where
  Frame X i m := X.BBasis s i m
  exists_frame X i := ⟨FI.of _, ⟨(X.frames s i).b⟩⟩
  b := id
  mat a := r.mat a a
  pull p a b := r.pull p a b a b
  shift d a b := r.shift d a b a b
  cross d a b c := r.cross d a b c a b c

abbrev gauge (r : Rope s s) : Gauge s :=
  r.coords.gauge

lemma gl_gauge (r : Rope s s) (a : X.BBasis s i m) :
    r.gauge.gl _ _ a = r.mat a a :=
  r.coords.gl_gauge (X:=X) (i:=i) (m:=.of m) a

/-- Action on the Lefschetz line via the standard generator at each embedding. -/
def lefschetz (r : Rope s t) : ℂˣ :=
  gl1 (r.mat (Gm.hbBasis (Sp.pt s) ℚ) (Gm.hbBasis (Sp.pt t) ℚ))

lemma lefschetz_ofGauge (g : Gauge s) :
    (lefschetz (ofGauge g)).val = g.chi := by
  rw [lefschetz,ofGauge_mat]; rfl

lemma chi_gauge (r : Rope s s) :
    r.gauge.chi = r.lefschetz.val := by
  rw [lefschetz, ← r.gl_gauge]; exact (GSys.lefschetz_gl1 s _).symm

lemma lefschetz_trans (r : Rope s t) (q : Rope t u) :
    (r.trans q).lefschetz = q.lefschetz * r.lefschetz := by
  rw [lefschetz,r.trans_mat _ _ (Gm.hbBasis (Sp.pt t) ℚ),map_mul]
  rfl

omit [Geo.Comparison] in
lemma lefschetz_symm (r : Rope s t) : r.symm.lefschetz = r.lefschetz⁻¹ :=
  map_inv gl1 _

omit [Geo.Comparison] in
lemma lefschetz_gal (r : Rope s t) (σ : GalC) :
    (r.gal σ).lefschetz.val = σ r.lefschetz.val := rfl

end Rope

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Detector
