module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Palette
public import OAI.NumberTheory.Langlands.TermSubst
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Recital
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Spell
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Paint.PaintChecks
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionRanked
public import OAI.NumberTheory.Langlands.SubLength
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimePlaces.PlacesValid
import OAI.NumberTheory.Langlands.RawPP.Hom.DenseExtension
import OAI.NumberTheory.Langlands.PPTerm.TermGen
import OAI.NumberTheory.Langlands.RawPP.Closed.RankClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

/-!
# Generating complete palettes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections.Packet

/-- Variables generate a palette (or unnormalized predicate system)
by PP terms and metric closure. -/
def Loads {V : Mat → Type} (S : RankPP Mat)
    (f : ∀ {k}, V k → S.pred k) : Prop :=
  ∀ k, DenseRange (fun t : PPTerm V k => t.eval f)

variable {V : Mat → Type} {S T : RankPP Mat}
variable {f : ∀ {k}, V k → S.pred k} {g : ∀ {k}, V k → T.pred k}
variable {c : ℝ}

def Tempo (j : S.Hom T) (c : ℝ) : Prop :=
  ∀ ⦃k⦄ (x : S.pred k), rk (j x) = rk x * c

lemma Tempo.dist {j : S.Hom T} (h : Tempo j c) {k} (x y : S.pred k) :
    dist (j x) (j y) = dist x y * c := by
  rw [mul_comm]
  apply RawPP.Hom.dist_app_of_scaling (S := S) (T := T) _ x y
  exact fun _ x => (h x).trans (mul_comm _ _)

lemma Tempo.continuous {j : S.Hom T} (h : Tempo j c) {k} :
    Continuous (fun x : S.pred k => j x) := by
  let n : NNReal := ⟨|c|, abs_nonneg _⟩
  refine (LipschitzWith.of_dist_le_mul (K := n) fun x y => ?_).continuous
  rw [h.dist,mul_comm]
  exact mul_le_mul_of_nonneg_right (le_abs_self c) dist_nonneg

lemma _root_.OAI.NumberTheory.Langlands.RankPP.Emb.tempo (j : S.Emb T) : Tempo j.toHom 1 := by
  intro k x
  rw [mul_one]
  exact j.len_app _

lemma _root_.OAI.NumberTheory.Langlands.RankPP.Emb.cont_app (j : S.Emb T) {k} :
    Continuous (fun x : S.pred k => j x) := j.tempo.continuous

namespace Loads

lemma of_surj (h : ∀ k, Function.Surjective (fun a : V k => f a)) : Loads S f := by
  intro k
  apply Function.Surjective.denseRange
  intro x
  obtain ⟨a,rfl⟩ := h k x
  exact ⟨.var a,rfl⟩

lemma of_rename (p : Loads S f) {U : Mat → Type} (e : ∀ {k}, U k → S.pred k)
    (ρ : ∀ {k}, V k → U k) (h : ∀ {k} (a : V k), e (ρ a) = f a) : Loads S e := by
  intro k
  refine (p k).mono ?_
  rintro _ ⟨t,rfl⟩
  exact ⟨t.rename ρ, by simp [PPTerm.eval_rename, h]⟩

lemma closed (p : Loads S f) {k} {P : S.pred k → Prop} (c : IsClosed {x | P x})
    (d : ∀ t : PPTerm V k, P (t.eval f)) (x : S.pred k) : P x :=
  (p k).induction_on x c d

lemma unique (p : Loads S f) (j k : S.Emb T) (h : ∀ {a} (v : V a), j (f v) = k (f v)) :
    j = k := by
  apply RankPP.Emb.ext
  intro a
  apply p.closed (isClosed_eq j.cont_app k.cont_app)
  intro t
  simp only [j.toHom.app_eval_term,k.toHom.app_eval_term,h]

lemma extend (p : Loads S f) (T : RankPP Mat) [T.Complete]
    (g : ∀ {k}, V k → T.pred k) (hc : 0 ≤ c)
    (rate : ∀ {k} (t : PPTerm V k), rk (t.eval g) = rk (t.eval f) * c) :
    ∃ j : S.Hom T, Tempo j c ∧ ∀ {k} (a : V k), j (f a) = g a := by
  have eq {k} (s t : PPTerm V k) (h : s.eval f = t.eval f) : s.eval g = t.eval g := by
    have hz := rate (s.inf t)
    rw [PPTerm.eval,PPTerm.eval,h,inf_idem] at hz
    exact (eq_of_le_of_rk_ge inf_le_left (by rw [rate s,h,hz])).symm.trans
      (eq_of_le_of_rk_ge inf_le_right (by rw [rate t,hz]))
  let U := PPTerm.gen f
  let u : U.rankPP.Hom T := PPTerm.liftGen f g eq
  have tempo {k} (x : U.rankPP.pred k) : T.len (u x) = c * U.rankPP.len x := by
    obtain ⟨t,hx⟩ := x.property
    have e : u x = t.eval g := PPTerm.liftGen_eq _ _ _ _ _ hx
    rw [e,mul_comm]
    have r := rate t
    rw [hx] at r
    exact r
  have hd (k) : DenseRange (fun x : U.rankPP.pred k => U.emb x) := by
    refine (p k).mono ?_
    rintro _ ⟨t,rfl⟩
    exact ⟨⟨_,PPTerm.eval_mem_gen _ t⟩,rfl⟩
  obtain ⟨j,s,e⟩ := RawPP.Hom.extend_dense (i := U.emb.toHom)
    (S := U.rankPP) (T := S) (V := T) (f := u)
    (fun _ => U.emb.len_app) hd hc (fun _ => tempo)
  refine ⟨j,fun {_} x => (s x).trans (mul_comm _ _), fun {k} a => ?_⟩
  exact (e (PPTerm.genVar f a)).trans (PPTerm.liftGen_genVar _ _ _ _)

lemma emb (p : Loads S f) (T : RankPP Mat) [T.Complete]
    (g : ∀ {k}, V k → T.pred k)
    (rank : ∀ {k} (t : PPTerm V k), rk (t.eval g) = rk (t.eval f)) :
    ∃ j : S.Emb T, ∀ {k} (a : V k), j (f a) = g a := by
  obtain ⟨j,s,e⟩ := p.extend T g zero_le_one (by intros; rw [mul_one,rank])
  exact ⟨⟨j, fun x => (s x).trans (mul_one _)⟩, e⟩

end Loads

/-- A palette with specified generators. -/
structure Lode (V : Mat → Type) extends Palette where
  var {k} : V k → toPalette.pred k
  loads : Loads toPalette var

namespace Lode

def term (A : Lode V) {k} (t : PPTerm V k) : A.pred k :=
  t.eval A.var

lemma exists_of (S : RankPP Mat) [S.Complete]
    (f : ∀ {k}, V k → S.pred k) (one : rk (⊤ : S.pred Mat.one) = 1) :
    ∃ A : Lode V, ∀ {k} (t : PPTerm V k), rk (A.term t) = rk (t.eval f) := by
  let U := PPTerm.gen f
  let Z := U.rankClosure
  let P : Palette := {
    toRankPP := Z.rankPP
    complete := U.rankClosure_complete
    len_one := one
  }
  let g : ∀ {k}, V k → P.pred k :=
    fun a => ⟨f a, (U.mem_rankClosure _).mpr (subset_closure (PPTerm.mem_gen _ _))⟩
  let i : P.Emb S := Z.emb
  have e {k} (t : PPTerm V k) : i (t.eval g) = t.eval f :=
    i.toHom.app_eval_term g t
  have loads : Loads P g := by
    intro k x
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨y,hy,d⟩ := Metric.mem_closure_iff.mp
      ((U.mem_rankClosure (i x)).mp x.property) ε hε
    obtain ⟨t,rfl⟩ := hy
    exact ⟨_,⟨t,rfl⟩,by rw [← i.dist_app,e]; exact d⟩
  refine ⟨⟨P,g,loads⟩,fun {k} t => ?_⟩
  rw [← e t, i.rk_app]
  rfl

lemma embed (A : Lode V) {W : Mat → Type} (B : Lode W)
    (ρ : ∀ {k}, V k → W k)
    (h : ∀ {k} (t : PPTerm V k), rk (B.term (t.rename ρ)) = rk (A.term t)) :
    ∃ j : A.Emb B.toRankPP, ∀ {k} (t : PPTerm V k),
      j (A.term t) = B.term (t.rename ρ) := by
  unfold term at *
  simp_rw [PPTerm.eval_rename] at *
  obtain ⟨j,e⟩ := A.loads.emb B.toRankPP _ h
  exact ⟨j,fun t => by rw [j.toHom.app_eval_term]; simp_rw [e]⟩

lemma interpret (A : Lode V) (T : RankPP Mat) [T.Complete]
    (g : ∀ {k}, V k → T.pred k) (hc : 0 ≤ c)
    (rate : ∀ {k} (t : PPTerm V k), rk (t.eval g) = rk (A.term t) * c) :
    ∃ j : A.Hom T, Tempo j c ∧ ∀ {k} (t : PPTerm V k), j (A.term t) = t.eval g := by
  obtain ⟨j,v,e⟩ := A.loads.extend T g hc rate
  exact ⟨j,v,fun t => by rw [term,j.app_eval_term]; simp_rw [e]⟩

end Lode

end OAI.NumberTheory.Langlands.GaloisReciprocity

/-!
# Physical rank palettes
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Arith Packet

variable {R : Arith}

/-- Physical generic palette on one bundle. -/
def grayPP (A : R.Bundle) : RankPP Mat := A.genArrays.rankPP

instance gray_complete (A : R.Bundle) [Coherent R] : (grayPP A).Complete := by
  constructor
  intro k
  change CompleteSpace (Sb (A.genArrays k))
  infer_instance

/-- Physical reduction palette. Degree rank. -/
def redPPView (v : R.Place) (a b : ℝ) (A : R.Bundle) : RankPP Mat where
  toPP := v.arrayPP a b A
  len := (v.redArrays a b A).subLength R.deg (by intro _ _ _ _ _ _ h; exact R.deg_exact h)
  strict := fun k _ _ h =>
    R.deg_strictMono (X := v.reduce a b (A.array k).obj) h

instance red_complete [Complete R] (v : R.Place) (a b : ℝ) (A : R.Bundle) :
    (redPPView v a b A).Complete := by
  constructor
  intro k
  change CompleteSpace (Sb (v.reduce a b (A.array k).obj))
  infer_instance

variable {P : PrimePlaces R}

lemma gray_one (A : R.Bundle) : rk (⊤ : (grayPP A).pred Mat.one) = A.rank :=
  (len _).sb_top A.gen

lemma len_rk (h : P.Valid) (p) (X : R.C) [IsTorsion X] (x : Sb X) :
    (P.place p).len x.obj = rk x := by
  rw [Place.len,h.weight trivial,div_one]
  rfl

lemma rank_red (h : P.Valid) (p a b) (A : R.Bundle) :
    rk (⊤ : Sb (P.reduce p a b A.obj)) = width a b * A.rank := by
  rw [rk_sb_top, PrimePlaces.reduce, Place.deg_reduce, h.weight trivial, A.rank_eq_rk, one_mul]

lemma red_one (h : P.Valid) (p a b) (A : R.Bundle) :
    rk (⊤ : (redPPView (P.place p) a b A).pred Mat.one) = width a b * A.rank :=
  rank_red h p a b A

lemma red_rank_zero (h : P.Valid) (p) {a b} (le : b ≤ a) (A : R.Bundle)
    (x : Sb (P.reduce p a b A.obj)) :
    rk x = 0 := by
  have lo : rk (⊥ : Sb (P.reduce p a b A.obj)) ≤ rk x := rk_mono bot_le
  have hi : rk x ≤ rk (⊤ : Sb (P.reduce p a b A.obj)) := rk_mono le_top
  rw [rk_sb_bot] at lo
  rw [rank_red h,width,max_eq_right (sub_nonpos.mpr le),zero_mul] at hi
  exact hi.antisymm lo

variable {L : ℝ} {T : ETape P L} {t : Terrain} {D : Desk t} {σ : Roster}

/-- Wheel is generated by pitches. -/
def Desk.Spokes (D : Desk t) : Prop :=
  ∀ p, Loads (V := D.roster.Local) (D.wheel p) (fun x => D.read p x.1 x.2)

namespace Spell

/-- The spell generates its target palettes. -/
structure Fills (d : Spell σ D) : Prop where
  v : Loads D.F d.v
  s : Loads D.S d.s
  h : Loads D.H d.h
  wheel (p) : Loads (D.wheel p) (d.pitched p)

lemma Fills.spokes {d : Spell σ D} (h : d.Fills) : D.Spokes :=
  fun p => (h.wheel p).of_rename _ (fun x => (x.1,d.s x.2)) (fun _ => rfl)

def map (d : Spell σ D) : σ.Map D.roster where
  v := d.v
  s := d.s
  h := d.h
  v_sv := d.sv
  s_hs := d.hs

def self (D : Desk t) : Spell D.roster D where
  v x := x
  s x := x
  h x := x
  sv _ := rfl
  hs _ := rfl

end Spell

namespace Recital

/-- Switch reflection too. -/
structure Strict (s : Recital D T) : Prop extends s.Laws where
  reflect {p i} {u v : D.S.Single} {x : D.F.Single} :
    IsCompl u v → s.paint.Split .full p i u v x → D.Switch p i u v x

/-- Spell the generating paint. -/
def bySpell (s : Recital D T) (d : Spell σ D) : Paint σ t T := s.paint.pull d.map

lemma bySpell_gen (s : Recital D T) (d : Spell σ D) (X w) {k}
    (e : PPTerm σ.V k) :
    (s.bySpell d).gen X w e = s.glyph (d.gen e) X w :=
  ((s.generic X w).app_eval_term d.v e).symm

lemma bySpell_joint (s : Recital D T) (d : Spell σ D) (X w p a b) {k}
    (e : PPTerm σ.Local k) :
    (s.bySpell d).joint X w p a b e = s.joint p (d.joint p e) X w a b :=
  ((s.localAt p X w a b).app_eval_term (d.pitched p) e).symm

variable {s : Recital D T}

/-- Normalized rank-preservation in physical rank palettes. -/
structure Rhythm (s : Recital D T) : Prop where
  generic (X : t.Frame L) (w) :
    Tempo (T := grayPP (T.S X w)) (s.generic X w) (T.mult * X.val.mass)
  joint (p X w a b) :
    Tempo (T := redPPView _ _ _ _) (s.localAt p X w a b)
      (width a b * (T.mult * X.val.mass))

lemma Laws.rhythm (h : s.Laws) (H : P.Valid) : s.Rhythm := by
  constructor
  · intro X w k x
    exact h.rank x X w
  · intro p X w a b k x
    change rk (s.joint p x X w a b) = _
    rcases le_total a b with l|l
    · rw [← len_rk H p,h.length _ _ _ _ l,width,max_eq_left (sub_nonneg.mpr l)]
    · rw [red_rank_zero H _ l,width,max_eq_right (sub_nonpos.mpr l),zero_mul,mul_zero]

lemma Rhythm.length (h : s.Rhythm) (H : P.Valid) (p) {k} (x : (D.wheel p).pred k)
    (X w) {a b} (l : a ≤ b) :
    (P.place p).len (s.joint p x X w a b).obj =
      rk x * ((b-a) * (T.mult * X.val.mass)) := by
  rw [len_rk H,← show width a b = b - a by rw [width,max_eq_left (sub_nonneg.mpr l)]]
  exact h.joint _ _ _ _ _ _

lemma Rhythm.cont_glyph (h : s.Rhythm) {k} (X w) :
    Continuous (fun x : D.F.pred k => s.glyph x X w) :=
  (h.generic X w).continuous (k := k)

lemma Rhythm.cont_joint (h : s.Rhythm) (p) {k} (X w a b) :
    Continuous (fun x : (D.wheel p).pred k => s.joint p x X w a b) :=
  (h.joint p X w a b).continuous (k := k)

lemma Rhythm.dist_glyph (h : s.Rhythm) {k} (x y : D.F.pred k) (X w) :
    dist (s.glyph x X w) (s.glyph y X w) =
    dist x y * (T.mult * X.val.mass) :=
  (h.generic X w).dist x y

end Recital

end OAI.NumberTheory.Langlands.GaloisReciprocity
