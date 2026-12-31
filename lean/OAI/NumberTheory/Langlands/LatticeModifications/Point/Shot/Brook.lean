module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Casting
public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Terms
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayBasic

/-!
# Camera-compatible detector criteria

Hazy masks; guard images by single rings (per bank); earn prices
given sparse tests, low or high as appropriate.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Shot

open Rates Supply EN
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] {f : Face} {m : Micro} {w : Stock m}
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p} {y : ℕ → S.QuakeShape}
  {T : Terrain l y}
  (q : Shot S f w) (c : T.Center f) (b : Band S.chassis q.R)

abbrev cloud (i) := (q.net i).net b o.choir q.g i c
abbrev energy (q : Shot S f w) (b : Band S.chassis q.R) (o : Outpost B) (i) :=
  b.energy o.choir m q.g (some i)

variable (d L : ℝ)

structure Ready : Prop where
  hot (i) : (q.net i).Hot q.g i c L
  energy (i j) : ((q.cloud c b i).ray j).energy m = q.energy b o i
  detects (i) : Detects o.vox m d (q.energy b o i) (L := b.bank B.rates q.g (some i))

structure Fine : Prop extends q.Ready c b d L where
  fits (i) : (q.cloud c b i).Fits m (q.energy b o i)
  sparse (i) : (q.cloud c b i).Sparse m (q.energy b o i) (1/d^10)


/-- Guarding one track. -/
structure Drowns (u H : ℝ) (x : w.Songs S.chassis o.p) : Prop extends q.Ready c b d L where
  test : q.hire.Testable o.vox L x
  counter : Counter d u H
  width : 0 ≤ H
  credit : ∃ a : q.g.Color → ℝ,
    H + u/d ≤ ∑ i, a i ∧ ∀ i, a i ≤ 0 ∨ ∃ j, Rings m d u
      (b.echo o.choir q.g (q.hire.film x) (some i)) ((q.cloud c b i).ray j)
      ((q.net i).loss j - 2/d^10) (a i)

variable {q c b d L} {u H : ℝ}

lemma Drowns.hides {x k} (h : q.Drowns c b d L u H x) (hz : q.Hazy c b d L k) :
    ∃ a : q.g.Color → ℝ, H + u/d ≤ ∑ i, a i ∧ ∀ i, Hides o.vox m d u H
     (q.energy b o i) (k i) (b.echo o.choir q.g (q.hire.film x) (some i)) (a i) := by
  obtain ⟨a,hi,g⟩ := h.credit
  refine ⟨a,hi, fun i => ?_⟩
  rcases g i with r | ⟨j,r⟩
  · exact .inl r
  exact (h.detects i).hides h.width (h.energy i j) ((hz i (h.hot i)).witness j) r

lemma Fine.haze {k} (h : q.Fine c b d L) (hz : q.Hazy c b d L k) (width : 0 ≤ H) (i) :
    Haze o.vox m d H (q.energy b o i) (k i) (q.cloud c b i) :=
  (h.detects i).haze width (h.fits i) (h.sparse i) (hz i (h.hot i))

variable {t : Tuner} {a : Optic o S w}

lemma Drowns.raw {x} (h : q.Drowns c (q.hire.raw t S.chassis) (rawCap m) m.coarse u H x)
    (act : (Request.raw q).Acts t c a) :
    rk (Optic.image a H x) ≤ w.toll u := by
  obtain ⟨M,p,k,l,rfl,hz⟩ := act
  have v := l.coverage k h.counter h.test (l := H) (.inr (h.hides hz))
  rw [spend_killed (killed_win ..),gap_eq,sup_bot_eq,Sb.rk_bot,sub_zero] at v
  exact v

lemma Drowns.heat {x s e} (h : q.Drowns c (q.setup s e B t).band (cap s) (body s) u H x)
    (act : (Request.heat q s e).Acts t c a) :
    rk (Optic.image a H x) ≤ w.toll u := by
  obtain ⟨M,l,rfl,hz⟩ := act
  have v := l.coverage h.counter h.test (l := H) (.inr (h.hides hz))
  rw [spend_killed (killed_win ..),gap_eq,sup_bot_eq,Sb.rk_bot,sub_zero] at v
  exact v

/-- Low terms: fees via test fitting the same net on each color. -/
lemma Fine.raw {Z : Type} {x : Z → w.Songs S.chassis o.p}
    {claim : Z → ℝ → ℝ → Prop}
    (h : q.Fine c (q.hire.raw t S.chassis) (rawCap m) m.coarse)
    (c0 : Counter (rawCap m) u H) (w0 : 0 ≤ H)
    {tests : (q.hire.raw t S.chassis).Tests o.choir q.g}
    (fit : (q.hire.raw t S.chassis).TestsFit o.choir m (rawCap m) u tests)
    (net : ∀ i, (tests (some i)).net = q.cloud c _ i)
    (fees : ∀ z lo hi, claim z lo hi → q.hire.Testable o.vox m.coarse (x z) ∧
      (q.hire.raw t S.chassis).Fees o.choir m (rawCap m) u H tests (q.hire.film (x z)) lo hi)
    (act : (Request.raw q).Acts t c a) :
    Insertion.Terms (fun z => Optic.image a H (x z)) 1 H w.target (w.toll u) claim := by
  obtain ⟨M,p,k,g,rfl,hz⟩ := act
  intro s lo hi ok
  simp only [one_mul]
  exact g.low k c0 fit (fun i => by rw [net]; exact h.haze hz w0 i)
    (fun _ => (fees _ _ _ (ok _)).1) (fun _ => (fees _ _ _ (ok _)).2)

lemma Fine.heat {Z : Type} {x : Z → w.Songs S.chassis o.p}
    {claim : Z → ℝ → ℝ → Prop} {s e}
    (h : q.Fine c (q.setup s e B t).band (cap s) (body s))
    (c0 : Counter (cap s) u H) (w0 : 0 ≤ H)
    {P : q.R.Plan q.g} (fit : P.Fits e s u)
    {sw : q.R.Swatches S.chassis}
    (repels : ∀ i j, (q.setup s e B t).Repels o.choir u H P sw i
      ((q.cloud c (q.setup s e B t).band i).ray j) ((q.net i).loss j))
    (fees : ∀ z lo hi, claim z lo hi → q.hire.Testable o.vox (body s) (x z) ∧
      (q.setup s e B t).Rehearses o.choir u H P sw (q.hire.film (x z)) lo hi)
    (act : (Request.heat q s e).Acts t c a) :
    Insertion.Terms (fun z => Optic.image a H (x z)) 1 H w.target (w.toll u) claim := by
  obtain ⟨M,g,rfl,hz⟩ := act
  intro s lo hi ok
  simp only [one_mul]
  exact g.high c0 fit (fun i => ⟨_,h.fits i,h.haze hz w0 i,repels i⟩)
    (fun _ => (fees _ _ _ (ok _)).1) (fun _ => (fees _ _ _ (ok _)).2)
