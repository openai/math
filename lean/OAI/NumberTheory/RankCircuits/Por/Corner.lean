/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Split

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo


open HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {P : Board G}
variable {X W S T R N : C.Obj}

/-- Price of a slice of `U` through `l` and not through `j`. -/
def slice (l : X ⟶ₕ N) (j : X ⟶ₕ W) (U : X.Sub) : G.R :=
  (l.image (U ⊓ j.ker)).dim

lemma slice_eq (l : X ⟶ₕ N) (j : X ⟶ₕ W) (U : X.Sub) :
    slice l j U = (l.image U).dim - (j.image U).dim + (j.image (U ⊓ l.ker)).dim := by
  rw [slice,dim_push,dim_push,dim_push,dim_push,
    show U ⊓ j.ker ⊓ l.ker = U ⊓ l.ker ⊓ j.ker by ac_rfl]
  ring

lemma slice_inc {l : X ⟶ₕ N} {j : X ⟶ₕ W} {s : X ⟶ₕ S}
    (h : l.ker ⊓ j.ker ≤ s.ker) {U V : X.Sub} (k : U ≤ V) :
    slice s j V - slice s j U ≤ slice l j V - slice l j U := by
  have n : (U ⊓ j.ker ⊓ s.ker).leak l.ker ≤ (V ⊓ j.ker ⊓ s.ker).leak l.ker :=
    Sub.leak_mono_left (inf_le_inf_right _ (inf_le_inf_right _ k)) _

  have e (U : X.Sub) : U ⊓ j.ker ⊓ s.ker ⊓ l.ker = U ⊓ j.ker ⊓ l.ker := by
    have a : U ⊓ j.ker ⊓ l.ker ≤ s.ker :=
      (le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans h
    rw [← inf_of_le_left a]; ac_rfl
  rw [Sub.leak,Sub.leak,e,e] at n
  simp only [slice,dim_push]
  linear_combination n

variable {l : X ⟶ₕ N} {d : N ⟶ₕ R} {j : X ⟶ₕ W}
variable {s : X ⟶ₕ S} {k : W ⟶ₕ T}

lemma slice_upper (kern : j.ker ≤ (d.comp l).ker) (U : X.Sub) :
    slice l j U ≤ (l.image U).dim - ((d.comp l).image U).dim := by
  rw [Hom.image_comp, dim_push d, sub_sub_cancel]
  apply Sub.dim_mono
  refine le_inf (l.image_mono inf_le_left) ?_
  rw [l.image_le,← d.preimage_bot,← Hom.preimage_comp,Hom.preimage_bot]
  exact inf_le_right.trans kern


lemma slice_upper_baseline {U : X.Sub}
    (dia : l.image U ⊓ d.ker ⊆ₐ[P.g] l.image (U ⊓ j.ker)) :
    (l.image U).dim - ((d.comp l).image U).dim ≤ₐ[P.prec] slice l j U := by
  rw [Hom.image_comp,dim_push d,sub_sub_cancel]
  exact P.dim_le dia

variable [C.Rolls]

lemma tail_push (j : X ⟶ₕ W) {t} (tail : k.ker = W.rollKer t) (U) :
    ((k.comp j).image U).dim = (j.image (U.roll t)).dim := by
  rw [j.image_roll,Hom.image_comp,dim_push k,tail,Sub.dim_roll]

lemma slice_lower (j : X ⟶ₕ W) {t} (head : X.rollIm t ≤ s.ker)
    (tail : k.ker = W.rollKer t) (U) :
    (s.image U).dim - (j.image U).dim + ((k.comp j).image U).dim ≤ slice s j U := by
  rw [slice_eq,tail_push _ tail]
  gcongr
  exact Sub.dim_mono (j.image_mono (le_inf (Sub.roll_le_self ..)
    ((Sub.roll_le_rollIm ..).trans head)))

lemma slice_lower_baseline (j : X ⟶ₕ W) {t} (tail : k.ker = W.rollKer t)
    {U} (exact_cut : U ⊓ s.ker ≤ U.roll t) :
    slice s j U ≤ (s.image U).dim - (j.image U).dim + ((k.comp j).image U).dim := by
  rw [slice_eq,tail_push _ tail]
  gcongr
  exact Sub.dim_mono (j.image_mono exact_cut)

variable {a : Body P X} {b : Body P W} {q : Body P S} {r : Body P T}
variable {n : Body P N} {m : Body P R}

/-- Node-price increment from one (depth-head) slice of the
width increment. Bodies and maps:

* n → m : nodes thick → thin
* a → b : thick long bar → thin long bar
* q : thick depth-head bar
* r : thin depth-tail bar
-/
lemma increment (z : Bridge a n l) (mn : Bridge n m d)
    (w : Bridge a b j) (v : Bridge a q s) (y : Bridge b r k)
    (kern : j.ker ≤ (d.comp l).ker)
    (small : l.ker ⊓ j.ker ≤ s.ker)
    (dia : ∀ x, l.image (a.base.cut x) ⊓ d.ker ⊆ₐ[P.g] l.image ((a.base.cut x) ⊓ j.ker))
    (t) (head : X.rollIm t ≤ s.ker)
    (exact_cut : ∀ x, a.base.cut x ⊓ s.ker ≤ (a.base.cut x).roll t)
    (tail : k.ker = W.rollKer t)
    (ha : a.Ready) {f} (p : PL f) (nn : 0 ≤ f) :
    q.price f - b.price f + r.price f ≤ n.price f - m.price f := by
  obtain ⟨A,h,e,fit,_⟩ := a.witness_nn ha p nn
  suffices q.price f + r.price f + m.price f ≤ n.price f + b.price f by linarith
  apply (((v.gain h fit).add ((y.comp w).gain h fit)).add ((mn.comp z).gain h fit)).le
    ((z.gain h fit).add (w.gain h fit))
  intro x
  trop only [slice_inc small (e x),slice_upper kern (A.cut x),slice_upper_baseline (dia x),
    slice_lower j head tail (A.cut x),slice_lower_baseline j tail (exact_cut x)]
