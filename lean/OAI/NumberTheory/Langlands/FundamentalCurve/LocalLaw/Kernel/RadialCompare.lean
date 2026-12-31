module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.StateOps
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Preserve

/-!
# Convex comparison on arbitrary state products
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel

open Set Filter Topology _root_.MeasureTheory

attribute [local irreducible] score

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {K : Kernel D G} {E : Experiments D}

variable {I : Type}

abbrev readout (K : Kernel D G) (z : I → ℝ) (i j : I) (f : D → ℝ) (u : I → G) :=
  K.score (z i) (z j) f (u i) (u j)

inductive Obs (K : Kernel D G) (x y z : I → ℝ) (t : ℝ) :
    Observables (I → G) (I → G) (I → G)
  | score (s i j f) : i ≠ j → scoreRule x y z t s i j f →
    Obs K x y z t (s • K.readout x i j f) (s • K.readout y i j f) (s • K.readout z i j f)

namespace Good

variable (H : K.Good E)

private abbrev price (x : I → ℝ) (s : Finset I) (i : s) := x i
private abbrev edges (E : Experiments D) (x : I → ℝ) (s : Finset I) :=
  E.atPrice (price x s)

private def Rel (K : Kernel D G) (E : Experiments D) (x : I → ℝ) (s : Finset I)
    (f : (I → G) → ℝ) (g : (edges E x s).space → ℝ) :=
  Continuous f ∧ ∀ (u : I → G) ω,
    (∀ p : Probe D (price x s), K.read p (fun i => u i) = (edges E x s).read p ω) →
    f u = g ω

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] in
private lemma Rel.add {x : I → ℝ} {s f f' g g'} (r : Rel K E x s f g) (r' : Rel K E x s f' g') :
    Rel K E x s (f + f') (g + g') :=
  ⟨r.1.add r'.1, fun u ω h => congrArg₂ (· + ·) (r.2 u ω h) (r'.2 u ω h)⟩

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] in
private lemma Rel.mul {x : I → ℝ} {s f g} (r : Rel K E x s f g) (a) :
    Rel K E x s (fun u => a * f u) (fun ω => a * g ω) :=
  ⟨continuous_const.mul r.1, fun u ω h => congrArg (a * ·) (r.2 u ω h)⟩

include H

private lemma rel_score (x : I → ℝ) (hx : ∀ i, 0 < x i) (s : Finset I) {i j : s}
    (hij : i ≠ j) {f : D → ℝ} (hf : NTest (allowed (x i) (x j)) f) (a : ℝ) :
    Rel K E x s (a • K.readout x i j f) (a • (edges E x s).score i j f) :=
  ⟨continuous_const.smul
    (H.cont (hx _) (hx _) hf (continuous_apply _) (continuous_apply _)),
    fun _ _ h => congrArg (a • ·) (h ⟨i, j, f, hij, hf⟩)⟩

private lemma localize (x y z : I → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hz : ∀ i, 0 < z i) {t : ℝ} {a b c}
    (h : ObsCone t (K.Obs x y z t) a b c) :
    ∀ᶠ s : Finset I in atTop, ∃ f g h,
      ObsCone t ((edges E x s).Obs (edges E y s) (edges E z s)
        (scoreRule (price x s) (price y s) (price z s) t)) f g h ∧
      Rel K E x s a f ∧ Rel K E y s b g ∧ Rel K E z s c h := by
  classical
  induction h with
  | basic hh =>
    cases hh with
    | score a i j f hij he =>
      filter_upwards [eventually_finset_mem_atTop i, eventually_finset_mem_atTop j]
        with s hi hj
      have hne : (⟨i,hi⟩ : s) ≠ ⟨j,hj⟩ := fun h => hij (congrArg Subtype.val h)
      exact ⟨_,_,_, .basic (.score a _ _ f hne he), H.rel_score x hx s hne he.1 a,
        H.rel_score y hy s hne he.2.1 a, H.rel_score z hz s hne he.2.2.1 a⟩
  | aff a b =>
    refine Eventually.of_forall fun _ => ⟨_,_,_, .aff a b, ?_, ?_, ?_⟩
    all_goals exact ⟨continuous_const,fun _ _ _ => rfl⟩
  | add _ _ ih jh =>
    filter_upwards [ih,jh] with _ ⟨_,_,_,p,f,g,h⟩ ⟨_,_,_,p',f',g',h'⟩
    exact ⟨_,_,_,p.add p',f.add f',g.add g',h.add h'⟩
  | smul ha _ ih =>
    filter_upwards [ih] with _ ⟨_,_,_,p,f,g,h⟩
    exact ⟨_,_,_,.smul ha p,f.mul _,g.mul _,h.mul _⟩

variable [T2Space G]

open Finset (univ_nonempty)

private lemma rel_sup (x : I → ℝ) (hx : ∀ i, 0 < x i) (s : Finset I)
    {ι : Type} [Fintype ι] [Nonempty ι] {f : ι → (I → G) → ℝ}
    {g : ι → (edges E x s).space → ℝ} (h : ∀ i, Rel K E x s (f i) (g i)) :
    (Haar (I → G)).expect (Finset.univ.sup' univ_nonempty f) =
      (edges E x s).mean.expect (Finset.univ.sup' univ_nonempty g) := by
  have hs (i) : 0 < price x s i := hx i
  apply (H.calls_more _ hs ⟨Subtype.val,Subtype.val_injective⟩).upgrade
    (fun p => (H.cread _ hs p).comp (continuous_pi fun i => continuous_apply i.val))
    (H.ord.good _ hs).continuous (full_haar _) (edges E x s).full
  · exact Continuous.finset_sup' _ (fun i _ => (h i).1)
  · intro u ω hh
    simp only [Finset.sup'_apply, fun i => (h i).2 u ω hh]

lemma maxConvex (x y z : I → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hz : ∀ i, 0 < z i) (t : ℝ) (ht : t ∈ Ioo 0 1)
    (h : ∀ i, y i = (1-t) * x i + t * z i) :
    MaxConvex (Haar (I → G)).expect (Haar (I → G)).expect (Haar (I → G)).expect t
      (K.Obs x y z t) := by
  classical
  intro ι _ _ a b c happ
  obtain ⟨s,hs⟩ := (eventually_all.mpr fun i => H.localize x y z hx hy hz (happ i)).exists
  choose f g d cone rf rg rd using hs
  rw [H.rel_sup x hx s rf, H.rel_sup y hy s rg, H.rel_sup z hz s rd]
  exact H.ord.comparison (price x s) (price y s) (price z s)
    (fun i => hx i) (fun i => hy i) (fun i => hz i) t ht (fun i => h i) f g d cone

end Good

open Comparison

section
variable {X : Type} [TopologicalSpace X] (C : Comparison X X X)

private abbrev scaled (a b : ℝ) (f : X → ℝ) :=
  triple (a • f) f (b • f)

private lemma scaled_slack (hl : C.left = C.mid) (hr : C.right = C.mid)
    {a b : ℝ} (w : (1-C.t)*a + C.t*b = 1) (f : X → ℝ) :
    C.slack (scaled a b f) = 0 := by
  rw [slack_eq, hl, hr]
  change (1-C.t) * C.mid.expect (fun x => a * f x) +
    C.t * C.mid.expect (fun x => b * f x) - C.mid.expect f = 0
  rw [Mean.expect_const_mul, Mean.expect_const_mul, ← mul_assoc, ← mul_assoc C.t,
    ← add_mul, w, one_mul, sub_self]

private lemma scaled_keep {x : X} (P : C.Plan x)
    (hl : C.left = C.mid) (hr : C.right = C.mid)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w : (1-C.t)*a + C.t*b = 1)
    (f : X → ℝ) (hf : C.Tilt (-scaled a b f)) :
    (∀ y ∈ P.L.support, f y = f x) ∧ (∀ y ∈ P.R.support, f y = f x) := by
  let g z := f x - f z
  have hg : C.Tilt (scaled a b g) := by
    have h : scaled a b g = C.aff (a*f x) (b*f x) + -scaled a b f := by
      ext (z|z|z) <;>
        simp only [scaled,aff,triple,Sum.elim_inl,Sum.elim_inr,
          Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,g,mul_sub]
      · rfl
      · rw [← mul_assoc, ← mul_assoc C.t, ← add_mul, w, one_mul, sub_eq_add_neg]
      · rfl
    rw [h]; exact (C.basic_aff _ _).tilt.add hf
  have e : scaled a b g ⊔ 0 = scaled a b (fun z => max (g z) 0) := by
    ext (z|z|z)
    · exact ((mul_max_of_nonneg _ _ ha.le).trans (by rw [mul_zero]; rfl)).symm
    · rfl
    · exact ((mul_max_of_nonneg _ _ hb.le).trans (by rw [mul_zero]; rfl)).symm
  obtain ⟨l,r⟩ := P.keep_zero (hg.mark (scaled_slack C hl hr w g))
    (by rw [e]; exact scaled_slack C hl hr w _) (sub_self _)
  exact ⟨fun y hy => (sub_eq_zero.mp (eq_zero_of_ne_zero_of_mul_left_eq_zero ha.ne' (l y hy))).symm,
    fun y hy => (sub_eq_zero.mp (eq_zero_of_ne_zero_of_mul_left_eq_zero hb.ne' (r y hy))).symm⟩

end

variable [T2Space G]

lemma Good.move (H : K.Good E) (y : I → ℝ) (hy : ∀ i, 0 < y i)
    (a b : I → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (t : ℝ) (ht : t ∈ Ioo 0 1) (w : ∀ i, (1-t)*a i + t*b i = 1) (u : I → G) :
    ∃ L R : Mean (I → G),
    (∀ i j, i ≠ j → ∀ f,
      NTest (allowed (a i * y i) (a j * y j)) f →
      NTest (allowed (y i) (y j)) f →
      NTest (allowed (b i * y i) (b j * y j)) f →
      (1-t) * L.expect (K.readout (a * y) i j f) +
        t * R.expect (K.readout (b * y) i j f) ≤ K.readout y i j f u) ∧
    ∀ v ∈ L.support ∪ R.support, ∀ i j, i ≠ j → a j = a i → b j = b i →
      K.S (y i) (y j) (u i) (u j) = K.S (y i) (y j) (v i) (v j) := by
  let x := a*y
  let z := b*y
  have hx i : 0 < x i := mul_pos (ha _) (hy _)
  have hz i : 0 < z i := mul_pos (hb _) (hy _)
  let C : Comparison (I → G) (I → G) (I → G) := ⟨_,_,_,_,_,ht,
    H.maxConvex x y z hx hy hz t ht fun i => by
      simp only [x,z,Pi.mul_apply, ← mul_assoc, ← add_mul, w,one_mul]⟩
  obtain ⟨P⟩ := C.plan u (by rw [C.mid.full_iff.mp (full_haar _)]; trivial)
  have tilt i j (e : i ≠ j) f (h : NTest (allowed (x i) (x j)) f)
      (k : NTest (allowed (y i) (y j)) f) (l : NTest (allowed (z i) (z j)) f) :=
    C.negative (H.cread x hx ⟨i,j,f,e,h⟩) (H.cread y hy ⟨i,j,f,e,k⟩)
      (H.cread z hz ⟨i,j,f,e,l⟩) (Obs.score (-1) i j f e ⟨h,k,l,.inl (by norm_num)⟩)
  refine ⟨P.L, P.R, fun i j e f h k l => P.expect_le (tilt i j e f h k l),
    fun v hv i j e ea eb => H.ext (hy _) (hy _) fun f hf => ?_⟩
  suffices ht : C.Tilt (-scaled (a i) (b i) (K.readout y i j f)) by
    obtain ⟨l,r⟩ := scaled_keep C P rfl rfl (ha i) (hb i) (w i) (K.readout y i j f) ht
    exact (hv.elim (l v) (r v)).symm
  · have h : NTest (allowed (x i) (x j)) f := by
      simpa only [x, Pi.mul_apply, ea, allowed_scale (ha i).ne'] using hf
    have k : NTest (allowed (z i) (z j)) f := by
      simpa only [z, Pi.mul_apply, eb, allowed_scale (hb i).ne'] using hf
    have p := tilt i j e f h hf k
    unfold read at p
    simpa only [x,z,Pi.mul_apply,ea,eb,H.scale (hy i) (hy j) (ha i) hf,
      H.scale (hy i) (hy j) (hb i) hf] using! p

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel
