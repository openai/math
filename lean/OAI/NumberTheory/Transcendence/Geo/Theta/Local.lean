module

public import OAI.NumberTheory.Transcendence.Geo.Theta.Pencil
public import OAI.NumberTheory.Transcendence.Geo.An.StalkSmooth
import OAI.NumberTheory.Transcendence.Geo.An.Polynomial
public import OAI.NumberTheory.Transcendence.Geo.An.HolDomain
public import Mathlib.Analysis.Analytic.Polynomial
import OAI.NumberTheory.Transcendence.Exponential.Displacement.Interpolation

/-!
# Realizing algebraic analytic germs: smoothing

Take finitely many analytic functions of several variables, algebraic
over a countable field `k`. Pull back to the one-variable analytic local
ring `Disc` via a pencil to a `k`-generic endpoint.
By `pencil_spread` we realize these pullbacks algebraically on a smooth
`k`-algebra `A`, with enough smooth coordinates, and get a solution
`φ : A → Disc`. For any integral holomorphic ring through which the
solution factors, we get equality there of these algebraic functions with
the original germs applied to those variables: both are algebraic over
the variables, they map to the same thing, and the variables remain
algebraically independent after mapping to `Disc`.

This will be applied to the universal analytic local ring at the central
point of Spec `A`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Smoothing

open Analytic HolRing MvPolynomial Filter Topology

variable {k σ H ι : Type} [Field k] [Algebra k ℂ] [Fintype σ]
  [CommRing H] [Algebra ℂ H] [HolRing H]

/-- Algebraic analytic germ with center `c`. -/
structure Germ (k : Type) [Field k] [Algebra k ℂ] (c : σ → ℂ) (f : (σ → ℂ) → ℂ) : Prop where
  analytic : AnalyticAt ℂ f c
  alg : ∃ p : MvPolynomial (Option σ) k, p ≠ 0 ∧
    ∀ᶠ z in 𝓝 c, aeval (Option.elim' (f z) z) p = 0

variable {c : σ → ℂ} {f : (σ → ℂ) → ℂ}

lemma Germ.alg_op (hf : Germ k c f) (b : MvPolynomial σ k →+* H)
    (hb : ∀ r, b (C r) = algebraMap ℂ H (algebraMap k ℂ r))
    (hv : value ∘ (b ∘ X) = c) :
    Alg b (op f (b ∘ X)) := by
  subst c
  let g z := Option.elim' (f z) z
  have ha (i) : AnalyticAt ℂ (fun z => g z i) (value ∘ (b ∘ X)) := by
    cases i
    · exact hf.analytic
    · exact analyticAt_coord _
  have hp (p : MvPolynomial (Option σ) k) :
      AnalyticAt ℂ (fun z => aeval (g z) p) (value ∘ (b ∘ X)) :=
    .aeval_mvPolynomial ha p
  have e (p : MvPolynomial (Option σ) k) :
      Polynomial.eval₂RingHom b (op f (b ∘ X)) (optionEquivLeft k σ p) =
        op (fun z => aeval (g z) p) (b ∘ X) := by
    induction p using MvPolynomial.induction_on with
    | C => simp [op_const, hb]
    | add p q h h' => simp only [map_add, h, h', op_add (hp p) (hp q)]
    | mul_X p i h =>
      simp only [map_mul, aeval_X, h, op_mul (hp p) (ha i)]
      cases i <;> simp [g, op_coord, Function.comp_apply]
  obtain ⟨p,hp,he⟩ := hf.alg
  refine alg_iff.mpr ⟨optionEquivLeft k σ p, by simpa using hp, (e p).trans ?_⟩
  exact (op_congr (g := fun _ => 0) he).trans ((op_const ..).trans (map_zero _))

abbrev Disc := HolOs (0 : ℂ)

lemma disc_parameter : Parameter value (HolOs.parameter 0) :=
  ⟨HolOs.parameter_ne_zero _, HolOs.value_parameter _, HolOs.associated_pow⟩

theorem arc [Finite ι] [Countable k] [CharZero k]
    (f : ι → (σ → ℂ) → ℂ) (hf : ∀ j, Germ k c (f j)) :
    ∃ (A : Type) (_ : CommRing A) (l : k →+* A)
      (y : σ → A) (w : Option σ → A) (a : ι → A) (φ : A →+* Disc),
      (eval₂Hom l w).Smooth ∧
      (∀ (j : σ) (b : k), c j = algebraMap k ℂ b →
        y j = line (w none) (l b) (w (some j))) ∧
      (∀ r, φ (l r) = algebraMap ℂ Disc (algebraMap k ℂ r)) ∧
      (∀ i, value (φ (y i)) = c i) ∧
      ∀ (H : Type) (_ : CommRing H) (_ : Algebra ℂ H) (_ : HolRing H)
        (_ : IsDomain H) (g : A →+* H) (p : Hom H Disc),
        (∀ r, g (l r) = algebraMap ℂ H (algebraMap k ℂ r)) →
        (∀ x, p (g x) = φ x) →
        ∀ j, g (a j) = op (f j) (g ∘ y) := by
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  obtain ⟨e,_,he⟩ := Exponential.Displacement.exists_indep_in k σ Set.not_countable_univ
  let b := pencil (k := k) (HolOs.parameter 0) c e
  have hb r : b (C r) = algebraMap ℂ Disc (algebraMap k ℂ r) := by simp [b,pencil]
  have hv i : value (b (X i)) = c i := by simp [b,pencil,line,HolOs.value_parameter]
  obtain ⟨A,_,y,w,a,φ,hφ,ha,halg,hs,hline⟩ := pencil_spread disc_parameter c e he _
    (fun j => (hf j).alg_op b hb (funext hv))
  have hy x : φ (y x) = b x := DFunLike.congr_fun hφ x
  refine ⟨A,_, y.comp C, y ∘ X, w, a, φ, hs, hline,
    fun r => (hy _).trans (hb r), fun i => (congrArg value (hy _)).trans (hv i), ?_⟩
  intro H _ _ _ _ g p hC hp j
  have he' : p.toRingHom.comp (g.comp y) = b :=
    RingHom.ext fun x => (hp _).trans (hy x)
  have hv' : value ∘ ((g.comp y) ∘ X) = c := funext fun i => by
    dsimp
    rw [← p.value_apply, hp, hy, hv]
  refine ((halg j).map g).eq ((hf j).alg_op (g.comp y) hC hv') p.toRingHom
    (by rw [he']; exact pencil_injective disc_parameter c e he) ?_
  change p (g _) = p (op _ _)
  rw [hp, ha, p.map_op]
  exact congrArg (op (f j)) (funext fun i => (DFunLike.congr_fun he' (X i)).symm)

end OAI.NumberTheory.Transcendence.Smoothing

/-!
# Local algebraic model for algebraic analytic germs
-/

open Topology Filter MvPolynomial

namespace OAI.NumberTheory.Transcendence.Analytic.HolRing.Free

open AlgebraicGeometry

variable {R A : Type} [CommRing R] [CommRing A] {l : R →+* A}

lemma isDomain (h : l.Smooth) (p : A →+* ℂ) : IsDomain (Free l p) := by
  obtain ⟨n,x,φ,hφ⟩ := exists_model h p
  exact Function.Injective.isDomain φ.toRingHom hφ.1

lemma eventually {p : A →+* ℂ} {s : (Sp R).pt ℂ} (x : (Sp.map l).An s)
    (hx : x.1.toRingHom = p)
    {σ : Type} [Fintype σ] {f : (σ → ℂ) → ℂ}
    {a : A} {y : σ → A} (h : ι l p a = op f (ι l p ∘ y))
    (hf : AnalyticAt ℂ f (p ∘ y)) :
    ∀ᶠ z in 𝓝 x, z.1.toRingHom a = f (z.1.toRingHom ∘ y) := by
  let v := fun i => Sp.raw (y i)
  have hf' : AnalyticAt ℂ f (x.1.eval ∘ v) := by
    simpa [v, Function.comp_def, hx] using hf

  let φ := ((Sp.map l).anHolOs x).comp (Sp.freeToAOs x hx)
  let g (b : A) (z : (Sp.map l).An s) := z.1.eval (Sp.raw b)
  have he (b) : φ (ι l p b) = holGerm x (g b) := by
    rw [show φ _ = (Sp.map l).anHolOs x (Sp.freeToAOs x hx (ι l p b)) from rfl,
      Sp.freeToAOs_ι, Scheme.Hom.anHolOs_anRaw _ (Sp.regAt_raw ..)]
  have hg (b) : HolAt (g b) x := (Sp.map l).regAt_eval (Sp.regAt_raw ..)
  have hy : HolAt (fun z i => g (y i) z) x := regAt_pi.mpr fun _ => hg _
  have eq : holGerm x (g a) = holGerm x (fun z => f (fun i => g (y i) z)) := by
    rw [← he, h, φ.map_op]
    simpa only [Function.comp_def, he] using
      op_holGerm (fun i => hg (y i)) f hf'
  have := (holGerm_eq_iff (hg a) ((holAt_of_analyticAt hf').comp (f := fun z i => g (y i) z) (x := x) hy)).mp eq
  simpa [g, Function.comp_def, EventuallyEq] using this

end OAI.NumberTheory.Transcendence.Analytic.HolRing.Free

namespace OAI.NumberTheory.Transcendence.Smoothing

open Analytic HolRing AlgebraicGeometry

variable {R A σ : Type} [CommRing R] [CommRing A]

lemma an_comp {l : R →+* A} {s : (Sp R).pt ℂ} (x : (Sp.map l).An s) :
    x.1.toRingHom.comp l = s.toRingHom := by
  simpa only [Sp.map_pt, Sp.toRingHom_pt] using congrArg Scheme.pt.toRingHom x.property

lemma isOpenMap_mv (s : (Sp R).pt ℂ) :
    IsOpenMap (fun x : (Sp.map (C (σ := σ))).An s => x.1.toRingHom ∘ X) := by
  let g : (σ → ℂ) → (Sp.map (C (σ := σ))).An s :=
    fun v => ⟨Sp.pt (eval₂Hom s.toRingHom v), by
      rw [Sp.map_pt, Sp.toRingHom_pt, eval₂Hom_comp_C, Sp.pt_toRingHom]⟩
  let e : (Sp.map (C (σ := σ))).An s ≃ (σ → ℂ) :=
    ⟨fun x => x.1.toRingHom ∘ X, g, fun x => by
      apply Subtype.ext
      dsimp [g]
      have : eval₂Hom s.toRingHom (x.1.toRingHom ∘ X) = x.1.toRingHom :=
        ringHom_ext (by rw [← an_comp x]; simp) (by simp)
      rw [this, Sp.pt_toRingHom],
    fun v => by ext; simp [g]⟩
  have hc : Continuous e.symm := by
    change Continuous g
    apply continuous_iff_continuousAt.mpr
    intro v
    suffices HolAt g v by exact this.continuousAt
    rw [regAt_subtype]
    exact regAt_pt_mvEval₂Hom (f := fun _ => s.toRingHom) (v := id) regAt_const regAt_id
  intro s hs
  change IsOpen (e '' s)
  rw [Equiv.image_eq_preimage_symm]
  exact hs.preimage hc

open CategoryTheory in
lemma isOpenMap_coords {l : R →+* A} {w : σ → A}
    (h : (eval₂Hom l w).Smooth) (s : (Sp R).pt ℂ) :
    IsOpenMap (fun x : (Sp.map l).An s => x.1.toRingHom ∘ w) := by
  let f := Sp.map (eval₂Hom l w)
  have hf : f ≫ Sp.map C = Sp.map l := by
    simp only [f, ← Sp.map_comp, eval₂Hom_comp_C]
  have : Smooth f := (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr h
  convert! (isOpenMap_mv s).comp (f.isOpenMap_an hf) using 1
  funext x i
  change x.1.toRingHom _ = ((Sp.map (eval₂Hom l w)).pt x.1).toRingHom _
  simp [Sp.map_pt]

lemma sweep_aux {X : Type*} [TopologicalSpace X]
    {w : X → Option σ → ℂ} (h : IsOpenMap w)
    (c : σ → ℂ) (Y : X → σ → ℂ)
    (he : ∀ x i, Y x i = line (w x none) (c i) (w x (some i)))
    {s : Set X} (ho : IsOpen s) (hn : s.Nonempty) :
    (interior (Y '' s)).Nonempty := by
  have hp := (isOpenMap_eval none).comp h
  obtain ⟨x,hx,hne⟩ : ∃ x ∈ s, w x none ≠ 0 := by
    obtain ⟨x,hx⟩ := hn
    obtain ⟨_,⟨x,hx,rfl⟩,hne⟩ := (mem_closure_iff.mp (dense_compl_singleton (0 : ℂ) _)
      _ (hp _ ho) ⟨x,hx,rfl⟩)
    exact ⟨x,hx,hne⟩
  let f (y : σ → ℂ) (i : Option σ) :=
    Option.elim' (w x none) (fun j => (y j - c j) / w x none + c j) i
  have hc : Continuous f := continuous_pi (by rintro (_|j) <;> simp [f] <;> fun_prop)
  have hef : f (Y x) = w x := by
    funext i
    cases i with
    | none => rfl
    | some j => simp [f, he, line, hne]
  refine ⟨Y x, mem_interior_iff_mem_nhds.mpr ?_⟩
  have hf : ∀ᶠ y in 𝓝 (Y x), f y ∈ w '' s :=
    hc.continuousAt.eventually (by rw [hef]; exact h.image_mem_nhds (ho.mem_nhds hx))
  filter_upwards [hf] with y hy
  obtain ⟨z,hz,hz'⟩ := hy
  exact ⟨z, hz, funext fun i => by simp [he,hz',f,line,mul_div_cancel₀ _ hne]⟩

variable {k ι : Type} [Field k] [CharZero k] [Countable k] [Algebra k ℂ]

abbrev CPoints {A : Type} [CommRing A] (l : k →+* A) :=
  (Sp.map l).An (Sp.pt (algebraMap k ℂ))

/-- A local model of finitely many analytic algebraic functions.

The functions are algebraic over a countable field in the sense of a
nonzero polynomial annihilator. We realize the functions via regular
functions `a` on a smooth affine scheme over that field, with an
identifying condition near a complex point over the center.

Our application also needs generic openness of the projection to coordinate
space, but only in the case of a rational center; hence we provide this
property in our elementary construction just in that case. -/
theorem local_model [Finite ι] [Fintype σ]
    (c : σ → ℂ) (f : ι → (σ → ℂ) → ℂ) (hf : ∀ j, Germ k c (f j)) :
    ∃ (A : Type) (_ : CommRing A) (l : k →+* A)
      (y : σ → A) (a : ι → A) (x : CPoints l),
      let Y := fun z : CPoints l => z.1.toRingHom ∘ y
      l.Smooth ∧ Y x = c ∧
      (∀ᶠ z in 𝓝 x, ∀ j, z.1.toRingHom (a j) = f j (Y z)) ∧
      ((∀ i, c i ∈ Set.range (algebraMap k ℂ)) →
        ∀ s, IsOpen s → s.Nonempty → (interior (Y '' s)).Nonempty) := by
  obtain ⟨A,_,l,y,w,a,φ,hs,hline,hb,hv,H⟩ := arc f hf
  have hl : l.Smooth := by
    have hC : (C (σ := Option σ) (R := k)).Smooth :=
      RingHom.smooth_algebraMap.mpr (⟨inferInstance,inferInstance⟩ : Algebra.Smooth k (MvPolynomial (Option σ) k))
    simpa using hC.comp hs
  let p := value.toRingHom.comp φ
  have hp : p.comp l = algebraMap k ℂ :=
    RingHom.ext fun r => by simp [p,hb]
  let x : CPoints l :=
    ⟨Sp.pt p, by rw [Sp.map_pt, Sp.toRingHom_pt, hp]⟩
  have hx : x.1.toRingHom = p := Sp.toRingHom_pt _
  have hy : p ∘ y = c := funext hv
  refine ⟨A, _, l, y, a, x, hl, (by simp only [hx, hy]), ?_, ?_⟩
  · obtain ⟨g,hg⟩ := Free.exists_lift l p φ (fun _ => rfl)
      (fun r => by rw [← RingHom.comp_apply p, hp, hb])
    have := Free.isDomain hl p
    specialize H (Free l p) _ _ _ this (Free.ι l p) g
      (fun r => by rw [Free.ι_base, ← RingHom.comp_apply p, hp]) hg
    exact eventually_all.mpr fun j =>
      Free.eventually x hx (H j) (by rw [hy]; exact (hf j).analytic)
  · intro hc s ho hn
    refine sweep_aux (isOpenMap_coords hs _) c _ (fun z i => ?_) ho hn
    obtain ⟨b,hb⟩ := hc i
    rw [Function.comp_apply, hline i b hb.symm, line_map, ← RingHom.comp_apply,
      an_comp z, Sp.toRingHom_pt, hb]
    rfl

end OAI.NumberTheory.Transcendence.Smoothing
