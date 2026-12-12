module

import Mathlib.Tactic.Rify
public import OAI.NumberTheory.Transcendence.Exponential.RR.KSmall
public import OAI.NumberTheory.Transcendence.Exponential.RR.KSplitter
public import OAI.NumberTheory.Transcendence.Curves.RCost.DetCost
import OAI.NumberTheory.Transcendence.Curves.RCost.Height
import OAI.NumberTheory.Transcendence.Curves.RCost.SplitMap
import OAI.NumberTheory.Transcendence.Curves.Taylor.FiberMap
import OAI.NumberTheory.Transcendence.Curves.Taylor.Change

/-!
# Small kernel seed on a regular cover

See last theorem `pairing`. We apply the manuscript's two intersecting
sets strategy; the point here is to work at fixed low twists, and use
Minkowski **twice**, once to get a nearly-full supply of sections over
the original ground field, and again to get enough small linear
combinations of pairs thereof vanishing on prescribed graphs.

* `isolate`, `losses`: codimension lemma giving complementary
  graph subsets and evaluations with nonzero dot on the unique intersection.
* `window_vectors`: the supply in terms of RCost determinant cost.
* `interp`: unrestricted interpolation even under the vanishing
  constraints, using the diagonal algebra of RCost.
* `near_full`: recovers almost all that image despite restricting
  the columns, then restricting to ground-field small coefficients.
* `combine`: product vanishes on all other graphs but has nonzero
  trace on the selected graph. Center the graph to the identity by a
  deck translation.

## Isolating a graph after losses of dimension
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.RR.K

open Module Function

variable {G X K : Type} [Fintype G] [Fintype X] [Field K]
open scoped Classical

lemma orthogonal (A B : Set (X → K))
    (h : ∀ x ∈ A, ∀ y ∈ B, x ⬝ᵥ y = 0) :
    finrank K (Submodule.span K A) + finrank K (Submodule.span K B) ≤ Fintype.card X := by
  let S := Submodule.span K B
  let d : (X → K) →ₗ[K] Dual K (X → K) := dotProductBilin K K
  have inj : Injective d := by
    intro x y e
    funext i
    have v : x ⬝ᵥ Pi.single i 1 = y ⬝ᵥ Pi.single i 1 := DFunLike.congr_fun e _
    simpa using v
  have le : (Submodule.span K A).map d ≤ S.dualAnnihilator := by
    rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    intro x hx
    change d x ∈ S.dualAnnihilator
    have : S ≤ LinearMap.ker (d x) := Submodule.span_le.mpr fun y hy => h x hx y hy
    exact (Submodule.mem_dualAnnihilator _).mpr fun y hy => this hy
  rw [add_comm, ← finrank_fintype_fun_eq_card K,
    ← Subspace.finrank_add_finrank_dualAnnihilator_eq S,
    (Submodule.equivMapOfInjective d inj (Submodule.span K A)).finrank_eq]
  exact Nat.add_le_add le_rfl (Submodule.finrank_mono le)

lemma isolate (A : Set G → G → Set (X → K))
    (h : ∀ s : Set G, ∑ g : s, ((Fintype.card X : ℝ) - finrank K (Submodule.span K (A s g))) <
      (Fintype.card G : ℝ) * Fintype.card X / 4) :
    ∃ s t : Set G, ∃ g, s ∩ t = {g} ∧ ∃ x ∈ A s g, ∃ y ∈ A t g, x ⬝ᵥ y ≠ 0 := by
  by_contra! bad
  let d := (Fintype.card X : ℝ)
  let e g (s : Set G) := if g ∈ s then d - finrank K (Submodule.span K (A s g)) else 0
  have h' s : ∑ g, e g s < (Fintype.card G : ℝ) * d / 4 := by
    unfold e
    rw [← Finset.sum_filter,Finset.sum_subtype _ (p := fun x => x ∈ s) (by simp)]
    exact h s
  have ge (g : G) : ∑ _s : Set G, d / 4 ≤ ∑ s, e g s := by
    let flip : Set G → Set G := fun s => {x | x ∈ s ↔ x = g}
    let f := Involutive.toPerm flip (by intro s; ext; simp [flip]; tauto)
    let c := Involutive.toPerm (α := Set G) (·ᶜ) compl_compl
    have e2 s : (if g ∈ s then d else 0) ≤ e g s + e g (f s) := by
      have iff : g ∈ f s ↔ g ∈ s := by change (g ∈ s ↔ g = g) ↔ _; simp
      by_cases hs : g ∈ s
      · simp only [e,iff,ite_eq_left hs]
        have inter : s ∩ f s = {g} := by
          ext x
          exact ⟨fun h => h.2.mp h.1,by rintro rfl; exact ⟨hs,iff.mpr hs⟩⟩
        have le := (Nat.cast_le (α := ℝ)).mpr (orthogonal _ _ (bad _ _ _ inter))
        rw [Nat.cast_add] at le
        unfold d; linarith only [le]
      · simp [e,iff,hs]
    have sum := Finset.sum_le_sum (s := Finset.univ) (fun s _ => show d ≤
        (e g s + e g (f s)) + (e g (c s) + e g ((c.trans f) s)) from
      le_trans (by by_cases hg : g ∈ s <;> simp [show c s = sᶜ from rfl,hg])
        (add_le_add (e2 s) (e2 (c s))))
    simp only [Finset.sum_add_distrib,Equiv.sum_comp] at sum
    simp only [Finset.sum_const,nsmul_eq_mul] at sum ⊢
    linarith only [sum]
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun g _ => ge g)
  rw [Finset.sum_comm] at sum
  conv_rhs at sum => rw [Finset.sum_comm]
  refine sum.not_gt (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun s _ => ?_))
  simpa [← mul_div_assoc] using h' s

variable {T U P : Type} [AddCommGroup T] [Module K T]
  [AddCommGroup U] [Module K U] [AddCommGroup P] [Module K P]
  [FiniteDimensional K T] [FiniteDimensional K U]

open LinearMap
open scoped QuotientGroup

lemma losses
    (f : U →ₗ[K] T) (inj : Injective f)
    (p : T →ₗ[K] P) (e : G → T →ₗ[K] (X → K))
    (interp : ∀ y : G → X → K, ∃ t, p t = 0 ∧ ∀ g, e g t = y g)
    (A : G → Set (X → K)) {loss : ℝ}
    (low : ∀ S : Submodule K (ker (p.comp f)),
      (∀ x : ker (p.comp f), (∀ g, e g (f x.val) ∈ A g) → x ∈ S) →
      (finrank K (ker (p.comp f)) : ℝ) - finrank K S ≤ loss) :
    ∑ g, ((Fintype.card X : ℝ) - finrank K (Submodule.span K (A g))) ≤
      (finrank K T : ℝ) - finrank K U + loss := by
  let R g := Submodule.span K (A g)
  let q := LinearMap.pi (fun g => ((R g).mkQ.comp (e g)).domRestrict (ker p))
  have hq : Surjective q := by
    intro y
    choose z hz using fun g => (R g).mkQ_surjective (y g)
    obtain ⟨t,ht,h⟩ := interp z
    refine ⟨⟨t,ht⟩,funext fun g => ?_⟩
    change (R g).mkQ (e g t) = _
    rw [h,hz]
  let u : ker (p.comp f) →ₗ[K] ker p := f.restrict (fun _ h => h)
  let S := (ker q).comap u
  have sl := low S (fun x hx => show q (u x) = 0 from funext fun g =>
    show (R g).mkQ (e g (f x.val)) = 0 from (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.subset_span (hx g)))
  let w : S →ₗ[K] ker q := u.restrict (fun _ h => h)
  have le : finrank K S ≤ finrank K (ker q) :=
    w.finrank_le_finrank_of_injective (fun _ _ h => Subtype.ext
      (Subtype.ext (inj (congrArg (fun z : ker q => z.val.val) h))))
  have rank := q.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr hq, finrank_top, finrank_pi_fintype] at rank
  have rq (g) : ((Fintype.card X : ℝ) - finrank K (Submodule.span K (A g))) =
      finrank K ((X → K) ⧸ R g) := by
    rw [sub_eq_iff_eq_add]
    exact_mod_cast ((R g).finrank_quotient_add_finrank.trans
      (finrank_fintype_fun_eq_card ..)).symm
  simp_rw [rq]
  have rp := p.finrank_range_add_finrank_ker
  have ru := (p.comp f).finrank_range_add_finrank_ker
  have rp' := Submodule.finrank_mono (range_comp_le_range f p)
  rify at le rank rp ru rp'
  linarith

end OAI.NumberTheory.Transcendence.Exponential.RR.K

/-!
## Building a small kernel by cutting out two sets of graphs
-/

namespace OAI.NumberTheory.Transcendence.Exponential.RR.K

open Curves

attribute [local instance 2000] Semiring.toModule instSMulOfMul Pi.Function.module Pi.instSMul Submodule.module

open Arith RCost.Short Function Module Real PowerSeries

variable {k : Type} [Field k] [Algebra k qbar] {L : Line k} {a : k} {T : Cover L}
local notation "ι" => algebraMap k qbar

/-- Jets of length l affordable in cost t. -/
@[expose] public def LowJet (a : k) (l : ℕ) (t : ℝ) (x : T) : Prop :=
  ∀ (y : Sheets T a) (i : ℕ), i < l → Tiny t (coeff i (T.taylor y.val x))

section
variable {l : ℕ} {s t : ℝ} {x y : T} (hx : LowJet a l s x)
include hx

public lemma LowJet.mono (le : s ≤ t) : LowJet a l t x :=
  fun p i h => (hx p i h).mono le

lemma LowJet.deck (g : Deck T) : LowJet a l s (g x) := by
  intro p i h
  rw [show g x = g.toAlgHom x from rfl,← T.taylor_pull]
  exact hx (turn p g) i h

lemma LowJet.smul {c : k} (hc : Tiny t (ι c)) : LowJet a l (t+s) (c • x) := by
  intro p i h
  rw [Cover.taylor_smul,map_smul]
  exact hc.mul (hx p i h)

public lemma LowJet.mul (hy : LowJet a l t y) : LowJet a l (log l + (s+t)) (x*y) := by
  intro p i h
  rw [map_mul,coeff_mul]
  refine (Tiny.sum (t := s+t) (fun j hj => ?_)).mono ?_
  · simp at hj
    exact (hx p _ (by omega)).mul (hy p _ (by omega))
  · rw [Finset.Nat.card_antidiagonal]
    gcongr; exact h
end

variable {M : Line qbar} {A : Cover M} (u : Cover.Change (algebraMap k qbar) T A)

abbrev X (A : Cover M) (c : qbar) := A.Fiber (.id qbar) c
def restrict : X A (ι a) ≃ Sheets T a := u.fiber (.id _) _

lemma jets (y : X A (ι a)) {l : ℕ} (i : Fin l) (x : T) :
    A.jets (ι a) l (u x) (y,i) = (restrict u y).val (T.hasse i.val x) := by
  rw [Cover.jets_apply,Cover.coeff_taylor,u.hasse_map]
  rfl

lemma equivJets (τ : qbar →ₐ[k] qbar) {l : ℕ} (j : X A (ι a) × Fin l) :
    ∃ j', ∀ x : T, τ (A.jets (ι a) l (u x) j') = A.jets (ι a) l (u x) j := by
  rcases j with ⟨y,i⟩
  let e := T.mapFiberOf τ.toRingHom («ι» := ι) (RingHom.ext τ.commutes) (τ.commutes a)
  refine ⟨((restrict u).symm (e.symm (restrict u y)),i),fun x => ?_⟩
  rw [jets,jets,Equiv.apply_symm_apply]
  exact T.mapFiberOf_symm_apply _ _ _ _ _

lemma seed_iff {t : ℝ} {l : ℕ} (x : T) :
    LowJet a l t x ↔ ∀ j, Tiny t (A.jets (ι a) l (u x) j) := by
  simp_rw [LowJet, ← (restrict u).forall_congr_right, Prod.forall, Fin.forall_iff,
    jets,Cover.coeff_taylor]

lemma window_vectors [NumberField k] [Gauge.MinkowskiLaws.{0,0}]
    (F : IntermediateField k qbar) [NumberField F] {P : ℝ}
    (hd : log (finrank ℚ F) ≤ P)
    (hr : log (NumberField.rootDiscr F) ≤ P)
    (val : ∀ y : Sheets T a, ∀ x, y.val x ∈ F)
    (ha : M.d.eval (ι a) ≠ 0) (pos : 0 < A.deg)
    {n l : ℕ} (hl : n < l) {H : ℝ} (hH : 0 ≤ H) :
    ∃ (I : Type) (_ : Fintype I) (x : I → T.W n),
      (∀ i, LowJet a l H (x i).val) ∧
      LinearIndependent qbar (fun i => u.WMap n (x i)) ∧
      let m : ℝ := finrank qbar (A.W n)
      (m - Fintype.card I)*H ≤
        RCost.jetCost A (ι a) n l + m * (400 + 8 * P + 5 * log (m+1)) := by
  let f := A.Wjets n (ι a) l
  have := T.finite_W n
  let b := finBasis k (T.W n)
  let b' := (u.isBC_W n).basis b
  obtain ⟨I,sub,span,li⟩ := exists_linearIndependent qbar
    {y | ∃ x : T.W n, LowJet a l H x.val ∧ u.WMap n x = y}
  have := li.finite
  let := Fintype.ofFinite I
  choose x small eq using fun i : I => sub i.property
  refine ⟨I,inferInstance,x,small,by simp_rw [eq]; exact li, ?_⟩
  dsimp only
  rw [← Set.toFinset_card, ← finrank_span_set_eq_card li, span,finrank_eq_card_basis b', Fintype.card_fin]
  have : Nonempty (A.Fiber (.id _) (ι a)) := Fintype.card_pos_iff.mp (by
    rwa [A.card_fiber (by exact ha)])
  have : Nonempty (Fin l) := ⟨⟨n,hl⟩⟩
  have e i : b' i = u.WMap n (b i) := by simp [b']
  refine low F f b' (A.frame.Wjets_injective (A.isSplitting (by exact ha)) (by omega)) ?_ ?_
    hd hr hH ?_
  · rintro i ⟨y,j⟩
    rw [e]
    change A.jets _ _ (u (b i).val) _ ∈ _
    rw [jets]
    exact val _ _
  · intro τ j
    obtain ⟨j',h⟩ := equivJets u τ j
    exact ⟨j',fun i => by rw [e]; exact h (b i).val⟩
  · intro c
    simp_rw [e, ← (u.WMap _).map_smulₛₗ, ← map_sum]
    intro h
    exact Submodule.subset_span ⟨_,(seed_iff u _).mpr h,rfl⟩

/-! ## Graph evaluation and interpolation -/

namespace Cell

variable {G : Type} (r : G → A →ₐ[M.R] A) (c : qbar)

abbrev P (A : Cover M) := TW A A (B M)
abbrev length (M : Line qbar) := top M + 1

def graph (g : G) : P A →ₗ[qbar] A.W (top M) :=
  (LinearMap.proj g).comp (diag r _)

abbrev Index (s : Set G) (A : Cover M) (c : qbar) :=
  {g // g ∉ s} × X A c × Fin (length M)

def vanish (s : Set G) : P A →ₗ[qbar] (Index s A c → qbar) :=
  LinearMap.pi fun j =>
    (LinearMap.proj j.2).comp ((A.Wjets _ _ _).comp (graph r j.1.val))

def value (g : G) : P A →ₗ[qbar] (X A c → qbar) :=
  LinearMap.pi fun y =>
    (LinearMap.proj (y,(0 : Fin 1))).comp ((A.Wjets _ _ _).comp (graph r g))

lemma value_eq (g) (t) (y) :
    value r c g t y = y.val (graph r g t).val := by
  change coeff 0 (A.taylor y.val (graph r g t).val) = _
  simp

lemma punct_eval (y : X A c) :
    y.val (punct A) = M.d.eval c := by
  simpa using congrArg constantCoeff (A.fiber_taylor_poly c y M.d)

lemma interp [Fintype G] (hr : Cover.Splits r) (hc : M.d.eval c ≠ 0)
    (s : Set G) (w : s → X A c → qbar) :
    ∃ t, vanish r c s t = 0 ∧ ∀ g : s, value r c g.val t = w g := by
  classical
  have sur : Surjective (A.Wjets (mid M) c 1) :=
    A.frame.Wjets_surjective (A.isSplitting hc) (fun i => by
      have := A.frame.wt_le i
      unfold mid B D
      omega)
  choose z hz using fun g : s => sur (fun j => w g j.1 / M.d.eval c)
  obtain ⟨t,ht⟩ := contains r hr (fun g => if h : g ∈ s then z ⟨g,h⟩ else 0)
  have e (g) : graph r g t = mulHigh A (if h : g ∈ s then z ⟨g,h⟩ else 0) := congrFun ht g
  refine ⟨t,?_,fun g => ?_⟩
  · funext j
    change (A.Wjets _ _ _) (graph r j.1.val t) j.2 = 0
    rw [e,dite_eq_right j.1.property,map_zero,map_zero,Pi.zero_apply]
  · funext y
    have h : y.val (z g).val = w g y / M.d.eval c := by
      have : coeff 0 (A.taylor y.val (z g).val) = _ := congrFun (hz g) (y,0)
      simpa using this
    rw [value_eq,e,dite_eq_left g.property]
    change y.val (punct A * (z g).val) = _
    rw [map_mul,punct_eval,h,mul_div_cancel₀ _ hc]

lemma zero (hc : M.d.eval c ≠ 0) {s : Set G} {t}
    (h : vanish r c s t = 0) {g} (hg : g ∉ s) :
    graph r g t = 0 := by
  apply A.frame.Wjets_injective (l := length M) (A.isSplitting hc) (by unfold length; omega)
  rw [map_zero]
  funext j
  exact congrFun h (⟨g,hg⟩,j)

/-! ## Coordinates in the short family -/

abbrev action (g : Deck T) := u.hom u g.toAlgHom

variable [NumberField k] {I : Type} (x : I → T.W (B M))

open scoped TensorProduct

abbrev col (i : I × I) : P A :=
  u.WMap _ (x i.1) ⊗ₜ[qbar] u.WMap _ (x i.2)

abbrev row (g : Deck T) (i : I × I) : T :=
  g (x i.1).val * (x i.2).val

lemma col_graph (g : Deck T) (i) :
    (graph (action u) g (col u x i)).val = u (row x g i) := by
  change (diag (action u) _ (_ ⊗ₜ _) g).val = _
  rw [diag_tmul]
  change u.hom u _ (u _) * u _ = u (_ * _)
  rw [map_mul,Cover.Change.hom_apply]; rfl

variable [Fintype I]

abbrev columns := Fintype.linearCombination qbar (col u x)

lemma cols_inj {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    (y : I → W) (li : LinearIndependent K y) :
    Injective (Fintype.linearCombination K (fun i : I × I => y i.1 ⊗ₜ[K] y i.2)) :=
  linearIndependent_iff_injective_fintypeLinearCombination.mp (li.tmul_of_flat_left li)

lemma injective
    (li : LinearIndependent qbar (fun i => u.WMap (B M) (x i))) :
    Injective (columns u x) :=
  cols_inj (K := qbar) (fun i => u.WMap _ (x i)) li

abbrev equation (a : k) (s : Set (Deck T)) :=
  (vanish (action u) (ι a) s).comp (columns u x)

lemma eval_eq (s v j) :
    equation u x a s v j = ∑ i, v i * A.jets _ _ (u (row x j.1.val i)) j.2 := by
  unfold equation columns
  rw [LinearMap.comp_apply,Fintype.linearCombination_apply,map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,← col_graph]; rfl

lemma stable (s) (τ : Gal(qbar/k)) (v) (h : equation u x a s v = 0) :
    equation u x a s (τ ∘ v) = 0 := by
  funext j
  obtain ⟨w,hw⟩ := equivJets u τ.toAlgHom j.2
  have hh := congrArg τ.toAlgHom (congrFun h (j.1,w))
  simp only [eval_eq,map_sum τ.toAlgHom,map_mul τ.toAlgHom,hw,Pi.zero_apply,map_zero] at hh
  rw [eval_eq]; exact hh

lemma tiny [DecidableEq I] (s) {t}
    (h : ∀ i, LowJet a (length M) t (x i).val)
    (i j) :
    Tiny (log (length M) + (t+t)) (equation u x a s (Pi.single i 1) j) := by
  rw [eval_eq,Finset.sum_eq_single i (by simp +contextual) (by simp),Pi.single_eq_same,one_mul]
  exact (seed_iff u _).mp (((h i.1).deck j.1.val).mul (h i.2)) j.2

lemma columns_graph (g) (v : I × I → k) :
    (graph (action u) g (columns u x (ι ∘ v))).val = u (∑ i, v i • row x g i) := by
  rw [columns,Fintype.linearCombination_apply,map_sum,Submodule.coe_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,Submodule.coe_smul_of_tower,col_graph, Cover.Change.smul]
  rfl

def candidates (a : k) (H : ℝ) (s : Set (Deck T)) (g : Deck T) : Set (X A (ι a) → qbar) :=
  {w | ∃ v : I × I → k, (∀ i, Tiny H (ι (v i))) ∧
    equation u x a s (ι ∘ v) = 0 ∧
    value (action u) (ι a) g (columns u x (ι ∘ v)) = w}

open scoped Classical

lemma near_full [Fintype (Deck T)] [Gauge.MinkowskiLaws.{0,0}] [Nonempty I]
    (split : Cover.Splits (action u)) (ha : M.d.eval (ι a) ≠ 0)
    (li : LinearIndependent qbar (fun i => u.WMap (B M) (x i)))
    (F : IntermediateField k qbar) [NumberField F] {R : ℝ} (hR : 0 ≤ R)
    (hd : log (finrank ℚ F) ≤ R)
    (hr : log (NumberField.rootDiscr F) ≤ R)
    {t H : ℝ} (ht : 0 ≤ t) (hH : 0 < H)
    (h : ∀ i, LowJet a (length M) t (x i).val) (s : Set (Deck T)) :
    ∑ g : s, ((Fintype.card (X A (ι a)) : ℝ) -
      finrank qbar (Submodule.span qbar (candidates u x a H s g))) ≤
      (finrank qbar (A.W (B M)) : ℝ)^2 - (Fintype.card I : ℝ)^2 +
        (Fintype.card I : ℝ)^2 * (400 + 8*R + (log (length M) + (t+t))
          + 7 * log ((Fintype.card I : ℝ)^2+1)) / H := by
  have aux := @losses s (X A (ι a)) qbar _ _ _ (P A) (I × I → qbar)
    (Index s A (ι a) → qbar) _ _ _ _ _ _ _ _ (columns u x) (injective u x li) (vanish (action u) (ι a) s)
    (fun g : s => value (action u) (ι a) g.val) (interp _ _ split ha s)
    (fun g => candidates u x a H s g.val)
  unfold P TW at aux
  rw [finrank_tensorProduct,finrank_fintype_fun_eq_card,Fintype.card_prod] at aux
  simp only [Nat.cast_pow,← pow_two] at aux
  apply aux
  intro S hS
  apply (le_div_iff₀ hH).mpr
  rw [pow_two,← Nat.cast_mul,← Fintype.card_prod]
  have : 0 ≤ log (length M) := log_nonneg (by unfold length; norm_cast; omega)
  refine cut (equation u x a s) F hR hd hr (by positivity) (tiny u x s h)
    (stable u x s) hH.le ?_
  rintro v ⟨c,e⟩ tiny
  exact hS v (fun _ => ⟨c,by simpa only [← e,Function.comp_apply] using tiny,
    e.symm ▸ LinearMap.mem_ker.mp v.property, by rw [e]⟩)

end Cell

/-- A diagonal sum, with factors of twist n and cheap jets, whose
restriction to off-diagonal graphs vanishes. Nonzero diagonal trace. -/
@[expose] public def Pairing (T : Cover L) (a : k) (n : ℕ) (R : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I), log (Fintype.card I) ≤ R ∧
    ∃ f g : I → T,
      (∀ i, f i ∈ T.W n ∧ LowJet a (n+1) R (f i)) ∧
      (∀ i, g i ∈ T.W n ∧ LowJet a (n+1) R (g i)) ∧
      (∀ e : Deck T, e ≠ 1 → ∑ i, e (f i) * g i = 0) ∧
      (∑ y : Sheets T a, y.val (∑ i, f i * g i)) ≠ 0

namespace Cell

variable [NumberField k] {I : Type} (x : I → T.W (B M)) [Fintype I]

abbrev fst (v : I × I → k) (g : Deck T) (i : I × I) : T :=
  v i • g (x i.1).val

abbrev snd (i : I × I) : T := (x i.2).val

lemma columns_sum (e g : Deck T) (v : I × I → k) :
    u (∑ i, e (fst x v g i) * snd x i) =
    (graph (action u) (e*g) (columns u x (ι ∘ v))).val := by
  rw [columns_graph]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold fst
  rw [show e _ = (e.restrictScalars k) _ from rfl,map_smul,smul_mul_assoc]
  rfl

lemma combine [Nonempty I] {R H t : ℝ} (hH : 0 ≤ H)
    (count : 4 * log (Fintype.card I) ≤ R)
    (budget : log (length M) + ((H+t) + (H+t)) ≤ R)
    (ha : M.d.eval (ι a) ≠ 0)
    (h : ∀ i, LowJet a (length M) t (x i).val)
    {s s' : Set (Deck T)} {g} (hs : s ∩ s' = {g})
    {z z'} (hz : z ∈ candidates u x a H s g)
    (hz' : z' ∈ candidates u x a H s' g)
    (ne : z ⬝ᵥ z' ≠ 0) :
    Pairing T a (top M) R := by
  obtain ⟨v, hv, h0, rfl⟩ := hz
  obtain ⟨w, hw, h0', rfl⟩ := hz'
  let F (ij : (I × I) × (I × I)) := fst x v g ij.1 * fst x w g ij.2
  let G (ij : (I × I) × (I × I)) := snd x ij.1 * snd x ij.2
  have term (e : Deck T) :
      u (∑ p, e (F p) * G p) =
        (graph (action u) (e*g) (columns u x (ι ∘ v))).val *
        (graph (action u) (e*g) (columns u x (ι ∘ w))).val := by
    rw [← columns_sum, ← columns_sum, ← map_mul, Fintype.sum_prod_type, Finset.sum_mul]
    simp only [F,G,map_mul,Finset.mul_sum]
    simp only [mul_mul_mul_comm _ (e (fst x w g _)) (snd x _)]

  refine ⟨_,inferInstance,inferInstance,?_, F,G, ?_,?_,?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul,
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
    linarith only [count]
  · intro p
    rw [top,Nat.cast_add]
    have mem (v i) : fst x v g i ∈ T.W (B M) := (T.W _).smul_mem _
      (Cover.map_mem_W g.toAlgHom (x i.1).property)
    exact ⟨Cover.mul_mem_W (mem ..) (mem ..),
      ((((h _).deck g).smul (hv _)).mul (((h _).deck g).smul (hw _))).mono budget⟩
  · intro p
    rw [top,Nat.cast_add]
    exact ⟨Cover.mul_mem_W (x _).property (x _).property,
      ((h _).mul (h _)).mono (by linarith only [budget,hH])⟩
  · intro e he
    apply u.injective
    rw [term,map_zero]
    by_cases em : e*g ∈ s
    · have : e*g ∉ s' := by
        intro h'
        apply he
        apply mul_right_cancel (b := g)
        rw [one_mul,← Set.mem_singleton_iff,← hs]
        exact ⟨em,h'⟩
      rw [zero _ _ ha h0' this, ZeroMemClass.coe_zero, mul_zero]
    · rw [zero _ _ ha h0 em, ZeroMemClass.coe_zero, zero_mul]
  · have t := term 1
    rw [one_mul] at t
    rw [← Equiv.sum_comp (restrict u (a := a))]
    change (∑ y : X A _, y.val (u _)) ≠ 0
    change u (∑ i, F i * G i) = _ at t
    rw [t]
    simp only [map_mul,← value_eq]
    exact ne

end Cell

lemma estimates {R g m i w : ℝ} (hR : 1024 ≤ R)
    (hg : 0 < g) (lg : log (g+1) ≤ R) (hw : w ≤ R)
    (gl : g ≤ m) (ml : m ≤ g*R) (il : i ≤ m) (i0 : 0 ≤ i)
    (deficit : (m-i) * R^4 ≤ g*R + m * (400 + 8 * R + 5 * log (m+1))) :
    0 < i ∧
    4*log i ≤ R^8 ∧
    w + ((R^7 + R^4) + (R^7 + R^4)) ≤ R^8 ∧
    m^2 - i^2 + i^2 * (400 + 8*R + (w + (R^4 + R^4))
      + 7*log (i^2+1)) / R^7 < g*g / 4 := by
  have r1 : 1 ≤ R := by linarith
  have m0 := hg.trans_le gl
  have lm : log (m+1) ≤ 2 * R := by
    refine (log_le_log (by positivity) (show m+1 ≤ (g+1)*R by linarith)).trans ?_
    rw [log_mul (by positivity) (by positivity)]
    linarith only [lg,log_le_sub_one_of_pos (show 0 < R by positivity)]
  have sq : log (i^2+1) ≤ 4 * R := by
    refine (log_le_log (by positivity) (show i^2+1 ≤ (m+1)^2 by nlinarith)).trans ?_
    rw [log_pow]
    push_cast
    linarith only [lm]

  have d : (m-i)*R ≤ g/32 := by
    apply le_of_mul_le_mul_right _ (show 0 < R^3 by positivity)
    rw [mul_assoc,← pow_succ']
    refine deficit.trans ?_
    calc
      _ ≤ g*R + (g*R) * (19*R) := by
        gcongr
        · exact add_nonneg (by positivity) (mul_nonneg (by norm_num) (log_nonneg (by linarith)))
        · linarith only [lm,hR]
      _ ≤ _ := by
        rw [mul_assoc,← mul_add,div_mul_eq_mul_div, mul_div_assoc]
        gcongr
        nlinarith only [hR, mul_le_mul_of_nonneg_right hR (sq_nonneg R)]
  have ip : 0 < i := by nlinarith only [d,r1,hg,gl]
  have r8 : 1024 * R^7 ≤ R^8 := by rw [pow_succ' R 7]; gcongr
  have r4 : 1024 * R ≤ R^4 := by rw [pow_succ]; gcongr; exact hR.trans (le_self_pow₀ r1 (by decide))
  have r7 : R^4 ≤ R^7 := by gcongr; decide
  refine ⟨ip, ?_, ?_, ?_⟩
  · linarith only [log_le_log ip (show i ≤ m+1 by linarith),lm,hR,r4,r7,r8]
  · linarith only [hw,hR,r4,r7,r8]

  · calc
      _ ≤ g*g/16 + g^2 * R^2 * (3 * R^4) / R^7 := by
        rw [← mul_pow]
        refine add_le_add ?_ (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg ?_ ?_ (sq_nonneg _) (by positivity)) (by positivity))
        · rw [sq_sub_sq]
          linarith only [mul_le_mul_of_nonneg_left d hg.le,
            mul_le_mul_of_nonneg_right (show m+i ≤ 2*(g*R) by linarith) (sub_nonneg.mpr il)]
        · gcongr; exact il.trans ml
        · linarith only [sq,r4,hR,hw]
      _ < _ := by
        rw [add_comm,← lt_sub_iff_add_lt,div_lt_iff₀ (by positivity)]
        linarith only [mul_lt_mul_of_pos_right (show 16 < R by linarith)
          (show 0 < g^2 * R^6 by positivity)]

open Cell
include u in
public theorem pairing [NumberField k] [Gauge.MinkowskiLaws.{0,0}]
    (hc : Cohesive T) (hr : Rich T 1) (pos : 0 < A.deg)
    (ha : M.d.eval (ι a) ≠ 0) {R : ℝ} (hR : 1024 ≤ R)
    (lg : log (A.deg + 1) ≤ R)
    (F : IntermediateField k qbar) [NumberField F]
    (hd : log (finrank ℚ F) ≤ R)
    (rd : log (NumberField.rootDiscr F) ≤ R)
    (val : ∀ y : Sheets T a, ∀ x, y.val x ∈ F) :
    let D := M.d.natDegree + 1
    let b := D + D
    (↑(8 * D) : ℝ) ≤ R →
    RCost.jetCost A (ι a) b (b+b+1) ≤ A.deg * R →
    Pairing T a (b+b) (R^8) := by
  classical
  change (twistCap M : ℝ) ≤ _ →
    RCost.jetCost A _ (B M) (Cell.length M) ≤ _ → _
  intro capR cost
  obtain ⟨I,ix,x,low,li,deficit⟩ := window_vectors u F hd rd val ha pos
    (show B M < Cell.length M by unfold Cell.length top; omega)
    (show 0 ≤ R^4 by positivity)
  let m := finrank qbar (A.W (B M))
  have ml : (m:ℝ) ≤ A.deg * R := by
    rw [mul_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right capR (by positivity))
    exact_mod_cast dim_bound A (show B M < twistCap M by unfold twistCap B D; omega)

  have gm : (A.deg : ℝ) ≤ m := by
    norm_cast
    unfold m B
    rw [dim_jump A _ _ le_rfl]
    unfold D
    rw [add_mul,one_mul]; omega
  have len : log (Cell.length M) ≤ R :=
    (log_le_self (by unfold Cell.length; positivity)).trans
      (le_trans (by norm_cast; unfold Cell.length top twistCap B D; omega) capR)
  obtain ⟨ip,cnt,bd,estimate⟩ := estimates hR (by positivity) lg len gm ml
    (Nat.cast_le.mpr li.fintype_card_le_finrank) (by positivity)
    (deficit.trans (add_le_add_left cost _))
  have : Nonempty I := Fintype.card_pos_iff.mp (by exact_mod_cast ip)
  have card : Fintype.card (X A (ι a)) = A.deg := A.card_fiber ha
  obtain ⟨y⟩ := Fintype.card_pos_iff.mp (card.symm ▸ pos)
  have := hc.finite (restrict u y)
  let := Fintype.ofFinite (Deck T)
  have split : Cover.Splits (fun g : Deck T => g.toAlgHom) :=
    fun p => hc.transitive hr p
  have z := near_full u x (split.change u u) ha li F (by positivity) hd rd
    (by positivity) (show 0 < R^7 by positivity) low
  have kcard : Fintype.card (Deck T) = A.deg := by
    rw [← Nat.card_eq_fintype_card,u.deg]
    exact hc.deck_card hr (restrict u y)
  obtain ⟨_,_,_,eq,_,hz,_,hw,ne⟩ := isolate _ (fun s => (z s).trans_lt (by
    rw [kcard,card]; exact estimate))
  exact combine u x (by positivity) cnt bd ha low eq hz hw ne

end OAI.NumberTheory.Transcendence.Exponential.RR.K
