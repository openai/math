module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Duty.Rect
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Duty.Royal
public import Mathlib.Topology.Order.Compact

/-! # Ramp transport and growth

There are root and satellite spaces, with depth potentials (bounded
nonnegative). At a fit at time t, if the root depth exceeds θt,
satellite depth reaches θt.

This yields funding (to use Gold exchange) discretizing root
depth from below. With split pressures and separated labels for
distinguishing fits across separated parts of the mask, also a
Glow. This uses rectangular additivity. -/

@[expose] public section

noncomputable section
open Filter Set Topology
open scoped Classical

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold.Duty

variable {S X Y A Λ : Type*} [GeneralizedBooleanAlgebra A] [Lattice Λ] [Ranked Λ] [BT Λ]
  {D : Duty S A Λ}

structure Meter (E : X → ℝ) : Prop where
  flat : Flat E
  nn (x) : 0 ≤ E x

def fee (E : X → ℝ) (u : ℝ) : X → ℝ := fun x ↦ u * E x

@[simp] lemma fee_zero (E : X → ℝ) : fee E 0 = 0 := by ext; simp [fee]

variable {x : S → X} {y : S → Y} {Ω : A} {E : X → ℝ} {F : Y → ℝ}
  {θ u u' v a : ℝ}

lemma Meter.pays (h : Meter E) (u : ℝ) : Flat (fee E u) := by
  obtain ⟨C,b⟩ := h.flat
  use |u| * C
  intro r
  rw [fee, abs_mul]
  gcongr
  exact b r

lemma Meter.mono (h : Meter E) (le : u ≤ u') :
    fee E u ≤ fee E u' :=
  fun r ↦ mul_le_mul_of_nonneg_right le (h.nn r)

lemma Meter.free (h : Meter E) (le : 0 ≤ u) : 0 ≤ fee E u := fee_zero E ▸ h.mono le

structure Weir (D : Duty S A Λ) (x : S → X) (y : S → Y) (Ω : A)
    (E : X → ℝ) (F : Y → ℝ) (θ : ℝ) : Prop where
  left : Meter E
  right : Meter F
  pos : 0 < θ
  transfer (t : ℝ) : 0 < t → ∀ s,
    s ∈ D.fits Ω t → θ*t < E (x s) → θ*t ≤ F (y s)

/-- Separation on a mask. -/
def Off (D : Duty S A Λ) (x : S → X) (E : X → ℝ) (θ : ℝ)
    (Z : Set S) (p : A) : Prop :=
  ∀ t, 0 < t → ∀ s,
    s ∈ D.fits p t → θ*t < E (x s) → s ∉ Z

/-- A finite labelling which decides between two masks. -/
structure Comb (D : Duty S A Λ) (x : S → X) (y : S → Y)
    (E : X → ℝ) (F : Y → ℝ) (θ d v : ℝ) (p q : A) where
  m : ℕ
  n : ℕ
  l : X → Fin (m+1)
  r : Y → Fin (n+1)
  left : D.Splits 0 (fee E d ∘ x) (l ∘ x)
  right : D.Splits 0 (fee F v ∘ y) (r ∘ y)
  separates (i j) : ∃ k, (k = p ∨ k = q) ∧
    D.Off x E θ {s | l (x s) = i ∧ r (y s) = j} k

structure Wicket (D : Duty S A Λ) (x : S → X) (y : S → Y) (Ω : A) (μ : A → ℝ)
    (E : X → ℝ) (F : Y → ℝ) (θ d v : ℝ) : Prop extends D.Weir x y Ω E F θ where
  trim (c : A) : c ≤ Ω → ∀ ε > 0, ∃ p ≤ c, ∃ q ≤ Ω \ c, μ (Ω \ (p ⊔ q)) ≤ ε ∧
    Nonempty (D.Comb x y E F θ d v p q)


variable (tight : D.Tight) (wood : D.Wood x)
  (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v) (room : a ≤ (v-u)*θ)

include tight wood ha hu room

private lemma offer (m : Meter E) (ht : 0 < θ)
    (color : X → Bool) {g : S → ℝ} (hg : 0 ≤ g)
    (direct : ∀ s, color (x s) = false → u * E (x s) ≤ g s)
    (link : ∀ t > 0, ∀ s ∈ D.fits Ω t, θ*t < E (x s) →
      color (x s) = true → v*(θ*t) ≤ g s) :
    Funds D (fee E u ∘ x) g a Ω := by
  obtain ⟨C,hC⟩ := m.flat
  use max (u*C) (C/θ)
  intro c le ε he
  obtain ⟨δ,hδ,low⟩ : ∃ δ > 0, u*δ ≤ ε :=
    ⟨ε/(u+1), by positivity, by
      linarith [show 0 ≤ ε/(u+1) by positivity, mul_div_cancel₀ ε (show u+1 ≠ 0 by positivity)]⟩
  obtain ⟨r,cov⟩ := (isCompact_Icc (a := 0) (b := C)).elim_finite_subcover
    (fun t : ℝ ↦ Ioo (θ*t) (θ*t+δ)) (fun _ ↦ isOpen_Ioo) (fun z _ ↦
      mem_iUnion.mpr ⟨(z-δ/2)/θ, by rw [mul_div_cancel₀ _ ht.ne']; constructor <;> linarith⟩)
  let l := (r.filter (fun t => θ*t ≤ C)).product (Finset.univ (α := Bool))
  let patch t b := {z | θ*t < E z ∧ color z = b}
  refine ⟨l.image (fun i => (x ⁻¹' patch i.1 i.2,u*(θ*i.1))),?_,?_⟩
  · intro coin hc
    obtain ⟨⟨d,b⟩,mem,rfl⟩ := Finset.mem_image.mp hc
    have h : θ*d ≤ C := (Finset.mem_filter.mp (Finset.mem_product.mp mem).1).2
    refine .inl ⟨le_max_of_le_left (mul_le_mul_of_nonneg_left h hu),
      fun s hs => mul_le_mul_of_nonneg_left hs.1.le hu, wood _ _,?_⟩
    intro t tp
    cases b
    · exact ⟨t, ⟨le_rfl,le_max_left ..⟩, fun s hs => by
        simpa using (mul_le_mul_of_nonneg_left hs.1.1.le hu).trans (direct s hs.1.2)⟩
    rcases le_or_gt d 0 with dn|dp
    · exact ⟨t, ⟨le_rfl,le_max_left ..⟩, fun s _ => by
        simpa using le_trans (mul_nonpos_of_nonneg_of_nonpos hu
          (mul_nonpos_of_nonneg_of_nonpos ht.le dn)) (hg s)⟩
    refine ⟨max t d, ⟨le_max_left .., max_le_max le_rfl
      (le_max_of_le_right ((le_div_iff₀' ht).mpr h))⟩, fun s hs => ?_⟩
    refine le_trans ?_ (link d dp s (tight le dp (le_max_right ..) hs.2) hs.1.1 hs.1.2)
    have dd : max t d - t ≤ d := by cases max_choice t d <;> linarith
    linarith [mul_le_mul_of_nonneg_left dd ha, mul_le_mul_of_nonneg_right room dp.le]
  · intro s
    have high := (abs_le.mp (hC (x s))).2
    obtain ⟨d,k,i,j⟩ := mem_iUnion₂.mp (cov ⟨m.nn _,high⟩)
    have mem : (d,color (x s)) ∈ l := Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨k,i.le.trans high⟩,Finset.mem_univ _⟩
    refine ⟨_,Finset.mem_image_of_mem _ mem,⟨i,rfl⟩,?_⟩
    dsimp [fee]
    linarith [mul_le_mul_of_nonneg_left j.le hu]

include hv

lemma Weir.funds (w : D.Weir x y Ω E F θ) :
    Funds D (fee E u ∘ x) (fee F v ∘ y) a Ω :=
  offer tight wood ha hu room w.left w.pos (fun _ => true)
    (fun _ => w.right.free hv _) (fun _ h => by contradiction)
    (fun t ht s hs high _ => mul_le_mul_of_nonneg_left (w.transfer t ht s hs high) hv)

omit wood
variable {μ : A → ℝ} {b : Pane.Law}

lemma Wicket.glow (pair : D.Pair x y) (w : D.Wicket x y Ω μ E F θ u v)
    (elig : D.Eligible (fee E u ∘ x) μ b) :
    D.Glow Ω a μ b (fee E u ∘ x) := by
  refine ⟨fun _ => w.left.free hu _,elig,?_⟩
  intro c hc ε he
  obtain ⟨p,hp,q,hq,gap,⟨k⟩⟩ := w.trim c hc ε he
  refine ⟨p,hp,q,hq,gap,?_⟩
  intro P cover
  apply k.left.le pair.toLaw (.const _) elig.flat (fun _ => w.left.free hu _)
  intro i
  let l := toggle 0 (fee E u) k.l {i}
  have lh : Flat l := flat_toggle (.const _) (w.left.pays _) ..
  have V := w.right.pays v
  apply (pair.plus lh V k.right).le pair.toLaw (lh.comp x)
    ((lh.comp x).add (V.comp y)) (fun _ => le_add_of_nonneg_right (w.right.free hv _))
  intro j
  let g := toggle (l ∘ x) (fun s ↦ l (x s) + fee F v (y s)) (k.r ∘ y) {j}
  have ll z : 0 ≤ l z := by unfold l toggle; split; exact le_rfl; exact w.left.free hu z
  have lg : l ∘ x ≤ g := by
    intro s
    unfold g toggle
    split
    · exact le_rfl
    · exact le_add_of_nonneg_right (w.right.free hv _)
  have nn : 0 ≤ g := fun s => (ll _).trans (lg s)
  obtain ⟨z,hz,off⟩ := k.separates i j
  apply cover g (flat_toggle (lh.comp x) ((lh.comp x).add (V.comp y)) ..) nn
  suffices Funds D (fee E u ∘ x) g a z by
    rcases hz with rfl|rfl
    · exact .inl this
    · exact .inr this
  have zΩ : z ≤ Ω := by
    rcases hz with rfl|rfl
    · exact hp.trans hc
    · exact hq.trans sdiff_le
  apply offer tight pair.wood ha hu room w.left w.pos (fun x => decide (k.l x = i)) nn
  · intro s n
    simpa [l,toggle,fee,of_decide_eq_false n] using lg s
  intro t ht s hs high same
  have no : k.r (y s) ≠ j := fun h => off t ht s hs high ⟨of_decide_eq_true same,h⟩
  have pay := mul_le_mul_of_nonneg_left (w.transfer t ht s (tight zΩ ht le_rfl hs) high) hv
  simp [g,toggle,no]
  exact pay.trans (le_add_of_nonneg_left (ll _))

end OAI.NumberTheory.Langlands.LatticeModifications.Gold.Duty
