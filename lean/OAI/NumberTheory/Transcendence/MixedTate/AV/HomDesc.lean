module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.AV
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Twist
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.Transcendence.MixedTate.AV.FieldDescent
import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange

/-!
# Descent by torsion or Lie rationality

A morphism is determined by its action on torsion if the complex
source is connected and the lattice spans the Lie algebra (over ℂ).
Thus it descends along extensions of algebraically closed fields.

Over an arbitrary subfield: descent by Lie rationality.
-/

public section
open CategoryTheory AlgebraicGeometry Filter Topology

namespace OAI.NumberTheory.Transcendence.AGp

section
variable [ExpTheory]
    {S : Scheme.{0}} {G : AGp S} {s : S.pt ℂ}

lemma eq_of_exp_inv_nat {v w : G.Lie s}
    (h : ∀ n : ℕ, 0 < n → G.exp s ((n : ℂ)⁻¹ • v) = G.exp s ((n : ℂ)⁻¹ • w)) :
    v = w := by
  obtain ⟨e,he,eq⟩ := exp_chart (0 : G.Lie s)
  have ev (x : G.Lie s) : ∀ᶠ n : ℕ in atTop, (n : ℂ)⁻¹ • x ∈ e.source := by
    have t : Tendsto (fun n : ℕ => (n : ℂ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_nhds_zero_nat
    exact (t.smul_const x).eventually (e.open_source.eventually_mem (by simpa))
  obtain ⟨n,hn,hv,hw⟩ := ((eventually_gt_atTop 0).and ((ev v).and (ev w))).exists
  have hne : (n : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  have ht := h n hn
  rw [← eq] at ht
  exact smul_right_injective _ hne (e.injOn hv hw ht)
end

variable {k K : Type} [Field k] [Field K]
    {G H : AGp (Sp K)} {G' H' : AGp (Sp k)} {u : Sp K ⟶ Sp k}

lemma hom_ext_torsion [ExpTheory] (q : (Sp K).pt ℂ)
    [PreconnectedSpace (G.pt q)]
    (span : Submodule.span ℂ (G.lattice q : Set (G.Lie q)) = ⊤)
    {f g : G ⟶ H}
    (h : ∀ n : ℕ, 0 < n → ∀ x : G.pt q, n • x = 0 → f.pt q x = g.pt q x) :
    f = g := by
  apply d_injective_of_connected q
  refine LinearMap.ext_on span fun {v} hv => eq_of_exp_inv_nat fun n hn => ?_
  rw [← map_smul, ← map_smul, ← pt_exp, ← pt_exp]
  apply h n hn
  rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_inv_smul₀ (Nat.cast_ne_zero.mpr hn.ne')]
  exact mem_lattice.mp hv

namespace Cart

variable (a : Cart u G G') (b : Cart u H H')

lemma exists_liftRat_of_torsion [CharZero k] [IsAlgClosed k]
    (n : ℕ) (hn : 0 < n) {L : Type} [Field L] {q : (Sp K).pt L} {x : G.pt q} (h : n • x = 0) :
    ∃ y, G.ratMap q (a.liftRat y) = x := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨y,hy⟩ := exists_map_of_division (n := n) (u.pt q).toRingHom
    (s := Sp.pt (.id k)) (by simp) (a.pt rfl x) 0 (by rw [← map_nsmul,h,map_zero,map_zero])
  exact ⟨y, (a.pt rfl).injective (by rw [pt_ratMap_liftRat]; exact hy)⟩

lemma liftRat_torsion [CharZero k] [IsAlgClosed k] (σ : Sp K ⟶ Sp K) (e : σ ≫ u = u)
    (n : ℕ) (hn : 0 < n) {x : G.ratPt} (h : n • x = 0) :
    (a.twist σ e).liftRat x = x := by
  obtain ⟨y,rfl⟩ := a.exists_liftRat_of_torsion n hn h
  rw [ratMap_id, twist_liftRat]

variable [ExpTheory]

lemma exists_comm_of_span [IsAlgClosed k] [IsAlgClosed K]
    (q : (Sp K).pt ℂ) [PreconnectedSpace (G.pt q)]
    (span : Submodule.span ℂ (G.lattice q : Set (G.Lie q)) = ⊤)
    (f : G ⟶ H) : ∃ g, a.Comm b f g := by
  have : CharZero k := (u.pt q).toRingHom.charZero
  apply a.exists_comm_galois b
  intro σ e
  rw [comm_iff_liftMap]
  apply hom_ext_torsion q span
  intro n hn x hx
  obtain ⟨y,rfl⟩ := a.exists_liftRat_of_torsion n hn hx
  have hy : n • a.liftRat y = 0 := (G.ratMap_injective q) (by rw [map_nsmul, hx, map_zero])
  have h : n • f.pt _ (a.liftRat y) = 0 := by rw [← map_nsmul, hy, map_zero]
  rw [pt_ratMap,pt_ratMap]
  congr 1
  simpa only [twist_liftRat, b.liftRat_torsion σ e n hn h] using
    (a.twist σ e).liftMap_pt_liftRat (b.twist σ e) f (a.liftRat y)

lemma exists_comm_of_lie [IsAlgClosed K] (q : (Sp K).pt ℂ)
    (hG : G.Good) (f : G ⟶ H)
    (h : ∀ x, ∃ y, f.d _ (a.liftLie x) = b.liftLie y) :
    ∃ g, a.Comm b f g := by
  have : CharZero k := (u.pt q).toRingHom.charZero
  apply a.exists_comm_galois b
  intro σ e
  rw [comm_iff_liftMap]
  apply hG.d_injective' q (Sp.pt (.id K))
  apply LinearMap.ext_on a.span_liftLie
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := h x
  simpa only [twist_liftLie, hy] using
    (a.twist σ e).liftMap_d_liftLie (b.twist σ e) f (a.liftLie x)

end Cart

variable [ExpTheory]

local notation "ι" => Sp.pt (RingHom.id ℂ)

theorem full_of_complex
    (C : ∀ {A B : AGp (Sp ℂ)}, A.AbVar → B.AbVar → ∀ (l : A.Lie ι →ₗ[ℂ] B.Lie ι),
      (∀ v ∈ A.lattice ι, l v ∈ B.lattice ι) → ∃ f : A ⟶ B, f.d ι = l)
    {q : (Sp K).pt ℂ} (hG : G.AbVar) (hH : H.AbVar) (l : G.Lie q →ₗ[ℂ] H.Lie q)
    (hl : ∀ v ∈ G.lattice q, l v ∈ H.lattice q)
    (extra : IsAlgClosed K ∨ ∀ x, ∃ y, l (G.extend q x) = H.extend q y) :
    ∃ f : G ⟶ H, f.d q = l := by
  let a := G.cart q.hom
  let b := H.cart q.hom
  have e := q.pt_hom_id
  have hA := hG.baseChange q.hom
  obtain ⟨f,hf⟩ := C hA (hH.baseChange q.hom)
    ((b.d e).symm.toLinearMap ∘ₗ l ∘ₗ (a.d e).toLinearMap)
    (fun v hv => (b.symm_d_mem_lattice e _).mpr (hl _ ((a.d_mem_lattice e v).mpr hv)))
  have df (v) : b.d e (f.d ι v) = l (a.d e v) := by simp [hf]
  suffices ∃ g, a.Comm b f g from by
    obtain ⟨g,hg⟩ := this
    refine ⟨g, LinearMap.ext fun v => ?_⟩
    obtain ⟨w,rfl⟩ := (a.d e).surjective v
    rw [← hg.d, df]
  rcases extra with _|h
  · have := hA.connected ι
    exact a.exists_comm_of_span b ι (hA.span_lattice_complex ι) f
  · refine a.exists_comm_of_lie b ι hA.toGood f ?_
    intro x
    obtain ⟨y,hy⟩ := h x
    exact ⟨y, (b.d e).injective (by rw [df, Cart.d_liftLie, Cart.d_liftLie, hy])⟩

variable [HomTheory] {q : (Sp K).pt ℂ}

theorem hom_of_ratLie
    (hG : G.AbVar) (hH : H.AbVar) (l : G.Lie q →ₗ[ℂ] H.Lie q)
    (hl : ∀ v ∈ G.lattice q, l v ∈ H.lattice q)
    (h : ∀ x, ∃ y, l (G.extend q x) = H.extend q y) :
    ∃ f : G ⟶ H, f.d q = l :=
  full_of_complex (fun hA hB => HomTheory.full hA hB) hG hH l hl (.inr h)

theorem hom_nsmul_of_ratLie
    (hG : G.AbVar) (hH : H.AbVar) (l : G.Lie q →ₗ[ℂ] H.Lie q)
    (hl : ∀ v ∈ G.latticeQ q, l v ∈ H.latticeQ q)
    (h : ∀ x, ∃ y, l (G.extend q x) = H.extend q y) :
    ∃ n : ℕ, 0 < n ∧ ∃ f : G ⟶ H, f.d q = n • l := by
  obtain ⟨n,hn,h'⟩ := exists_nsmul_maps_lattice hl
  refine ⟨n,hn,hom_of_ratLie hG hH _ h' fun x => ?_⟩
  obtain ⟨y,hy⟩ := h x
  exact ⟨n • y, by rw [LinearMap.smul_apply,hy,map_nsmul]⟩

end OAI.NumberTheory.Transcendence.AGp
