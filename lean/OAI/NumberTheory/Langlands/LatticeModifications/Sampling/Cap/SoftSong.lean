module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Cap.Canvas.RingSong
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Cap.Lights
import OAI.AlgebraicGeometry.Langlands.Berk.FinitePush

/-!
# Rhyme with low total warmth
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands.Affinoid

namespace Cap

open AlgebraicGeometry.Langlands
open Silk

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] {r : ℕ}


open Berk Canvas

variable {ω s : ℝ} {v : Vec r K → ℝ}
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]

lemma Warm.total (h : Warm ω s v) (ca : IsCurve A)
    {ι : Type} [Nonempty ι] (p : Finset ι)
    (l : ι → Vec r A) (hl : ∀ i (z : A →ₐ[K] K), Around ω (z ∘ l i)) :
    WPSHOn (inner K A) (fun z => -∑ i ∈ p, v (z ∘ l i)) := by
  have : IsDedekindDomain A := ca.1
  have t (i) := h.curve (l i) (hl i) ca
  simp_rw [← Finset.sum_neg_distrib]
  exact WPSHOn.sum (fun x hx => (t (Classical.ofNonempty) x hx).covered)
    (fun i _ => t i)

variable {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]

private lemma combine {t : A} {c} (m : BoxModel K t c) (hc : (unit K).closed ⊆ interior c.set)
    {f : A →ₐ[K] B} (hf : f.Finite) (hi : Function.Injective f)
    {u v} (hu : WPSHOn (inner K B) u) (hv : WPSHOn (inner K A) v)
    {x : B →ₐ[K] K} (hx : x.comp f = m.point 0)
    {r} (h : r < u x + v (m.point 1)) :
    ∃ z, r < u z + v (z.comp f) := by
  have p := fullFibers_finite f hf hi
  have w := WPSHOn.push_finite f hf hi hu (fun _ e => (hv _ e).covered)
  have t (z : A →ₐ[K] K) : WPSHOn (map f ⁻¹' {pt z}) u := by
    intro a e
    apply hu
    apply (map_mem_inner_iff f hf a).mp
    rw [show map f a = _ from e]
    exact pt_mem_inner _
  have l := p.le_push (w := x) (t _)
  rw [hx] at l
  obtain ⟨z,hz⟩ := meet_disk m hc w hv r (h.trans_le (add_le_add_left l _))
  obtain ⟨y,rfl,ey⟩ := (p.push_spec (t z)).1
  exact ⟨y,by rwa [ey]⟩

variable {n : ℕ}

lemma Warm.soft_song (h : Warm ω s v) (hw : 0 < ω) (F : Canvas K r n)
    {x} (hx : Spin x) {δ} (lt : v x < δ)
    (p : Finset (Fin (n^r))) :
    ∃ y w, Spin y ∧ F.Rhyme y w ∧ ∑ i ∈ p, v (w i) ≤ p.card * δ := by
  induction p using Finset.induction_on with
  | empty =>
    obtain ⟨w,t,-⟩ := F.rhyme (1 : Vec _ K)
    exact ⟨_,_, fun i => by simp, t, by simp⟩
  | insert i p hi ih =>
    obtain ⟨y,w,dy,hR,low⟩ := ih
    have spin := (hR.shows i).spin fun j => (dy j).le
    obtain ⟨u,-,lu,bu⟩ := h.low_any hw hx lt _ spin
    obtain ⟨A,t,c,m,l,ca,hc,blur,w0,w1⟩ := tie bu
    have sl z := (blur z).symm.spin spin
    have : IsDedekindDomain A := ca.1
    have unit : IsUnit (∏ j, l j) := by
      rw [isUnit_iff K]
      intro z
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => (sl z).ne j
    obtain ⟨g,hg⟩ := hoop_hom l sl
    have eg : g ∘ rim K = l := funext hg
    let a := g ∘ F.tap
    have ha : F.Shows l a := eg ▸ F.shows_tap.map g
    have e : m.point 0 ∘ a = y := by
      apply (ha.map (m.point 0)).unique
      · rw [w0]; exact hR.shows i
      simpa using unit.map (m.point 0)
    rw [← e] at hR
    obtain ⟨B,f,z,b,cb,hf,fi,ez,hb,eb,bi⟩ := verse ca _ a hR l ha i w0
    have persist (z : A →ₐ[K] K) : Spin (z ∘ a) := by
      have b : Blur (z.comp g ∘ rim K) ((m.point 0).comp g ∘ rim K) := by
        change Blur (z ∘ g ∘ rim K) (m.point 0 ∘ g ∘ rim K)
        rw [eg, w0]
        exact blur z
      rw [← e] at dy
      have b' : Blur (z ∘ a) (m.point 0 ∘ a) :=
        fun j => (F.tap_taut j).lipschitz _ _ b
      exact b'.symm.spin dy
    have : Nonempty (Fin (n^r)) := ⟨i⟩
    have psh := h.total cb p b (fun j z => around_of_spin hw
      (((hb.map z).shows j).spin (fun k => (persist (z.comp f) k).le)))
    have psh' := h.curve l (fun z => around_of_spin hw (sl _)) ca
    have l0 : -(((p.card:ℝ)+1)*δ) < -(∑ j ∈ p, v (z ∘ b j)) + -v (m.point 1 ∘ l) := by
      simp_rw [eb,w1]
      linarith
    obtain ⟨u,hu⟩ := combine m hc hf fi psh psh' ez l0
    refine ⟨_,_,persist (u.comp f),hb.map u,?_⟩
    rw [Finset.sum_insert hi, bi, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    change v (u.comp f ∘ l) + _ ≤ _
    linarith

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Cap
