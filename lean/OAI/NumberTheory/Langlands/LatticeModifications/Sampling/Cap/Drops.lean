module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Cap.Canvas.CanvasFiber
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Cap.Sketch
import OAI.AlgebraicGeometry.Langlands.Affinoid.Glass

/-!
# Counting solutions inside a cap
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands.Affinoid

namespace Cap

open AlgebraicGeometry.Langlands ArithmeticGeometry.Langlands
open Silk

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] {r : ℕ}


def Drop (f : Vec r (T K r)) (D : ℝ) (z : Vec r K) : Prop :=
  ∃ x : Leaf K r, coords x = z ∧ ∀ l, ‖x (f l)‖ ≤ Real.exp (-D)

open Canvas TateAlg
variable {n q d : ℕ} {F : Canvas K r n} {y : Vec r K} {z : Fin (n^r) → Vec r K}

private lemma clipped (f : Vec r (T K r)) (D : ℝ) (h : F.Rhyme y z)
    {B : Type} [CommRing B] [Algebra K B] [Module.Finite K B]
    (t : K) (ht : ‖t‖ = Real.exp (-D))
    (π : pool K (t⁻¹ • f) →ₐ[K] B) (hp : Function.Surjective π)
    (e : ∀ l, π (poolIn K _ (F.tap l)) = algebraMap K _ (y l)) :
    Module.finrank K B ≤ Nat.card {i // Drop f D (z i)} := by
  let u := π.comp (poolIn K _)
  have hy : u ∘ F.tap = algebraMap K B ∘ y := funext e
  obtain ⟨g,-,hg⟩ := F.grain_lift (Algebra.ofId K B) y (u ∘ rim K) (hy ▸ F.shows_tap.map u)
  have surj : Function.Surjective g := by
    apply TestsUnique.surjective
    intro A a b hab
    suffices p : a.comp π = b.comp π by
      apply AlgHom.ext
      intro x
      obtain ⟨x,rfl⟩ := hp x
      exact AlgHom.congr_fun p x
    have q : a.comp u = b.comp u := by
      apply hoop_ext
      intro i
      have ei : g (F.grain y i) = u (rim K i) := congrFun hg i
      rw [AlgHom.comp_apply,AlgHom.comp_apply b,← ei]
      exact (AlgHom.congr_fun hab (F.grain y i))
    exact pool_ext fun x => AlgHom.congr_fun q x
  obtain ⟨r,hc,hr⟩ := h.concert
  refine hc.slice g surj _ fun i w ew => ?_
  refine ⟨w.comp u, ?_, fun l => ?_⟩
  · rw [← hr, ew]
    change w ∘ (u ∘ rim K) = _
    rw [← hg]
    rfl
  have hlt : ‖(w.comp u) ((t⁻¹ • f) l)‖ ≤ 1 := pool_le _ _ (w.comp π) l
  rwa [Pi.smul_apply,map_smul,norm_smul,norm_inv,ht,inv_mul_le_iff₀ (by positivity),mul_one] at hlt

private lemma pulse_count (f : Vec r (T K r)) (D : ℝ) (h : F.Rhyme y z)
    (t : K) (ht : ‖t‖ = Real.exp (-D))
    (g : TateAlg (Fin r) K →ₐ[K] pool K (t⁻¹ • f))
    (hd : Degree g d)
    (eqn : ∀ l, poolIn K (t⁻¹ • f) (F.tap l) = t ^ q • g (X l))
    (hy : ∀ l, ‖y l‖ ≤ Real.exp (-(q * D))) :
    d ≤ Nat.card {i // Drop f D (z i)} := by
  have e : ‖t ^ q‖ = Real.exp (-(q * D)) := by rw [norm_pow, ht, ← Real.exp_nat_mul, mul_neg]
  have ne : t ^ q ≠ 0 := norm_pos_iff.mp (by rw [e]; positivity)
  obtain ⟨p,hp⟩ := disk_pt (fun i => y i / t ^ q) (fun l => by
    rw [norm_div, e, div_le_one (by positivity)]
    exact hy l)
  obtain ⟨_,hB⟩ := hd.fiberAlg p
  rw [← hB]
  refine clipped _ _ h _ ht (fiberMap g p) (fiberMap_surjective g p) fun l => ?_
  rw [eqn, map_smul, fiberMap_apply, hp, Algebra.smul_def (t^q),
    ← map_mul, mul_div_cancel₀ _ ne]

variable {I : Type} {f : I → Vec r (T K r)}
  {C D : ℝ} {c : K} {k : ℕ}

def Heavy (F : Canvas K r n) (f : I → Vec r (T K r))
    (ps : List I) (D : ℝ) (q d : ℕ) : Prop :=
  ∀ {y z}, F.Rhyme y z → (∀ l, ‖y l‖ ≤ Real.exp (-(q * D))) →
    ps.length * d * q ^ r ≤ Nat.card {a // ∃ i ∈ ps, Drop (f i) D (z a)}

private lemma Sketch.heavy (W : Sketch f c D q n k)
    (L : Loom f C d)
    (deg : ∀ i, Stroke K (c⁻¹ • f i) d)
    (hc : ‖c‖ = Real.exp (-C)) (t : K) (ht : ‖t‖ = Real.exp (-D))
    (hq : 0 < q) (hCD : C < D) (gap : (q+1:ℝ)*C < D) :
    Heavy W.cloth f (List.ofFn W.slot) D q d := by
  intro y z h hy
  have lt : ‖t / c‖ ^ (q+1) < ‖t‖ ^ q := by
    rw [norm_div, ht, hc, ← Real.exp_sub, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
      Real.exp_lt_exp]
    push_cast
    linarith
  let P (i) := {a // Drop (f (W.slot i)) D (z a)}
  have count (i) : q ^ r * d ≤ Nat.card (P i) := by
    have h₁ : c ≠ 0 := norm_pos_iff.mp (by rw [hc]; positivity)
    have h₂ : t ≠ 0 := norm_pos_iff.mp (by rw [ht]; positivity)
    have h₃ : ‖t‖ ≤ ‖c‖ := by rw [ht,hc,Real.exp_le_exp]; linarith
    have b (x : Leaf K r) (l) : ‖x (f (W.slot i) l ^ q - W.cloth.tap l)‖ ≤ 1 := by
      rw [map_sub,map_pow]
      apply NA.sub_le _ (W.cloth.tap_taut l x)
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (L.bound _ _ l)
    obtain ⟨g,hg,eg⟩ := (deg (W.slot i)).spiced hq _ _ (hoop_par _ _) b c t h₁ h₂ h₃ lt
      (fun l => dab_zero_iff.mp (W.fits i l))
    rw [Nat.card_fin] at hg
    exact pulse_count _ _ h t ht g hg eg hy
  rw [List.length_ofFn]
  trans Nat.card (Σ i, P i)
  · rw [Nat.card_sigma]
    have := Finset.sum_le_sum (s := Finset.univ) (fun i _ => count i)
    rw [mul_assoc,mul_comm d]
    simpa using this
  refine Nat.card_le_card_of_injective
    (fun ⟨i,a⟩ => ⟨a.val, _, List.mem_ofFn.mpr ⟨i,rfl⟩, a.2⟩) ?_
  rintro ⟨i,⟨a,x,ex,hx⟩⟩ ⟨j,⟨b,y,ey,hy⟩⟩ he
  obtain rfl : a = b := congrArg Subtype.val he
  obtain rfl : x = y := hoop_ext (fun _ => congrFun (ex.trans ey.symm) _)
  obtain rfl := W.disj x i j hx hy
  rfl

lemma heavy {p : ℕ} {ε s j : ℝ}
    (b : Budget r q p d ε s j)
    (hr : 0 < r) (hq : 0 < q) (hd : 0 < d)
    (L : Loom f C d) (hCD : C < D) (gap : (q+1:ℝ)*C < D) (hv : vg K D) :
    ∃ (F : Canvas K r b.n) (ps : List I), ps.length = b.N ∧ Heavy F f ps D q d := by
  obtain ⟨c,hc,deg⟩ := L.degree
  obtain ⟨t,ht⟩ := hv
  obtain ⟨W⟩ := sketch b L deg hc hr hd hCD ht
  exact ⟨_, _, List.length_ofFn, W.heavy L deg hc t ht hq hCD gap⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Cap
