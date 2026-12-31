module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Permit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Crown

/-!
# A ticket float ensures permits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure


open Annuli
open scoped Classical
variable {p : Nat.Primes} {F : GField}
open basin
variable {I Z : Type}
open Probe
variable {S : OpenSubgroup (AbsGal ℚ)}
open ArithmeticGeometry.Langlands.Marker
variable {ι W : Type} [Fintype ι] [AddCommGroup W] [Finite W]

/-- A package of vouchers for all crowned patches with halo,
at one time and local extension. -/
def Reserve (m : Modulation S) (tag : S → Tag ι W) (n : ℕ) (s : Split S p.val)
    (T : ℝ) (M : ℕ) (K : LExt p) (H D C η : ℝ) : Prop :=
  ∀ {F : GField} {α : Localizer p} {P : Port p F ι W},
    P.venue.Physical → P.addr = embed α F → P.copies = M → basin F α = K →
    ∀ {I : Type} [Fintype I] {k : Patch F (Tag ι W) I}, 0 < k.amp →
      k.Halo α n s m tag → P.Voucher k T H D C η

/-- Exact settings including mesh and shrunken taxes. -/
structure Float (m : Modulation S) (tag : S → Tag ι W) (n : ℕ) (s : Split S p.val)
    (t : Clock) (K : LExt p) (d e H D C η σ : ℝ) : Prop where
  reserve : Reserve m tag n s t.T t.M K H D C η
  mesh : Mesh t.R H D σ η C t.T t.N
  eta : 0 < η
  pos : 0 < C
  sigma : 0 < σ
  error : 0 < e
  relax : t.η ≤ η
  pay : 2*(D+2*σ) ≤ d+e
  tax : 2 * K.tax n * (3*t.T)^2 ≤ e

namespace Float

variable {m : Modulation S} {tag : S → Tag ι W} {n : ℕ} {s : Split S p.val}
  {t : Clock} {K : LExt p} {d e H D C η σ : ℝ}


variable (h : Float m tag n s t K d e H D C η σ)
include h

section
variable {P : Port p F ι W} {α : Localizer p} {r : Rates} {δ l A B : ℝ}
    (hp : P.Timed α r t K d e δ)
include hp

lemma checkout [Fintype I] {k : Patch F (Tag ι W) I}
    (hl : 0 < l) (hs : l ≤ logPrime p)
    (ha : 0 < k.amp) (hw : k.u l * r.round.Q < P.w)
    (hc : (r.ρ-1)*K.row n*(3*t.T)^2 ≤ σ)
    (hk : k.Halo α n s m tag) :
    P.Checkout k r.round (r.rate+r.ε) r.ρ l t.R H D σ η C := by
  refine ⟨?_,?_,?_,h.eta,h.pos,ha,hl,hs,hw,?_,?_⟩
  · rw [hp.T]
    exact h.reserve hp.physical hp.focused hp.copies hp.place ha hk
  · rw [hp.T,hp.N]; exact h.mesh
  · exact { hp.clip with approx := fun x => (hp.clip.approx x).trans h.relax }
  · obtain ⟨_,_,_,hk',_⟩ := hk
    rwa [hk'.row,hp.place,Round.Q,hp.T]
  · rw [hp.rate,hp.error]; exact h.pay


lemma sea [LExt.Theory p] {ℓ : ℕ} (o : m.Ordinary ℓ p n)
    (hc : (r.ρ-1)*K.row n*(3*t.T)^2 ≤ σ) :
    P.Sea α m tag r l A B n := by
  intro I _ c v
  refine ⟨?_,?_⟩
  · simp only [Leaf.Island.chart,hp.error,Round.Q,hp.T]
    rw [mul_comm ((basin F α).ht _), ← LExt.tax,hp.place]
    exact h.tax
  intro i J _ f hf
  have hv := v.safe.toFits
  have hs := hv.short
  rw [bank_eq] at hs
  refine ⟨_,_,_,_,_,_,h.checkout (k:=v.ring n i f) hp hv.len hs (hv.pos i)
    ?_ hc ((v.packed_o o).halo hf v.toPaint s)⟩
  change (c i).amp * grain F l * _ < _
  rw [mul_comm _ (grain ..),mul_assoc]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hv.one i) (grain_pos _ hv.len).le) hv.wide

end

lemma permit [LExt.Theory p] {ℓ : ℕ} (ht : m.toll p = .ordinary n)
    (o : m.Ordinary ℓ p n) (A : ℝ) :
    Permit p m tag t K A d e := by
  obtain ⟨_,hδ,hs⟩ := shrink (K.row n*(3*t.T)^2) h.sigma
  refine Permit.with_size n (fun _ => h.error) hδ fun hp hsize =>
    Port.sail_o hsize ht o (.inr (h.sea hp o ?_))
  rw [mul_assoc]; exact hs hp.excess

end Float

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
