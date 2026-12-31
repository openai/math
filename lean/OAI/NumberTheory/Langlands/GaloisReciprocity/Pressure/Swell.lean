module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Float
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.AnnuliAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Marking
import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.LExt.Larger

/-!
# The promised frames supply ticket floats
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure

open ArithmeticGeometry.Langlands


open Annuli
open scoped Classical
variable {p : Nat.Primes} {F : GField}
open basin
variable {I Z : Type}
open Probe
variable {S : OpenSubgroup (AbsGal ℚ)}
open LinearAlgebra.Langlands.MatrixTape Filter _root_.Finset
variable {ι : Type} [Fintype ι] {dims : ι → ℕ} {L : Type}
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]


def tags (mark : S → Marker (Shape dims) L) (B : ℕ) (g : S) := (mark g).tag B

def halfCost (p : Nat.Primes) (k : ℕ) (sharp : Bool) :=
  rate k sharp / (2 * logPrime p)

lemma halfCost_nonneg (p : Nat.Primes) (k : ℕ) (sharp : Bool) :
    0 ≤ halfCost p k sharp := by
  refine div_nonneg (sum_nonneg ?_) (mul_nonneg (by norm_num) (logP_pos p).le)
  intro i _
  split <;> positivity

def Broad (K : LExt p) (test : Finset (QpBar p)) (H : ℝ) :=
  ∀ {I : Type} (s : Finset I) (g : I → Gp p), Set.InjOn (K.proj ∘ g) s →
    ∀ w : Gp p, (∀ i ∈ s, ¬ ∀ a ∈ test, w a = g i a) →
      ∑ i ∈ s, K.touch (K.proj w) (K.proj (g i)) ≤ 2*H

variable {n k B : ℕ} {α : Localizer p} {sharp : Bool}
  {test : Finset (QpBar p)} {H C ε η h T : ℝ}



lemma Crown_voucher [LExt.Theory p] [Fintype I]
    {P : Port p F (Shape dims) (Word L B)}
    {r : Patch F (Marker.Tag (Shape dims) (Word L B)) I} {w : I → Gp p}
    {f : Frame p dims L} {u : Post dims L}
    (hp : P.venue.Physical) (hf : P.addr = embed α F) (ha : 0 < r.amp)
    (hc : r.Crown α n w) (hb : Broad (basin F α) test H)
    (hu : Isometry u) (hg : ∀ i, r.tag i = (f.marker u (w i)).tag B)
    (ht : 0 < T) (hh : 0 < h)
    (ho : f.Offers Venue.Physical k sharp n B P.copies test ε η C T (basin F α) h) :
    P.Voucher r T H (halfCost p k sharp + ε) C η := by
  obtain ⟨d,hd,z,hz,hr⟩ := hc.roots
  obtain ⟨t,hs⟩ := ho u hu _ hp w hc.toCluster d hd z hz (r.rod p) (mul_pos ha (scale_pos ..))
    T ⟨ht,le_rfl⟩
  refine ⟨h,z,t,⟨hh,hf.symm ▸ hr,?_,hs.dom_radius,hs.admits,fun i => ?_⟩⟩
  · have he : P.raw r = f.raw P.venue u B P.copies ∘ w := by
      funext i; rw [Port.raw,hg];rfl
    rw [he,hc.row]
    exact hs.toValid
  · simp_rw [hc.distances]
    exact hb _ w hc.inj.injOn _ (fun j hj e => (mem_filter.mp hj).2 (hs.bundle i j e).symm)


variable [LExt.Theory p]
  {m : Modulation S} {mark : S → Marker (Shape dims) L}
  {s : Split S p.val}

lemma reserve_of {K : LExt p} {M : ℕ}
    (ht : 0 < T) (hh : 0 < h) (hb : Broad K test H)
    (offers : ∀ α g, m.b g ≠ 0 →
      ∃ f : Frame p dims L,
        f.Offers Venue.Physical k sharp n B M test ε η C T K h ∧
        ∃ u : Post dims L, Isometry u ∧
          ∀ w ∈ cut p n, mark (s.loc α w * g) = f.marker u w) :
    Reserve m (tags mark B) n s T M K H (halfCost p k sharp + ε) C η := by
  intro F α P hp hf hm he I _ r ha halo
  obtain ⟨g,hg,w,hc,hk⟩ := halo
  obtain ⟨f,ho,u,hu,heq⟩ := offers α g hg
  exact Crown_voucher hp hf ha hc (by rw [he]; exact hb) hu
    (fun i => (hk i).trans (congrArg (·.tag B) (heq _ (hc.cut i)))) ht hh
      (by rw [hm,he]; exact ho)

variable [Pricer]

/-- At the coefficient prime. Local-basin permit at arbitrary extensions
via further enlargement, after settings have been chosen. -/
theorem swell (hb : Baseline.Claim) (h : Guarantees p Venue.Physical)
    (hv : m.Good p.val) (hm : Probe.Marking.Valid mark m p.val k sharp)
    (hB : 0 < B)
    (A : ℝ) {R e : ℝ} (hr : 0 < R) (he : 0 < e) :
    ∃ η, 0 < η ∧ η ≤ R⁻¹ ∧
    ∀ᶠ M : ℕ in atTop, ∀ K₀ : LExt p, ∀ᶠ T in atTop, ∀ᶠ N in atTop,
      ∃ K ≥ K₀, Permit p m (tags mark B) ⟨R,η,M,T,N⟩ K A (2*halfCost p k sharp) e := by
  obtain ⟨n,hn⟩ : ∃ n, m.toll p = .ordinary n := by
    cases ht : m.toll p with
    | ordinary n => exact ⟨n,rfl⟩
    | marked M => exact ((hv.marked _ _ ht).away rfl).elim
  have o := hv.ordinary _ _ hn
  have hn0 : n ≠ 0 := fun h => (o.zero h).2 rfl
  have hn1 := o.ne_one
  obtain ⟨F,hF,hf⟩ := hm.frames n hn
  obtain ⟨test,hg⟩ := h k sharp n (by omega) F hF B hB
  obtain ⟨H,hH,K',hb'⟩ : ∃ H, 0 < H ∧ ∃ K', ∀ K ≥ K', Broad (p:=p) K test H := by
    obtain ⟨C,hC,hk⟩ := LExt.bundle_bound test
    obtain ⟨K,hk⟩ := eventually_atTop.1 hk
    refine ⟨C/2,by positivity,K,fun L hl => ?_⟩
    unfold Broad
    rw [show 2 * (C / 2) = C by ring]
    intro I
    exact hk L hl
  let σ := e/6
  have hσ : 0 < σ := by unfold σ; positivity
  obtain ⟨η,hη,hmsh⟩ := Mesh.ready hb hr hH.le
    (add_nonneg (halfCost_nonneg p k sharp) hσ.le) hσ
  refine ⟨min η R⁻¹, lt_min hη (inv_pos.mpr hr), min_le_right .., ?_⟩
  filter_upwards [hg σ η hσ hη] with M hM
  intro K₀
  obtain ⟨C,hC,hg⟩ := hM (K₀ ⊔ K')
  filter_upwards [hmsh C hC,eventually_gt_atTop 0] with T hmsh ht
  filter_upwards [hmsh] with N hmsh
  obtain ⟨δ,hδ,hδ'⟩ := shrink (2*(3*T)^2) he
  obtain ⟨K,hK,_,htax,_,hh⟩ := hg T δ ht hδ
  obtain ⟨h,hh,hpos⟩ := (hh.and self_mem_nhdsWithin).exists
  refine ⟨K,le_sup_left.trans hK,Float.permit (s:=hm.split)
    ⟨?_,hmsh,hη,hC,hσ,he,min_le_left ..,?_,?_⟩ hn o A⟩
  · refine reserve_of ht hpos (hb' _ (le_sup_right.trans hK)) ?_
    intro α g hng
    obtain ⟨f,hff,hu⟩ := hf α g hng
    exact ⟨f,hh f hff,hu⟩
  · unfold σ; exact (by ring : _ = _).le
  · rw [mul_comm 2, mul_assoc]
    exact hδ' ⟨K.tax_nonneg (by positivity),htax⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
