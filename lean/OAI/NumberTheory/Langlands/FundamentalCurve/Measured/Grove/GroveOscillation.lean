module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Grove.Wallet
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.StencilPrice

/-!
# Small-oscillation grades

On the spectrum-square, force small oscillation of finitely many
complex-valued functions by eliminating rectangles of disjoint
principal opens, keeping any strict supermartingale budget.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Grove

open PrimeSpectrum Topology

section
variable {R G : Type} [CommRing R] {S : Grove R G}
variable {rt : G} {p : G → ℝ} (hp : S.Cost rt p) {C : ℝ}
include hp

lemma Cost.separate (hc : p rt < C) (b c : R) (e : b*c = 0) :
    ∃ g, S.Reach rt g ∧ p g < C ∧ (b ∈ S.ann g ∨ c ∈ S.ann g) := by
  by_contra! h
  suffices C ≤ p rt from hc.not_ge this
  refine le_trans ?_ (hp.split (.refl _) b)
  rw [← S.mix_self rt b C]
  apply S.mix_mono
  · intro hs
    exact le_of_not_gt (fun hlt => (h _ (.ker hs) hlt).1 (S.ker_mem hs))
  · intro hs
    exact le_of_not_gt (fun hlt => (h _ (.quot hs) hlt).2
      (S.quot_mem hs (by rw [e]; exact Ideal.zero_mem _)))

lemma Cost.separate_all (hc : p rt < C) {ι : Type} (b c : ι → R) (e : ∀ i, b i * c i = 0)
    (s : Finset ι) :
    ∃ g, S.Reach rt g ∧ p g < C ∧ ∀ i ∈ s, b i ∈ S.ann g ∨ c i ∈ S.ann g := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨rt,.refl _,hc,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨g,r,hg,h⟩ := ih
    obtain ⟨t,r',ht,h'⟩ := (hp.reach r).separate hg _ _ (e i)
    refine ⟨t,r.trans r',ht,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact h'
    · exact (h j hj).imp (fun h => r'.ann h) (fun h => r'.ann h)

variable {D : Type} [MetricSpace D]

omit hp in
private lemma rectangles (f : C(PrimeSpectrum R, D)) (x y) (hne : f x ≠ f y) :
    ∃ b c, b*c = (0 : R) ∧ x ∈ basicOpen b ∧ y ∈ basicOpen c := by
  obtain ⟨u,v,hu,hv,hx,hy,hd⟩ := t2_separation hne
  obtain ⟨_,⟨b,rfl⟩,hx',hb⟩ := isTopologicalBasis_basic_opens.mem_nhds_iff.mp
    ((hu.preimage f.continuous).mem_nhds (show x ∈ f ⁻¹' u from hx))
  obtain ⟨_,⟨c,rfl⟩,hy',hc⟩ := isTopologicalBasis_basic_opens.mem_nhds_iff.mp
    ((hv.preimage f.continuous).mem_nhds (show y ∈ f ⁻¹' v from hy))
  have he : basicOpen (b*c) = ⊥ := by
    rw [basicOpen_mul]
    exact bot_unique fun z hz => Set.disjoint_left.mp hd (hb hz.1) (hc hz.2)
  obtain ⟨n,hn⟩ := (basicOpen_eq_bot_iff _).mp he
  rw [mul_pow] at hn
  exact ⟨_,_,hn,le_basicOpen_pow b n hx',le_basicOpen_pow c n hy'⟩

lemma Cost.oscillation (hc : p rt < C) (f : C(PrimeSpectrum R, D)) (ε : ℝ) (hε : 0 < ε) :
    ∃ g, S.Reach rt g ∧ p g < C ∧ ∀ x y : PrimeSpectrum R,
      S.ann g ≤ x.asIdeal → S.ann g ≤ y.asIdeal → dist (f x) (f y) < ε := by
  let ι := {z : R × R // z.1*z.2 = 0}
  let U (z : ι) := (basicOpen z.1.1 : Set (PrimeSpectrum R)) ×ˢ (basicOpen z.1.2 : Set (PrimeSpectrum R))
  have hd : IsCompact {z : PrimeSpectrum R × PrimeSpectrum R | ε ≤ dist (f z.1) (f z.2)} :=
    (isClosed_le continuous_const (by fun_prop)).isCompact
  obtain ⟨s,hs⟩ := hd.elim_finite_subcover U (fun z =>
    (basicOpen _).isOpen.prod (basicOpen _).isOpen) (by
      rintro ⟨x,y⟩ hxy
      obtain ⟨b,c,h,hx,hy⟩ := rectangles f x y (dist_pos.mp (hε.trans_le hxy))
      exact Set.mem_iUnion.mpr ⟨⟨(b,c),h⟩,hx,hy⟩)
  obtain ⟨g,r,hg,h⟩ := hp.separate_all hc (fun z : ι => z.1.1) _ (fun z => z.2) s
  refine ⟨_,r,hg,fun x y hx hy => lt_of_not_ge fun hxy => ?_⟩
  obtain ⟨z,hz,hx',hy'⟩ := Set.mem_iUnion₂.mp (hs (a := (x,y)) hxy)
  exact (h z hz).elim (fun h => hx' (hx h)) (fun h => hy' (hy h))

end

open CategoryTheory Forms

lemma Cost.flat {k : Type} [Field k] {R : CommAlgCat.{0} k} {G : Type}
    {S : Grove R G} {rt : G} {p : G → ℝ} (hp : S.Cost rt p)
    {C : ℝ} (hc : p rt < C) {ι : Type} [Fintype ι] (a : ι → Complexes R)
    {ε : ℝ} (he : 0 < ε) :
    ∃ g, S.Reach rt g ∧ p g < C ∧ ∀ {T} (f : R ⟶ T),
      (∀ x ∈ S.ann g, f x = 0) → ∀ i, Stencil.Flat (glaze f (a i)) ε := by
  let v : C(PrimeSpectrum R, ι → ℂ) := ⟨fun x i => a i x, by fun_prop⟩
  obtain ⟨g,r,hg,h⟩ := hp.oscillation hc v ε he
  refine ⟨g,r,hg,?_⟩
  intro T f hf i
  have hit (x : PrimeSpectrum T) : S.ann g ≤ (comap f.hom x).asIdeal := by
    intro y hy
    change f y ∈ x.asIdeal
    rw [hf y hy]
    exact x.asIdeal.zero_mem
  cases isEmpty_or_nonempty (PrimeSpectrum T) with
  | inl => exact ⟨0,(ContinuousMap.norm_le _ he.le).mpr (fun x => isEmptyElim x)⟩
  | inr ne =>
    obtain ⟨x⟩ := ne
    exact ⟨glaze f (a i) x,(ContinuousMap.norm_le _ he.le).mpr fun y => by
      change ‖glaze f (a i) y - glaze f (a i) x‖ ≤ ε
      rw [← dist_eq_norm]
      exact (dist_le_pi_dist (v _) (v _) i).trans (h _ _ (hit y) (hit x)).le⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Grove
