module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Slab

/-!
# Induction from slice labels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {I : Type}

def Face (P : Label D I → Prop) := ∀ ⦃p q r⦄, Plus p q r → (P r ↔ P p ∧ P q)

variable {P : Label D I → Prop}

theorem fills_slab (F : Family D) (hp : 0 < period D) {p : Label D I} (d : p.i ≠ p.j)
    {t} (ht : t ∈ range (time : D → ℝ)) (k : tsupport p.f ⊆ slice t) :
    ∃ q r c, Plus p q r ∧ Slab r t c := by
  obtain ⟨b,h⟩ := p.test.hasCompactSupport.exists_bound_of_continuous p.test.continuous
  let c := b * period D
  let r := slab F hp d t c
  have s : Slab r t c := slab_spec F hp d ht (mul_nonneg ((norm_nonneg _).trans (h 1)) hp.le)
  have m (x) : p.f x ≤ r.f x := by
    by_cases e : p.f x = 0
    · rw [e]; exact r.test.nonneg _
    rw [s.on_slice (show time x = t from k (subset_tsupport _ e))]
    exact ((le_abs_self _).trans (h x)).trans_eq (mul_div_cancel_right₀ _ hp.ne').symm
  let q := Label.edge p.i p.j d (r.f-p.f) {
    continuous := r.test.continuous.sub p.test.continuous
    hasCompactSupport := r.test.hasCompactSupport.sub p.test.hasCompactSupport
    nonneg := fun x => sub_nonneg.mpr (m x)
    support := subset_univ _ }
  exact ⟨q,r,c,⟨rfl,rfl,rfl,rfl,(add_sub_cancel p.f r.f).symm⟩,s⟩

theorem Face.induct (e : Face P) (F : Family D) (hp : 0 < period D)
    {J : Set ℝ} (hJ : 0 ∈ J)
    (s : ∀ p t c, t ∈ J → Slab p t c → P p)
    {p : Label D I} (d : p.i ≠ p.j) (k : tsupport p.f ⊆ time ⁻¹' J) :
    P p := by
  have y {q : Label D I} (i : q.i = p.i) (j : q.j = p.j)
      {t} (ht : t ∈ range (time : D → ℝ)) (h : t ∈ J) (m : tsupport q.f ⊆ slice t) :
      P q := by
    obtain ⟨_,_,_,a,b⟩ := fills_slab F hp (by rwa [i,j]) ht m
    exact ((e a).mp (s _ _ _ h b)).1
  exact cut_induction p P
    (fun _ i j m => y i j ⟨1,time_one⟩ hJ (m.trans (empty_subset _)))
    (fun _ _ _ _ _ a b c => (e a).mpr ⟨b,c⟩)
    (fun x hx => ⟨slice (time x),(F.slice_open hp _).mem_nhds rfl,
      fun _ i j => y i j ⟨x,rfl⟩ (k hx)⟩)

variable {L : Type} [Lattice L] [Ranked L] [Window L]
  {o : L} {A : Label D I → Clip L}

theorem Valid.tight_face (g : Valid o A) : Face (fun p => (A p).Tight) := by
  intro p q r h
  constructor
  · intro t
    have a : p.f ≤ r.f := by rw [h.add]; exact fun _ => le_add_of_nonneg_right (q.test.nonneg _)
    have b : q.f ≤ r.f := by rw [h.add]; exact fun _ => le_add_of_nonneg_left (p.test.nonneg _)
    exact ⟨(g.mono _ _ h.li h.lj a).tight (g.stationary _) t,
      (g.mono _ _ h.ri h.rj b).tight (g.stationary _) t⟩
  · rintro ⟨a,b⟩
    exact (g.same_mul _ _ _ h.li h.lj h.ri h.rj h.add).below.tight
      (g.stationary _) (a.mul b)

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
