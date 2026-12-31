module

import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabOps

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Chart.Admit
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Passport
public import OAI.NumberTheory.Langlands.LatticeModifications.TreeRootUP
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Quiet
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.QuietBook

/-!
# A window into the interior

Admissibility through a book, including uniform bounds on both
entry and exit arrows.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab

open CategoryTheory DG Filter Topology

variable {I : Type} {U : UFrame I}
  {ι κ ν : Type} {L : Lab ι} {M : Lab κ}

/-- Uniform quiet passage from the transported base point. -/
def Window [Finite κ] (U : UFrame I) (A : I → Venue M) (L : Lab ι) (p : Route ι κ) : Prop :=
  ∃ (u : I → κ → ℂ) (v : κ → ℂ), Tendsto u U.f (𝓝 v) ∧
    (∀ᶠ i in U.f, (A i).P.Quiet (u i)) ∧ p L.base + v ∈ M.tube

namespace Window

variable [Finite κ]
variable {A : I → Venue M} {p : Route ι κ} {d : ℕ}

lemma id (U : UFrame I) (A : I → Venue M) : Window U A M (.id κ) := by
  refine ⟨_, 0, tendsto_const_nhds, .of_forall (fun _ => Chart.quiet_zero _), ?_⟩
  rw [add_zero]
  exact M.base_mem

lemma of_span [Finite ν] (hp : p.Safe L M)
    {f : (κ → ℝ) →ₗ[ℝ] (ν → ℝ)} {g : I → (κ → ℝ) →ₗ[ℝ] (ν → ℝ)}
    (hs : Function.Surjective (f.comp p.vec))
    (t : ∀ x, Tendsto (fun i => g i x) U.f (𝓝 (f x)))
    (n : ∀ᶠ i in U.f, (A i).P.Nominal (g i)) :
    Window U A L p := by
  let := Fintype.ofFinite κ
  let := Fintype.ofFinite ν
  obtain ⟨x,e⟩ := hs (f M.unit)
  let a := M.unit - p.vec x
  have z : f a = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr e.symm
  have ti : Tendsto (fun r : ℝ => L.base - r • ic x) (𝓝 0) (𝓝 L.base) := by
    simpa using (show Continuous (fun r : ℝ => L.base - r • ic x) by fun_prop).tendsto 0
  obtain ⟨r,hr,h⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from eventually_mem_nhdsWithin).and
    ((ti.mono_left nhdsWithin_le_nhds).eventually (L.open_tube.mem_nhds L.base_mem))).exists
  change L.base - r • ic x ∈ L.tube at h
  obtain ⟨u,tu,hu⟩ := exists_approx_kernel (p := f) (fun w => by
    obtain ⟨b,e⟩ := hs w; exact ⟨_,e⟩) t (x := r • a) (by rw [map_smul,z,smul_zero])
  refine ⟨_,_,(continuous_ic.tendsto _).comp tu, (hu.and n).mono fun _ hi =>
    Chart.Quiet.ic_of_silent (hi.2 hi.1), ?_⟩
  have k := hp.maps_closed (L.tube_subset_ctube h)
  rw [mem_ctube,p.im_run,map_sub,map_smul,im_ic,map_sub,map_smul] at k
  rw [mem_tube,map_add,p.im_run,im_ic]
  apply Eq.mp _ (k.add_pos (M.unit_pos.smul hr))
  exact congrArg M.Pos (by rw [show a = M.unit - p.vec x from rfl, smul_sub]; abel)

lemma admits [BookLaw] (h : Window U A L p) (hp : p.Safe L M)
    (a : (Catalog.family U A).Stock d) :
    (Catalog.family U A).book.P.Admits L p := by
  obtain ⟨u,v,t,q,m⟩ := h
  exact (a.inPrint.quiet t (q.mono fun _ qi _ => qi)).admits a.inPrint.bench hp m

/-- A redeeming price uniformly within finite reach of the base. -/
lemma bounds (h : Window U A L p) (hp : p.Safe L M) (d : ℕ) :
    ∃ s : ℝ, 0 ≤ s ∧ ∀ᶠ i in U.f, (A i).P.Bench d →
      ∃ w, (A i).P.Redeems (p L.base) w ∧
        M.FitsC (M.base - w) (s • im w) ∧ M.FitsC (w - M.base) (s • im M.base) := by
  obtain ⟨u,v,t,q,m⟩ := h
  obtain ⟨K,k,n,sub⟩ := exists_compact_subset M.open_tube m
  rw [mem_interior_iff_mem_nhds] at n
  let S := insert M.base K
  have c : IsCompact S := k.insert _
  have b : M.base ∈ S := Set.mem_insert _ _
  have inc : S ⊆ M.tube := Set.insert_subset_iff.mpr ⟨M.base_mem,sub⟩
  obtain ⟨s,hs,f⟩ := compact_fitsC
    ((c.prod c).image (continuous_fst.sub continuous_snd))
    (c.image continuous_im)
    (show ∀ z ∈ im '' S, M.Pos z from by
      rintro _ ⟨x,hx,rfl⟩; exact inc hx)
  refine ⟨s,hs.le,?_⟩
  filter_upwards [q,(tendsto_const_nhds.add t) n] with i qi mi bench
  have g : p L.base + u i ∈ S := Set.mem_insert_of_mem _ mi
  exact ⟨_,(show (A i).P.Quiet ((p L.base + u i) - p L.base) by simpa).redeems bench
    (hp.maps_closed (L.tube_subset_ctube L.base_mem)) (inc g),
    f _ ⟨(_, _), ⟨b,g⟩,rfl⟩ _ ⟨_,g,rfl⟩, f _ ⟨(_, _), ⟨g,b⟩,rfl⟩ _ ⟨_,b,rfl⟩⟩

variable [Price.InitialAPI]
variable {B : I → Venue L} {e : ℕ}
  {f : ∀ i, (B i).C ⟶ (A i).C}
  {g : ∀ i, (A i).C ⟶ (B i).C}
  {r : I → ℝ} {x : ℝ}

/-- Uniform toll for forward comparisons in a window. -/
lemma cheap (h : Window U A L p) (b : (Catalog.family U B).Stock e)
    (a : (Catalog.family U A).Stock d)
    (t : Tendsto r U.f (𝓝 x)) (pf : ∀ᶠ i in U.f, (B i).Passport (A i) p (r i) (f i)) :
    Catalog.Cheap U B A f := by
  obtain ⟨_,hp⟩ := pf.exists
  obtain ⟨s,hs,hw⟩ := h.bounds hp.safe d
  refine ⟨⟨_,b⟩,⟨_,a⟩, max 0 x + 6*d*(1+s), ?_⟩
  filter_upwards [b.lot,a.lot,pf,hw,t.eventually_le_const (show x < x+1 by linarith)]
    with i bi ai p w r
  obtain ⟨_,v,dst,_⟩ := w ai.bench
  refine p.toll bi.bench ai.bench (le_max_left ..) (r.trans ?_) L.base_mem v M.base_mem hs dst
  exact (add_le_add_left (le_max_right ..) _).trans (Real.add_one_le_exp _)

/-- Uniform return toll for comparisons with inverses. -/
lemma cheap_inv (h : Window U A L p) (b : (Catalog.family U B).Stock e)
    (a : (Catalog.family U A).Stock d)
    (t : Tendsto r U.f (𝓝 x)) (hx : 0 < x)
    (pf : ∀ᶠ i in U.f, (B i).Passport (A i) p (r i) (f i))
    (pg : ∀ᶠ i in U.f, ∃ (_ : IsIso (f i)), g i = inv (f i)) :
    Catalog.Cheap U A B g := by
  obtain ⟨_,hp⟩ := pf.exists
  obtain ⟨s,hs,hw⟩ := h.bounds hp.safe d
  refine ⟨⟨_,a⟩,⟨_,b⟩, x⁻¹ + 6*d*(1+s), ?_⟩
  have ti := (t.inv₀ hx.ne').eventually_le_const (show x⁻¹ < x⁻¹ + 1 by linarith)
  filter_upwards [b.lot,a.lot,pf,pg,hw,ti] with i bi ai p hi w r
  obtain ⟨_,v,_,dst⟩ := w ai.bench
  obtain ⟨_,eq⟩ := hi
  rw [eq]
  exact p.toll_inv bi.bench ai.bench (inv_nonneg.mpr hx.le)
    (r.trans (Real.add_one_le_exp _)) L.base_mem v M.base_mem hs dst

end Window
end OAI.NumberTheory.Langlands.LatticeModifications.Lab
