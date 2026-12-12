module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.Subdivision
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.SeamSwitch
import OAI.NumberTheory.Transcendence.Shared.Cover
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Counting on given subdivisions

Packing at a point (cf. Panel incidence), along the boundary,
on all faces. Also passing on the joint bound on fiber size.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
open MetricMesh Set Metric
open scoped Topology NNReal ENNReal

namespace Bobbin
universe u

variable {ι κ : Type} {M N : Mesh ι} {R R' : Mesh κ}
  {K t : ℝ} {s : Slant ι κ}

/-- Changes of pairing after subdivision are along edges
projecting to the boundary of the parent triangle. -/
lemma Slant.Facets.shore (h : s.Facets M R) (h' : s.Facets N R')
    (sg : M.neg = N.neg) {e} (he : R.twin e ≠ R'.twin e) :
    MapsTo (s.atPt e.1 ∘ R.side e) (Icc 0 1) (interior patch)ᶜ := by
  suffices m : MapsTo (s.atPt e.1 ∘ R.side e) ((Ioo 0 1) \ {1/2}) (interior patch)ᶜ by
    rw [← closure_Ioo zero_ne_one]
    refine (m.closure_left
      ((h.toStrokes.homeo _).continuous.comp (R.continuous_side _))
      isOpen_interior.isClosed_compl).mono_left (closure_minimal ?_ isClosed_closure)
    exact (dense_compl_singleton _).open_subset_closure_inter isOpen_Ioo
  rintro t ⟨ht,ne⟩ hab
  have eq (a : Edge κ) : R.side a = R'.side a := by
    unfold Mesh.side
    rw [h.same_color h' sg]
  have ht' := Ioo_subset_Icc_self ht
  have both := R.side_mem e ht'
  have b := Mesh.Rel.side (h'.closed.notMem e) ht'
  simp_rw [← eq] at b
  have side (f) := R.side_mem f (one_sub_mem ht')
  have eb := ((h'.via both (side _)).mp b).eq_of_mem_interior hab
  have eqrel {x y} (e : x = y) : M.Rel x y := by rw [e]; exact .refl _
  rcases ((h.via both (side _)).mpr (eqrel eb)).eq_side ht with tr | ⟨_,tr⟩
  · have flip := (R.side_inj ht (Prod.mk.inj tr).1.symm (Prod.mk.inj tr).2.symm).2
    exact ne (show t = 1/2 by linarith)
  · exact he (R.side_inj (one_sub_mem_Ioo ht) (Prod.mk.inj tr).1 (Prod.mk.inj tr).2).1.symm

structure Cut (M : Mesh ι) (R : Mesh κ) (K t : ℝ) (s : Slant ι κ) : Prop
    extends s.Facets M R where
  scale : Scale K t s.op
  step : 0 < t
  one : 1 ≤ K

namespace Cut
variable (h : Cut M R K t s)
include h

lemma pos : 0 < K := zero_lt_one.trans_le h.one

lemma sep (j l : κ) (eq : s.host j = s.host l) (ne : j ≠ l) :
    t / (8*K) ≤ dist (s.atPt j core) (s.atPt l core) := by
  by_contra! d
  rw [div_mul_eq_div_div, div_eq_mul_one_div t] at d
  obtain ⟨z,hb,hz⟩ := h.toStrokes.ball h.scale h.step h.pos l core (1/8)
    (mem_closedBall.mpr d.le)
  have zmem := interior_subset (closedBall_core hb)
  have := (h.via (j := j) (k := l) core_mem zmem).mpr (by rw [← eq,hz]; exact .refl _)
  exact ne (congrArg Prod.fst (this.eq_of_mem_interior core_mem_interior))

lemma pack (i : ι) (A : Set κ) (x : ℂ) {r : ℝ} (hr : 0 ≤ r)
    (hit : ∀ j ∈ A, s.host j = i ∧ dist (s.atPt j core) x ≤ r) :
    (A.ncard : ℝ) ≤ (1 + 2*r / (t/(8*K))) ^ 2 := by
  have ht := h.step
  have hk := h.pos
  simpa using (Packing.ncard_le (r := t / (8*K)) (by positivity) hr A
    (fun j => s.atPt j core) x (fun j a => (hit j a).2)
    (fun _ a _ b => h.sep _ _ ((hit _ a).1.trans (hit _ b).1.symm))).2

def visits (s : Slant ι κ) (t : ℝ) (i : ι) (x : ℂ) : Set κ :=
  {j | s.host j = i ∧ ∃ z ∈ patch, dist (s.atPt j z) x ≤ 2*t}

def localCap (K : ℝ) : ℕ := ⌈(1 + 16*K*(2*K+2)) ^ 2⌉₊

lemma visits_bound (i x) : (visits s t i x).ncard ≤ localCap K := by
  have ht := h.step
  have hk := h.pos
  rw [← Nat.cast_le (α := ℝ)]
  refine (h.pack i _ x (r := K*t*2 + 2*t) (by positivity) ?_).trans ?_
  · rintro j ⟨e,z,hz,d⟩
    refine ⟨e,(dist_triangle _ (s.atPt j z) _).trans (add_le_add ?_ d)⟩
    exact (Slant.dist_bounds h.scale j _ _).1.trans
      (mul_le_mul_of_nonneg_left (dist_le_two core_mem hz) (by positivity))
  · apply le_trans _ (Nat.le_ceil _)
    apply le_of_eq
    field_simp
    ring

def areaCap (K : ℝ) := (18*K)^2

lemma area [Finite ι] [Finite κ] :
    Nat.card κ * t^2 ≤ Nat.card ι * areaCap K := by
  have hk := h.pos
  have ht := h.step
  cases isEmpty_or_nonempty κ
  · simp only [Nat.card_of_isEmpty, Nat.cast_zero, zero_mul, areaCap]
    positivity
  have step := h.toStrokes.step_le h.scale hk.le Classical.ofNonempty
  let A (i) := {j | s.host j = i}
  rw [← le_div_iff₀ (by positivity), mul_div_assoc]
  have cap (i) : (A i).ncard ≤ ⌊areaCap K / t^2⌋₊ := by
    apply Nat.le_floor
    refine (h.pack i _ 0 zero_le_one (fun j e => ⟨e,by
      simpa using norm_le_one (h.maps j core_mem)⟩)).trans ?_
    rw [areaCap, ← div_pow]
    apply pow_le_pow_left₀ (by positivity)
    field_simp
    linarith
  have u := Mesh.ncard_union_bound _ cap
  rw [show (⋃ i, A i) = univ by ext; simp [A], ncard_univ] at u
  apply le_trans (by exact_mod_cast u :
    (Nat.card κ : ℝ) ≤ Nat.card ι * (⌊areaCap K / t^2⌋₊ : ℝ))
  gcongr
  exact Nat.floor_le (by unfold areaCap; positivity)

def coastCap (K : ℝ) : ℝ := 27 * (localCap K : ℝ)

lemma coast [Finite ι] [Finite κ] (g : s.Facets N R') (sg : M.neg = N.neg)
    (small : t ≤ 1) :
    (R.difference R').ncard * t ≤ Nat.card ι * coastCap K := by
  have ht := h.step
  obtain ⟨B,_,mass,net⟩ := Packing.exists_net ht zero_le_one (Icc (0:ℝ) 1) id 0
    (fun _ m => by simpa [Real.dist_eq,abs_of_nonneg m.1] using m.2)
  have mass' : (B.card : ℝ) ≤ 3/t := by
    simp only [Module.finrank_self, pow_one] at mass
    refine mass.trans ?_
    field_simp
    linarith
  let wall (b : ι × Fin 3 × B) := visits s t b.1 (edge b.2.1 b.2.2)
  have sub : R.difference R' ⊆ (⋃ b, wall b) ×ˢ univ := by
    intro e he
    have zero : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
    have hp := R.side_mem e zero
    obtain ⟨j,x,hx,eq⟩ := exists_edge (h.maps _ hp)
      (h.toFacets.shore g sg he zero)
    obtain ⟨y,hy,d⟩ := net x hx
    refine ⟨mem_iUnion.mpr ⟨(s.host e.1,j,⟨y,hy⟩),rfl,_,hp,?_⟩, trivial⟩
    change dist _ (edge j y) ≤ _
    rw [eq]
    simp only [edge, ← AffineMap.lineMap_apply_module, dist_lineMap_lineMap]
    rw [mul_comm]
    exact mul_le_mul (dist_le_two (corner_mem _) (corner_mem _)) d.le dist_nonneg
      (by norm_num)
  have m := ncard_le_ncard sub
  rw [ncard_prod, ncard_univ, Nat.card_fin] at m
  replace m := m.trans (Nat.mul_le_mul_right _
    (Mesh.ncard_union_bound wall (fun _ => h.visits_bound ..)))
  rw [Nat.card_prod,Nat.card_prod,Nat.card_fin,Nat.card_eq_fintype_card
    (α := B), Fintype.card_coe] at m
  rw [← le_div_iff₀ ht]
  calc
    _ ≤ (Nat.card ι : ℝ) * (3 * B.card) * localCap K * 3 := by exact_mod_cast m
    _ ≤ (Nat.card ι : ℝ) * (3 * (3/t)) * localCap K * 3 := by gcongr
    _ = _ := by unfold coastCap; ring

/-- The joint bound passes on. Adapting MetricMesh.Mesh.Joint.refine:
count a fiber over coarse support points. -/
lemma joint [Finite κ] {k : ℕ} (g : s.Facets N R') (j : M.Joint N k) :
    R.Joint R' (k * localCap K) := by
  intro a z
  obtain ⟨P,m,n,hit,f,b⟩ := j (s.host a) (s.atPt a z)
  refine ⟨_, h.toFacets.fits m, g.fits n, hit, ?_⟩
  have := f.fintype
  let V (p : Mesh.support P) :=
    (fun l => (l,Function.invFun (s.atPt l) p.val.2)) '' visits s t p.val.1 p.val.2
  have sub : Mesh.support (s.prev P) ⊆ ⋃ p, V p := by
    rintro ⟨l,w⟩ ⟨hw,e⟩
    let p : Mesh.support P := ⟨(s.host l, s.atPt l w), h.maps l hw, e⟩
    refine mem_iUnion.mpr ⟨p,l,⟨rfl,_,hw,?_⟩,Prod.ext rfl
      (Function.leftInverse_invFun (h.toStrokes.bijective l).injective w)⟩
    rw [show p.val.2 = s.atPt l w from rfl, dist_self]
    have := h.step
    positivity
  have bound := Mesh.ncard_union_bound V fun _ =>
    (ncard_image_le (toFinite _)).trans (h.visits_bound ..)
  rw [Nat.card_coe_set_eq] at bound
  have fin : (⋃ p, V p).Finite := finite_iUnion fun _ => (toFinite _).image _
  exact ⟨fin.subset sub,(ncard_le_ncard sub fin).trans (bound.trans (Nat.mul_le_mul_right _ b))⟩

end Cut

end Bobbin
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
