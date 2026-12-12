module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.LayerSearchSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.J.Common
public import OAI.NumberTheory.Transcendence.MumfordTate.J.DepthLayers
import OAI.NumberTheory.Transcendence.LinearAlgebra.SpanMap
import OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeRank

/-! # Two spaces for Layer

* `slopeSpace` in any characteristic-zero application: we use the
  slope space of the local image, also of the ambient integral group.
* `layerSpace` in the residue-characteristic application: first layer of the
  inertia-generated group.

Both extended to the algebraic closure.

With lower bounds on these dimensions (and upper bound for ambient slope
dimension), we conclude openness and generation respectively.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J.Layer

open Matrix Groups

variable {n : Type} [DecidableEq n] [Fintype n]
open Depth Arith.Local Filter Topology

variable (p : Nat.Primes)


section
variable {K L : Type} [Field K] [Field L] (φ : K →+* L)

def extend (W : Submodule K (Matrix n n K)) : Submodule L (Matrix n n L) :=
  Submodule.span L (φ.mapMatrix '' W)

variable {W : Submodule K (Matrix n n K)}

lemma mem_extend {U} (h : U ∈ W) : φ.mapMatrix U ∈ extend φ W :=
  Submodule.subset_span ⟨_,h,rfl⟩

lemma extend_le {W' : Submodule L (Matrix n n L)} (h : ∀ U ∈ W, φ.mapMatrix U ∈ W') :
    extend φ W ≤ W' :=
  Submodule.span_le.mpr (Set.image_subset_iff.mpr h)

lemma finrank_extend (W : Submodule K (Matrix n n K)) :
    Module.finrank L (extend φ W) = Module.finrank K W := by
  have h : IsBC φ (φ.mapMatrix (m := n)) :=
    IsBC.pi (fun _ : n ↦ IsBC.pi (fun _ : n ↦ IsBC.ringHom φ))
  exact ((show IsBC φ h.linearMap from h).restrict_spanMap W).finrank_eq

lemma extend_adj (g : GL n K) (h : ∀ U ∈ W, adj g U ∈ W) :
    ∀ U ∈ extend φ W, adj (GeneralLinearGroup.map φ g) U ∈ extend φ W := by
  suffices extend φ W ≤ (extend φ W).comap (adj (GeneralLinearGroup.map φ g)) from
    fun _ hx ↦ this hx
  apply extend_le
  intro U hU
  rw [Submodule.mem_comap, ← adj_map]
  exact mem_extend _ (h U hU)
end

def castF : F p →+* kbar p :=
  ZMod.castHom (dvd_refl p.val) (kbar p)

def slopeSpace (H : Subgroup (GL n ℤ_[p])) : Submodule (Qpbar p) (Matrix n n (Qpbar p)) :=
  extend (algebraMap ℚ_[p] _) (space p H)

def layerSpace (H : Subgroup (GL n ℤ_[p])) : Submodule (kbar p) (Matrix n n (kbar p)) :=
  extend (castF p) (layer p H 1)

variable {H : Subgroup (GL n ℤ_[p])}

lemma rank_slopeSpace (H : Subgroup (GL n ℤ_[p])) :
    Module.finrank (Qpbar p) (slopeSpace p H) = slopeDim p H :=
  finrank_extend _ _

lemma index_layerSpace (H : Subgroup (GL n ℤ_[p])) :
    layerIndex p H 1 = p.val ^ Module.finrank (kbar p) (layerSpace p H) := by
  rw [layerSpace, finrank_extend]
  exact layerIndex_pow p H le_rfl

lemma slopeSpace_adj (g) (hg : ∀ y ∈ H, g*y*g⁻¹ ∈ H) :
    ∀ U ∈ slopeSpace p H, adj (GeneralLinearGroup.map (Zp_Qpbar p) g) U ∈ slopeSpace p H :=
  extend_adj (algebraMap ℚ_[p] _) (GeneralLinearGroup.map PadicInt.Coe.ringHom g)
    (fun _ hu ↦ space_conj p hu g hg)

lemma layerSpace_adj (g) (hg : ∀ y ∈ H, g*y*g⁻¹ ∈ H) :
    ∀ U ∈ layerSpace p H, adj (J.red p g) U ∈ layerSpace p H := by
  refine extend_adj (castF p) (GeneralLinearGroup.map PadicInt.toZMod g) ?_
  intro V hV
  obtain ⟨x,hx,A,hA,rfl⟩ := (mem_layer p le_rfl).mp hV
  exact (mem_layer p le_rfl).mpr ⟨_,hg x hx,_,hA.conj g, adj_map _ g A⟩

lemma ker_red (x : GL n ℤ_[p]) :
    J.red p x = 1 ↔ x ∈ depth p n 1 := by
  exact (depth_one_map p (castF p) x).symm

variable {p} {G : Model n} {K : IntermediateField ℚ ℂ}
    {ρ : GK K →* GL n ZHat} {d : ℕ}

/-! ## Conclusions from ranks -/

lemma openness (hg : G.Good) (rep : IsRep G ρ)
    (upper : slopeDim p (G.group ℤ_[p]) ≤ d)
    (lower : d ≤ Module.finrank (Qpbar p) (slopeSpace p (localRep ρ p).range)) :
    slopeDim p (G.group ℤ_[p]) = d ∧
    slopeDim p (localRep ρ p).range = d ∧ OpenAt G ρ p := by
  rw [rank_slopeSpace] at lower
  let H := (localRep ρ p).range
  have le : H ≤ G.group ℤ_[p] := by
    rw [← SetLike.coe_subset_coe, (hg.isGroup_Zp p).coe]
    rintro _ ⟨g,rfl⟩
    exact rep.localRep_mem p g
  have dim := slopeDim_mono p le
  refine ⟨upper.antisymm (lower.trans dim), (dim.trans upper).antisymm lower, ?_⟩
  obtain ⟨a,ha,e⟩ := ((eventually_ge_atTop 2).and (layerIndex_eventually p H)).exists
  have closed : IsClosed (H : Set (GL n ℤ_[p])) :=
    (isCompact_range (rep.continuous_localRep p)).isClosed
  have full := depth_full p (deep p ha) closed le
    (e.symm ▸ Nat.pow_le_pow_right p.prop.pos (upper.trans lower))
  rw [OpenAt, ← (hg.isGroup_Zp p).coe]
  refine (H.subgroupOf (G.group ℤ_[p])).isOpen_of_mem_nhds (g := 1) ?_
  refine mem_of_superset ((continuous_subtype_val.tendsto (1 : G.group ℤ_[p]))
    ((depth_isOpen p n a).mem_nhds (depth p n a).one_mem)) ?_
  exact fun x hx ↦ full ⟨x.prop,hx⟩

lemma generated {c : Cover G} (hg : G.Good) (rep : IsRep G ρ) (res : Residual c ρ p)
    (hp : Deep p 1)
    (upper : slopeDim p (G.group ℤ_[p]) ≤ d)
    (lower : d ≤ Module.finrank (kbar p) (layerSpace p (inertiaImage ρ p))) :
    GeneratedAt c ρ p := by
  let A := inertiaImage ρ p
  have inG : (A.topologicalClosure : Set (GL n ℤ_[p])) ⊆ G.pts ℤ_[p] :=
    closure_minimal (rep.inertiaImage_subset p) G.isClosed_pts
  have le : A.topologicalClosure ≤ G.group ℤ_[p] := by
    rw [← SetLike.coe_subset_coe, (hg.isGroup_Zp p).coe]
    exact inG
  have full : G.group ℤ_[p] ⊓ depth p n 1 ≤ A.topologicalClosure := by
    refine depth_full p hp A.isClosed_topologicalClosure le
      (le_trans ?_ (layerIndex_mono p A.le_topologicalClosure _))
    rw [index_layerSpace]
    exact Nat.pow_le_pow_right p.prop.pos (upper.trans lower)
  rw [GeneratedAt]
  ext x
  rw [res.star]
  constructor
  · intro hx
    refine ⟨inG hx, ?_⟩
    change x ∈ (S ρ p).comap (J.red p)
    refine A.topologicalClosure_minimal (t := (S ρ p).comap (J.red p))
      (fun y hy ↦ ⟨y,hy,rfl⟩) ?_ hx
    apply Subgroup.isClosed_of_isOpen
    refine Subgroup.isOpen_of_mem_nhds _ (mem_of_superset ((depth_isOpen p n 1).mem_nhds
      (depth p n 1).one_mem) ?_)
    intro y hy
    change J.red p y ∈ S ρ p
    rw [(ker_red p y).mpr hy]
    exact (S ρ p).one_mem
  · rintro ⟨hx,y,hy,e⟩
    have hy' := A.le_topologicalClosure hy
    rw [← (hg.isGroup_Zp p).coe] at hx
    rw [← inv_mul_cancel_right x y]
    refine A.topologicalClosure.mul_mem (full ⟨(G.group _).mul_mem hx
      ((G.group _).inv_mem (le hy')), ?_⟩) hy'
    apply (ker_red p _).mp
    rw [map_mul, map_inv, e, mul_inv_cancel]

end OAI.NumberTheory.Transcendence.MumfordTate.J.Layer
