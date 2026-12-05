module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Subpath

namespace OAI

namespace Yamabe.RoundSphere

open Set Topology unitInterval Path.Homotopic.Quotient

variable {X : Type*} [TopologicalSpace X]

private theorem edge {u : Set X} (hu : IsSimplyConnected u)
    {x y : X} (p q : Path x y) (hp : range p ⊆ u) (hq : range q ⊆ u) :
    mk p = mk q := by
  have : SimplyConnectedSpace u := hu
  let lift (f : Path x y) (hf : range f ⊆ u) :
      Path (⟨x, hp ⟨_,p.source⟩⟩ : u) ⟨y, hp ⟨_, p.target⟩⟩ := {
    toFun t := ⟨_, hf (mem_range_self t)⟩
    source' := Subtype.ext f.source
    target' := Subtype.ext f.target
    continuous_toFun := f.continuous.subtype_mk _
  }
  apply Path.Homotopic.Quotient.eq.mpr
  exact (SimplyConnectedSpace.paths_homotopic (lift p hp) (lift q hq)).map ⟨_, continuous_subtype_val⟩

private def Short {b : X} (s : ∀ x, Path b x) {x y : X} (p : Path x y) : Prop :=
  (mk (s x)).trans (mk p) = mk (s y)

private theorem short_cast {b : X} (s : ∀ x, Path b x) {x y x' y' : X} (p : Path x y)
    (hx : x' = x) (hy : y' = y) :
    Short s (p.cast hx hy) → Short s p := by
  subst x' y'
  exact id

public theorem spokes {ι : Type*} (u : ι → Set X) (h : ∀ i, IsOpen (u i))
    (hc : ∀ x, ∃ i, x ∈ u i) (hu : ∀ i, IsSimplyConnected (u i)) (b : X)
    (he : ∀ x, ∃ p : Path b x, ∀ i, x ∈ u i → range p ⊆ u i) :
    SimplyConnectedSpace X := by
  choose s hs using he
  have short {x y : X} (p : Path x y) : Short s p := by
    obtain ⟨t, h0, hm, ⟨n, hn⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
      (fun i ↦ (h i).preimage p.continuous) (fun t _ ↦ mem_iUnion.mpr (hc _))
    have step (k : ℕ) : Short s (p.subpath 0 (t k)) := by
      induction k with
      | zero => rw [h0, p.subpath_self]; simp [Short]
      | succ k ih =>
        obtain ⟨i, hi⟩ := ht k
        have hp : range (p.subpath (t k) (t (k+1))) ⊆ u i := by
          rw [Path.range_subpath_of_le _ _ _ (hm k.le_succ)]
          exact image_subset_iff.mpr hi
        have hl := hp ⟨_, Path.source _⟩
        have hr := hp ⟨_, Path.target _⟩
        have glue := Path.Homotopic.Quotient.eq.mpr
          ⟨Path.Homotopy.subpathTransSubpath p 0 (t k) (t (k+1))⟩
        unfold Short at ih ⊢
        rw [← glue, mk_trans, ← trans_assoc, ih, ← mk_trans]
        apply edge (hu i) _ _ ?_ (hs _ i hr)
        rw [Path.trans_range]
        exact union_subset (hs _ i hl) hp
    have e := step n
    rw [hn _ le_rfl, Path.subpath_zero_one] at e
    exact short_cast _ _ _ _ e
  rw [simply_connected_iff_paths_homotopic]
  refine ⟨⟨⟨b⟩, fun x y ↦ ⟨(s x).symm.trans (s y)⟩⟩, fun x y ↦ ⟨fun p q ↦ ?_⟩⟩
  have canon (r : Path.Homotopic.Quotient x y) :
      (mk (s x)).symm.trans (mk (s y)) = r := by
    induction r using Path.Homotopic.Quotient.ind with
    | mk p =>
      have e := short p
      unfold Short at e
      rw [← e, ← trans_assoc, symm_trans, refl_trans]
  exact (canon p).symm.trans (canon q)

public theorem twoSpokes {u v : Set X} (hou : IsOpen u) (hov : IsOpen v)
    (hc : u ∪ v = univ)
    (hu : IsSimplyConnected u) (hv : IsSimplyConnected v)
    (hp : IsPathConnected (u ∩ v)) :
    SimplyConnectedSpace X := by
  obtain ⟨b, hb⟩ := hp.nonempty
  let ob (x : X) : x ∈ u ∨ x ∈ v := show x ∈ u ∪ v by rw [hc]; exact mem_univ x
  apply spokes (fun i : Bool ↦ if i then u else v) _ _ _ b
  · intro x
    by_cases hx : x ∈ u
    · by_cases hy : x ∈ v
      · obtain ⟨p, h⟩ := hp.joinedIn b hb x ⟨hx,hy⟩
        exact ⟨p, by
          rintro (_|_) _ _ ⟨t,rfl⟩
          · exact (h t).2
          · exact (h t).1⟩
      obtain ⟨p, h⟩ := hu.isPathConnected.joinedIn b hb.1 x hx
      exact ⟨p, by
        rintro (_|_) hi _ ⟨t,rfl⟩
        · exact (hy hi).elim
        · exact h t⟩
    obtain ⟨p, h⟩ := hv.isPathConnected.joinedIn b hb.2 x ((ob x).resolve_left hx)
    exact ⟨p, by
      rintro (_|_) hi _ ⟨t,rfl⟩
      · exact h t
      · exact (hx hi).elim⟩
  · intro i; split <;> assumption
  · intro x; exact (ob x).elim (⟨true, ·⟩) (⟨false, ·⟩)
  · intro i; split <;> assumption

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "S" => (Metric.sphere (0 : E) 1)

public theorem sphere_nontrivial [Nontrivial E] : Nontrivial S := by
  obtain ⟨x,hx⟩ : (Metric.sphere (0 : E) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  have nx : -x ≠ x := by
    intro k
    have z : (2:ℝ) • x = 0 := by rw [two_smul, ← neg_add_cancel x, k]
    obtain rfl := (smul_eq_zero.mp z).resolve_left (by norm_num)
    simp at hx
  let p : S := ⟨x,hx⟩
  exact ⟨-p,p,fun h ↦ nx (congrArg Subtype.val h)⟩

public theorem sphere_simplyConnected (hd : 3 ≤ Module.finrank ℝ E) :
    SimplyConnectedSpace S := by
  let n := Module.finrank ℝ E - 1
  have hn : 1 < n := by dsimp [n]; omega
  have : Fact (Module.finrank ℝ E = n+1) := ⟨by dsimp [n]; omega⟩
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by linarith)
  have := sphere_nontrivial (E := E)
  obtain ⟨p,q,hpq⟩ := exists_pair_ne S
  let e (x : S) : ↥({x}ᶜ : Set S) ≃ₜ EuclideanSpace ℝ (Fin n) := by
    have k := (stereographic' n x).toHomeomorphSourceTarget
    rw [stereographic'_source, stereographic'_target] at k
    exact k.trans (Homeomorph.Set.univ _)
  have h (x : S) : IsSimplyConnected ({x}ᶜ : Set S) :=
    (e x).toHomotopyEquiv.simplyConnectedSpace_iff.mpr inferInstance
  apply twoSpokes isOpen_compl_singleton isOpen_compl_singleton _ (h p) (h q)
  · let q' : ↥({p}ᶜ : Set S) := ⟨q,hpq.symm⟩
    have pc : IsPathConnected ({q'}ᶜ) := by
      rw [← (e p).isPathConnected_image, Homeomorph.image_compl, image_singleton]
      exact isPathConnected_compl_singleton_of_one_lt_rank
        (Module.one_lt_rank_of_one_lt_finrank (by simpa using hn)) _
    have eq : Subtype.val '' ({q'}ᶜ) = {p}ᶜ ∩ {q}ᶜ := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact ⟨y.prop,fun k ↦ hy (Subtype.ext k)⟩
      · rintro ⟨m,t⟩
        exact ⟨⟨x,m⟩,fun k ↦ t (congrArg Subtype.val k),rfl⟩
    rw [← eq]
    exact pc.image continuous_subtype_val
  · exact eq_univ_of_forall fun x ↦ (em (x=p)).elim
      (fun hx ↦ Or.inr (hx.symm ▸ hpq)) Or.inl

end Yamabe.RoundSphere

end OAI
