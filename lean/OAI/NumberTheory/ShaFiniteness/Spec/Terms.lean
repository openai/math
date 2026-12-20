module

public import OAI.NumberTheory.ShaFiniteness.Spec.Catalog

/-!
# The rows associated to each job
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Spec


open OAI.NumberTheory.RankCircuits EC

variable {E : Geo} {u : Param}

def Job.restrict (j : Job u) : Option (Fin u.d) → Requests u
  | none => .inr j
  | some i => .inl i

namespace Catalog

variable (C : Catalog E u)

def twist (i : Requests u) : Twist E := C.T.scale (scale i)

def ordinary (r : Row u) : Term E where
  T := (C.twist (.inl r.i)).scale r.c
  hor := r.c • C.point (.inl r.i)
  ver := r.c • C.point (.inl r.i) + mark r.t

def fekete (j : Job u) : Term E where
  T := C.twist (.inr j)
  hor := C.point (.inr j)
  ver := ∑ i, j.edge i • C.point (.inl i)

def terms (j : Job u) : u.Index → Term E
  | none => C.fekete j
  | some k => C.ordinary (C.code.row k)

lemma alg_point (i) : C.point i ∈ Algebraic E :=
  (C.defined i).algebraic

lemma ordinary_over (r : Row u) : (C.ordinary r).Over (C.L (.inl r.i)) := by
  intro g hg
  simp only [ordinary, Twist.twist, map_zsmul, Twist.scale_coc, ← smul_add]
  exact congrArg _ (C.defined _ g hg)

variable (j : Job u)

lemma over_terms (k) : ∃ i, (C.terms j k).Over (C.L (j.restrict i)) := by
  cases k with
  | none => exact ⟨none, C.defined (.inr j)⟩
  | some k => exact ⟨some _, C.ordinary_over (C.code.row k)⟩

lemma killed_terms (k) : (C.terms j k).T.Killed C.T.period := by
  cases k with
  | none => exact C.killed.scale _
  | some _ => exact (C.killed.scale _).scale _

lemma ver {K : Amb} (h : ∀ i, C.L i ≤ K) (hg : grid u.D ≤ Defined E K) (k) :
    (C.terms j k).T.Defined K (C.terms j k).ver := by
  cases k with
  | none =>
    intro g hx
    simp only [terms,fekete,twist,Twist.twist,map_sum,map_zsmul,Twist.scale_coc,
      scale,Sum.elim_inr,Job.weight,Finset.sum_smul,mul_smul, ← Finset.sum_add_distrib,
      ← smul_add]
    exact Finset.sum_congr rfl fun i _ => congrArg _ ((C.defined (.inl i)).mono (h _) g hx)
  | some k =>
    exact Twist.Defined.add ((C.ordinary_over (C.code.row k)).mono (h _)) (hg (mark_grid _))

lemma alg_hor (k) : (C.terms j k).hor ∈ Algebraic E := by
  obtain ⟨_,h⟩ := C.over_terms j k
  exact h.alg

lemma alg_ver (k) : (C.terms j k).ver ∈ Algebraic E :=
  (Twist.defined_iff (Twist.defined_zero_alg _)).mp
    (C.ver j (fun i => le_alg (C.L i)) (grid_algebraic E u.D) k)

/-- All scaled arguments, for the subsequent pole choice. -/
def allArgs : Set Pt := ⋃ (j : Job u) (k : u.Index),
  Set.range fun g => u.lvl k • (C.terms j k).arg g

lemma mem_allArgs (k g) : u.lvl k • (C.terms j k).arg g ∈ C.allArgs :=
  Set.mem_iUnion₂.mpr ⟨j,k,g,rfl⟩

lemma finite_allArgs : C.allArgs.Finite := by
  refine Set.finite_iUnion (fun j => Set.finite_iUnion (fun k => ?_))
  let t := C.terms j k
  apply ((t.T.finite_orbit ⊥ (C.alg_hor j k)).image
    (fun P => u.lvl k • (t.ver - P))).subset
  rintro _ ⟨g,rfl⟩
  exact ⟨_,t.T.mem_orbit.mpr ⟨g⁻¹, fixes_bot _, rfl⟩,rfl⟩

lemma alg_allArgs : ∀ z ∈ C.allArgs, z ∈ Algebraic E := by
  intro z hz
  obtain ⟨j,k,g,rfl⟩ := Set.mem_iUnion₂.mp hz
  exact (Algebraic E).nsmul_mem ((Algebraic E).sub_mem (C.alg_ver j k)
    ((Twist.twist_mem_algebraic ..).mpr (C.alg_hor j k))) _

end Catalog
end OAI.NumberTheory.ShaFiniteness.Spec
