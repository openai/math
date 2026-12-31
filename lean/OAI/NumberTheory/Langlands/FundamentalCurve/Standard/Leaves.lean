module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Over
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Stabilizer

/-!
# Field sheets for span bands
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open Sites Shape

abbrev Leaves {K : Type} [Group K] [TopologicalSpace K] (H : OpenSubgroup K) :=
  K ⧸ H.toSubgroup

section Cosets

variable {K : Type} [Group K] [TopologicalSpace K] (H : OpenSubgroup K)

theorem fixes_leaf (x : K) : x • (↑(1 : K) : Leaves H) = ↑(1 : K) ↔ x ∈ H := by
  change (↑(x * 1) : Leaves H) = _ ↔ _
  rw [mul_one, eq_comm, QuotientGroup.eq, inv_one, one_mul]
  rfl

def restrictLeaf {H H' : OpenSubgroup K} (e : H ≤ H') :
    Leaves H → Leaves H' :=
  Quotient.map id fun _ _ h => QuotientGroup.leftRel_apply.mpr (e (QuotientGroup.leftRel_apply.mp h))

variable [IsTopologicalGroup K] [CompactSpace K]

def leafAction : Sheeting K (Leaves H) where
  toMonoidHom := MulAction.toPermHom K (Leaves H)
  continuous_toFun := by
    have c : Continuous (fun k : K => fun t : Leaves H => k • t) := by fun_prop
    refine IsLocallyConstant.continuous ?_
    rw [IsLocallyConstant.iff_eventually_eq]
    intro k
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (locallyDiscrete c) k] with x hx
    exact Shuffle.ext (congrFun hx)

end Cosets

namespace Canvas

variable {k : Type} [Field k] (C : Canvas k)
  {H H' : OpenSubgroup C.K} {i j : Shape}

/-- A field occurs iff the leaf action descends. -/
theorem has_iff :
    C.Has H i ↔ ∃ σ : Sheeting (C.Band i) (Leaves H), ∀ x, σ (C.pi i x) = leafAction H x := by
  constructor
  · intro h
    apply C.descend
    intro x hx
    change C.pi i x = 1 at hx
    change leafAction H x = 1
    ext ⟨y⟩
    apply Eq.symm
    change (↑y : Leaves H) = ↑(x * y)
    exact QuotientGroup.eq.mpr (h (by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, hx, one_mul, inv_mul_cancel]))
  · rintro ⟨σ,s⟩ x hx
    apply (fixes_leaf H x).mp
    change C.pi i x = 1 at hx
    change leafAction H x (↑(1 : C.K)) = _
    rw [← s, hx, map_one]
    rfl

namespace Has

variable {C} (p : C.Has H i)

def sheets : Sheeting (C.Band i) (Leaves H) :=
  (C.has_iff.mp p).choose

@[simp] theorem sheets_pi (x) :
    p.sheets (C.pi i x) = leafAction H x :=
  (C.has_iff.mp p).choose_spec x

theorem sheets_pull (d : ok i j) (q : C.Has H j) :
    q.sheets.comp (C.send d) = p.sheets := by
  apply ContinuousMonoidHom.ext
  intro g
  obtain ⟨x,rfl⟩ := C.onto i g
  change q.sheets (C.send d _) = _
  rw [send_pi, sheets_pi, sheets_pi]

theorem restrict (d : ok i j) (q : C.Has H' j) (e : H ≤ H') :
    SheetEquivariance p.sheets (q.sheets.comp (C.send d)) (restrictLeaf e) := by
  intro g s
  obtain ⟨x,rfl⟩ := C.onto i g
  change _ = q.sheets (C.send d _) _
  rw [send_pi, sheets_pi, sheets_pi]
  obtain ⟨s⟩ := s
  rfl

theorem transitive : SheetTransitive p.sheets := by
  refine ⟨inferInstance, fun s t => ?_⟩
  obtain ⟨x,hx⟩ := MulAction.exists_smul_eq C.K s t
  exact ⟨C.pi i x, by rw [sheets_pi]; exact hx⟩

theorem isStab :
    IsSheetStab p.sheets (↑(1 : C.K)) (subgroupIncl (C.over H i)) where
  isEmbedding := Topology.IsEmbedding.subtypeVal
  fixes := by
    rintro ⟨_, x,hx,rfl⟩
    change p.sheets (C.pi i x) _ = _
    rw [sheets_pi]
    exact (fixes_leaf H x).mpr hx
  mem := by
    intro g e
    obtain ⟨x,rfl⟩ := C.onto i g
    rw [sheets_pi] at e
    exact ⟨⟨_,x,(fixes_leaf H x).mp e,rfl⟩,rfl⟩

end Has

theorem overMap_commutes (d : ok i j) (e : H ≤ H') :
    (subgroupIncl (C.over H' j)).comp (C.overMap d e) =
      (C.send d).comp (subgroupIncl (C.over H i)) := rfl

end Canvas
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
