module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel.TagRates

/-! # Density from tags; raw points as tags -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel

open Analysis.Langlands

open CategoryTheory Forms Filter Topology HeckeLFunctions

variable {k : Type} [Field k] [Points k]
  {n : ℕ} {K : Kit k} {b : Bunch K.G.Z n}
  {B : CommAlgCat.{0} k}

variable {F : Panel K b B} {m : Marking K b} {d : Deco B}

theorem near_tensor
    (h : ∀ v, ∃ x : Symbol d, F.Tagged m x (m.vector v))
    (t : K.T n) {ε : ℝ} (hε : 0 < ε) :
    ∃ u, dist (m.mark u) (m.goal t) < ε := by
  have hc : m.goal t ∈ closure (Set.range m.mark) := by
    induction t using PSquare.induction_on with
    | closed => exact isClosed_closure.preimage m.goal.continuous
    | add a b ha hb =>
      rw [map_add]
      exact m.mark.range.toAddSubgroup.topologicalClosure.add_mem ha hb
    | mul v w =>
      rw [m.goal_mul]
      obtain ⟨_,p,_,hp⟩ := h v
      obtain ⟨_,q,_,hq⟩ := h w
      have ht := (PSquare.mul ℝ).continuous₂.tendsto (m.vector v, m.vector w)
      refine isClosed_closure.mem_of_tendsto (ht.comp (hp.prodMk_nhds hq))
        (Eventually.of_forall (fun j => ?_))
      exact subset_closure ⟨_, m.mark_mul (p j) (q j)⟩
  obtain ⟨_,⟨u,rfl⟩,hu⟩ := Metric.mem_closure_iff.1 hc ε hε
  exact ⟨u, by rwa [dist_comm]⟩

namespace HasSimple

variable (h : F.HasSimple d)

/-- Constant symbol at a raw point. -/
def write (h : F.HasSimple d) : K.Raw b →ₗ[ℚ] Symbol d where
  toFun p := Symbol.mk _ (h p)
  map_add' a b := Symbol.ext _ _ fun _ => map_add F.cutPoint a b
  map_smul' r a := Symbol.ext _ _ fun _ => map_smul F.cutPoint r a

theorem write_apply (p j) : h.write p j = F.cutPoint p := rfl

variable (m)

/-- Raw points as tags. -/
def liftTag (h : F.HasSimple d) (m : Marking K b) : K.Raw b →ₗ[ℚ] F.tags m d where
  toFun p := ⟨(h.write p, m.point p), Tagged.raw p (fun _ => rfl)⟩
  map_add' p q := Subtype.ext (Prod.ext (map_add h.write p q) (map_add m.point p q))
  map_smul' r p := Subtype.ext (Prod.ext (map_smul h.write r p) (map_rat_smul m.point r p))

theorem ink_liftTag (p) : F.ink m d (h.liftTag m p) = h.write p := rfl

theorem tag_liftTag (p) : F.tag m d (h.liftTag m p) = m.point p := rfl

theorem tensorTag_liftTag (t : K.TRaw b) :
    F.tensorTag m d (Square.map (h.liftTag m) t) = m.mark t := by
  induction t using Square.induction_on with
  | zero => simp
  | add _ _ ha hb => rw [map_add, map_add, map_add, ha, hb]
  | mul x y =>
    rw [Square.map_mul, tensorTag, Square.mapP_rat_mul, m.mark_mul]
    rfl

end HasSimple
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel
