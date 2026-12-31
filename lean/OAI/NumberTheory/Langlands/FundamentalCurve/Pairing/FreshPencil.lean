module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Pencil

/-! # An independent diffuse parameter gives FreshUnit -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
open CategoryTheory Forms Shadow

variable {k : Type} [Field k] {R S : CommAlgCat.{0} k}

lemma leftCover {n : ℕ} {u : Fin n → R} (hu : Ideal.span (Set.range u) = ⊤)
    {M : Type} [Ring M] (g : R →+* M) : LeftCover (fun i => g (u i)) := by
  have : (1 : R) ∈ Ideal.span (Set.range u) := by rw [hu]; trivial
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp this
  refine ⟨fun i => g (a i), ?_⟩
  simpa [smul_eq_mul] using congrArg g ha

variable {W : Type} {P : Pool W} {d : Model k P} {I J : Finset P.I}

/-- Primitive evaluation is invertible when parameter is diffuse,
independent of coefficients. -/
theorem fresh_eval [d.Pencils] (f : R ⟶ S)
    (e : S →+* d.R) (he : ∀ a, e (f a) ∈ d.onWord I)
    {x} (hx : d.Diffuse J (e x)) (hd : Disjoint J I)
    {n} {u : Fin n → R} (hu : Ideal.span (Set.range u) = ⊤) :
    IsUnit (e (∑ i, x ^ i.val * f (u i))) := by
  simp only [map_sum, map_mul, map_pow]
  exact d.diffuse_unit hx hd _ (fun _ => he _)
    (fun _ _ => (Commute.all _ _).map e)
    (leftCover hu (e.comp f.hom.toRingHom))

theorem diff_plus {x : d.R} (h : d.Diffuse J x) : d.Diffuse J (x+1) where
  mem := add_mem h.mem (one_mem _)
  diff p hp := by
    rw [map_add, map_one, add_sub_add_right_eq_sub]
    exact h.diff p hp

theorem unit_of_fresh {f : R ⟶ S} {x} (h : FreshUnit f x) : IsUnit x := by
  let u (i : Fin 2) : R := if i = 1 then 1 else 0
  have a := h 2 u (by rw [Ideal.eq_top_iff_one]; exact Ideal.subset_span ⟨1, ite_eq_left rfl⟩)
  change IsUnit (∑ i, x ^ i.val * f.hom (u i)) at a
  simpa [Fin.sum_univ_two, u] using a

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
