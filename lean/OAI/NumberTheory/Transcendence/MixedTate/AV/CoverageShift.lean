module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Forget
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-!
# Generic points and translations

For two points valued in a field, one supported at a closed point
and one at a generic point, the sum is generically supported too (irreducible group).
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp.Coverage

variable {k K : Type} [Field k] [Field K] {s : (Sp k).pt K}
  {G : AGp (Sp k)}

lemma strictMono_qf {X Y : Scheme.{0}} (p : X ⟶ Y) [LocallyQuasiFinite p] : StrictMono p := by
  intro x y hxy
  have h := Scheme.le_iff_specializes.mp hxy.le
  refine lt_iff_le_not_ge.mpr ⟨Scheme.le_iff_specializes.mpr (h.map p.continuous), fun e' => ?_⟩
  have e := (Scheme.le_iff_specializes.mp e').antisymm (h.map p.continuous)
  obtain ⟨U, ho, hU⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp
    (p.isDiscrete_preimage_singleton (p x)) x rfl
  have hx : x ∈ U ∩ p ⁻¹' {p x} := hU.symm ▸ rfl
  have hy : y ∈ U ∩ p ⁻¹' {p x} := ⟨h.mem_open ho hx.1, e.symm.eq⟩
  rw [hU] at hy
  exact hxy.ne' hy

lemma height_sub_le (X : SFT (Sp k)) [LocallyQuasiFinite X.π]
    (r : X ⟶ G.alg) (x : X.pt s) (z : G.pt s) :
    Order.height (z - G.run r x).val.support ≤ Order.height z.val.support := by
  let sub := G.ofPt (X := X.prod G.alg)
    (fun p => G.run (SFT.snd _ _) p - G.run (SFT.fst _ _ ≫ r) p)
    (by intros; rw [run_map, run_map, map_sub])
  let P := SFT.pairPt x (G.rawEquiv s z)
  let S := X.snd G.alg
  have e : G.run sub P = z - G.run r x := by
    rw [run_ofPt, run_comp, SFT.fst_pairPt]
    simp [run, P]
  have hz : S.hom.pt P.val = z.val :=
    congrArg Subtype.val (SFT.snd_pairPt ..)
  have : LocallyQuasiFinite S.hom :=
    MorphismProperty.of_isPullback (P := @LocallyQuasiFinite) (SFT.prod_pb ..) inferInstance
  rw [← e, val_run, Scheme.pt.support_pt]
  have h := Order.height_le_height_apply_of_strictMono _ (strictMono_qf S.hom) P.val.support
  rw [← Scheme.pt.support_pt, hz] at h
  exact (G.alg.π.height_apply_le _ _).trans h

lemma height_sub_closed_le (x z : G.pt s) (h : IsClosed {x.val.support}) :
    Order.height (z - x).val.support ≤ Order.height z.val.support := by
  let r := G.alg.X.fromSpecResidueField x.val.support
  have : IsClosedImmersion r := isClosed_singleton_iff_isClosedImmersion.mp h
  have : IsSFT r := {}
  let X : SFT (Sp k) := ⟨_, r ≫ G.alg.π⟩
  have : LocallyQuasiFinite X.π := by
    rw [locallyQuasiFinite_iff_isDiscrete_preimage_singleton]
    intro _
    have : Subsingleton X.X := inferInstanceAs (Subsingleton (Sp _))
    exact Set.Subsingleton.isDiscrete (fun _ _ _ _ => Subsingleton.elim ..)
  let f : X ⟶ G.alg := ⟨r, rfl⟩
  let y := Sp.pt x.val.evalRes
  have hy : r.pt y = x.val := x.val.ptRes_map_evalRes
  let t : X.pt s := ⟨y, by
    change (r ≫ G.alg.π).pt y = _
    rw [Scheme.pt.pt_comp, hy, x.property]⟩
  have e : G.run f t = x := pt.ext hy
  exact e ▸ height_sub_le X f t z

lemma support_add_generic [IrreducibleSpace G.alg.X] (x y : G.pt s)
    (hx : IsClosed {x.val.support}) (hy : y.val.support = genericPoint _) :
    (x + y).val.support = genericPoint _ := by
  have h := height_sub_closed_le x (x + y) hx
  rw [add_sub_cancel_left, hy] at h
  refine Inseparable.eq (Specializes.antisymm ?_ (genericPoint_specializes _))
  by_contra hh
  exact (Order.height_strictMono (x := (x + y).val.support) (y := genericPoint _)
    (lt_iff_le_not_ge.mpr
      ⟨Scheme.le_iff_specializes.mpr (genericPoint_specializes _), mt Scheme.le_iff_specializes.mp hh⟩)
    (G.alg.π.height_lt_top _)).not_ge h

end OAI.NumberTheory.Transcendence.AGp.Coverage
