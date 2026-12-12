module

public import OAI.NumberTheory.Transcendence.Modularity.EC.IsoClassification
import OAI.NumberTheory.Transcendence.Modularity.EC.AV
import OAI.NumberTheory.Transcendence.MixedTate.AV.Twist

/-!
# Galois descent for EC morphisms
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Modularity.EC

variable {k K : Type} [Field k] [Field K]


private lemma strip {S T : Scheme.{0}} {G : AGp S} {H : AGp T}
    {u : S ⟶ S} {v w : S ⟶ T} (s : AGp.Cart u G G) (a : AGp.Cart v G H)
    {e : u ≫ v = w} {d : v = w} (h : ((s.comp a).cast e) = a.cast d) :
    s.alg.hom ≫ a.alg.hom = a.alg.hom :=
  congrArg (fun c => c.alg.hom) h

set_option backward.isDefEq.respectTransparency false in
lemma Hom.descends [CharZero k] [IsAlgClosed K] {E F : EC k} (i : k →+* K)
    (f : (E.map i).Hom (F.map i))
    (h : ∀ σ : K →+* K, Function.Bijective σ → ∀ e : σ.comp i = i,
      f.mapTo σ (by rw [EC.map_map,e]) (by rw [EC.map_map,e]) = f) :
    ∃ g : E.Hom F, g.map i = f := by
  let := i.toAlgebra
  let a := E.cart i
  let b := F.cart i
  obtain ⟨m,hm⟩ := SFT.Cart.exists_comm_galois (k := k) (K := K) a.alg b.alg f.agp.alg (fun σ => by
    let j := σ.toAlgHom.toRingHom
    have ej : j.comp i = i := RingHom.ext fun _ => σ.commutes _
    have eq (A : EC k) : (A.map i).map j = A.map i := by rw [EC.map_map,ej]
    let s (A : EC k) := (A.map i).cartTo j (eq A)
    have comp (A : EC k) :
        (s A).alg.hom ≫ (A.cart i).alg.hom = (A.cart i).alg.hom :=
      strip (s A) (A.cart i) ((A.cartTo_comp i j rfl (eq A)).symm.trans
        (A.cartTo_congr _ ej))
    have hx : (s E).Comm (s F) f.agp f.agp := by
      have := f.agp_comm_to j (eq E) (eq F)
      rwa [h j σ.bijective ej] at this
    exact ⟨_, comp E,(s E).alg.pb.w, by rw [← Category.assoc, ← hx.alg.eq, Category.assoc,
      comp F]⟩)

  obtain ⟨g,hg⟩ := agp_surjective (AGp.ofAlg _ _ _ (a.desc_isAdditive b hm))
  have comm : a.Comm b f.agp g.agp := by
    rw [hg,AGp.Cart.Comm,AGp.ofAlg_alg]
    exact hm
  exact ⟨g,agp_injective (((a.comm_iff_liftMap ..).mp (g.agp_comm i)).symm.trans
    ((a.comm_iff_liftMap ..).mp comm))⟩

/-! ### Automorphisms -/

open WeierstrassCurve
variable {E F : EC k}


lemma Iso.u_injective [CharZero k] :
    Function.Injective (fun σ : E.Iso F => σ.c.u) := by
  intro σ τ h
  have e := σ.equation.trans τ.equation.symm
  have hu : σ.c.u = τ.c.u := h
  have r : σ.c.r = τ.c.r := by
    simpa [variableChange_b₂,hu] using congrArg b₂ e
  refine Iso.ext (VariableChange.ext hu r ?_ ?_)
  · simpa [variableChange_a₁,hu] using congrArg a₁ e
  · simpa [variableChange_a₃,hu,r] using congrArg a₃ e

lemma j_of_c₆ (h : E.c₆ = 0) : E.j = 1728 := by
  rw [j, Units.inv_mul_eq_iff_eq_mul, coe_Δ', mul_comm, c_relation,h]
  simp


lemma Iso.refl_or_neg [CharZero k] (σ : E.Iso E) (h : E.j ≠ 0) (h' : E.j ≠ 1728) :
    σ = Iso.refl E ∨ σ = E.negIso := by
  have h4 := congrArg c₄ σ.equation
  have h6 := congrArg c₆ σ.equation
  rw [variableChange_c₄] at h4
  rw [variableChange_c₆] at h6
  have eq : (σ.c.u⁻¹ : kˣ).val ^ 4 = 1 :=
    mul_right_cancel₀ (mt (j_eq_zero _) h) (h4.trans (one_mul _).symm)
  rw [show 6=2+4 from rfl,pow_add,eq,mul_one] at h6
  have sq : (σ.c.u⁻¹ : kˣ).val ^ 2 = 1 :=
    mul_right_cancel₀ (mt j_of_c₆ h') (h6.trans (one_mul _).symm)
  rw [Units.val_inv_eq_inv_val,inv_pow,inv_eq_one,sq_eq_one_iff] at sq
  exact sq.imp (fun e => Iso.u_injective (Units.ext e)) (fun e => Iso.u_injective (Units.ext e))

end OAI.NumberTheory.Transcendence.Modularity.EC
