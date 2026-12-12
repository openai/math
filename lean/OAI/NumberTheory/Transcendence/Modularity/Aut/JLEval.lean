module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.JLTower
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmMult

/-! # Multiplicity at the identity

Evaluation at the identity in smooth functions on Λ \ (G × H).
If Λ projects densely on H, this injects the multiplicity space of σ
into its dual and realizes U-fixed vectors (U open in H) as
invariant functionals under the corresponding subgroup of G.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.JL.B


open Module Filter
open scoped Topology

variable {R G H : Type} [CommRing R] [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
  (Λ : Subgroup (G × H)) (σ : Rep R G)
local notation "π" => B (G × H) (Z Λ) R
local notation "M" => Rep.mult π σ

def atOne : M →ₗ[R] (σ →ₗ[R] R) where
  toFun m := LinearMap.proj (Z.mk Λ 1) ∘ₗ forget ∘ₗ m.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {Λ σ}
local notation "ev" => atOne Λ σ

theorem atOne_ρ (g : G) (h : H) (m : M) (x : σ) :
    ev ((M).ρ h m) (σ.ρ g x) = (m x).1 (Z.mk Λ (g,h)) := by
  change (((M).ρ h m) _).1 (Z.mk Λ 1) = _
  rw [Rep.mult_apply_pair, action_Z, one_mul]

theorem atOne_action {g : G} {h : H} (p : (g,h) ∈ Λ) (m : M) (x : σ) :
    ev ((M).ρ h m) (σ.ρ g x) = ev m x := by
  rw [atOne_ρ, ← (Z.mk_eq_mk (x := 1)).mpr (by simpa using p)]
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem represent (hd : DenseRange (fun p : Λ => p.1.2))
    {V : Set H} (hV : V ∈ 𝓝 1) (z : Z Λ) :
    ∃ g : G, ∃ h ∈ V, Z.mk Λ (g,h) = z := by
  obtain ⟨y,rfl⟩ := Z.mk_surjective z
  have ne : (fun h => h * y.2) ⁻¹' V ∈ 𝓝 y.2⁻¹ :=
    (continuous_id.mul continuous_const).continuousAt (by simpa using hV)
  obtain ⟨_,hp,p,rfl⟩ := mem_closure_iff_nhds.mp (hd _) _ ne
  exact ⟨(p.1 * y).1,(p.1 * y).2,hp,(Z.mk_eq_mk.mpr
    (show p.1 * y * y⁻¹ ∈ Λ from by simp)).symm⟩

theorem atOne_injective (hd : DenseRange (fun p : Λ => p.1.2)) :
    Function.Injective ev := by
  rw [injective_iff_map_eq_zero]
  intro m hm
  refine DFunLike.ext _ _ fun x => ext fun z => ?_
  have : ∀ᶠ h in 𝓝 (1:H), (π).ρ (1,h) (m x) = m x :=
    (continuous_const.prodMk continuous_id').continuousAt.eventually (action_invariant _)
  obtain ⟨g,h,hh,rfl⟩ := represent hd this z
  change (π).ρ (1,h) (m x) = m x at hh
  rw [show (g,h) = (g,1) * (1,h) by simp, ← action_Z, hh, ← atOne_ρ, map_one]
  exact DFunLike.congr_fun hm _

theorem exists_fixed_atOne_iff (hd : DenseRange (fun p : Λ => p.1.2))
    (hs : σ.IsSmooth) {U : Subgroup H} (ho : IsOpen (U : Set H)) (ℓ : σ →ₗ[R] R) :
    (∃ m ∈ (M).Fixed U, ev m = ℓ) ↔
      ∀ g h, (g,h) ∈ Λ → h ∈ U → ∀ x, ℓ (σ.ρ g x) = ℓ x := by
  constructor
  · rintro ⟨m,hm,rfl⟩ g h p hu x
    simpa only [(M).mem_Fixed.mp hm h hu] using atOne_action p m x
  intro hℓ
  have cover := represent hd (ho.mem_nhds U.one_mem)
  choose a b hb eq using (fun z => cover z)
  let L (z : Z Λ) : σ →ₗ[R] R := ℓ ∘ₗ σ.ρ (a z)
  have Lmk (g : G) (h : H) (hu : h ∈ U) (x : σ) :
      L (Z.mk Λ (g,h)) x = ℓ (σ.ρ g x) := by
    let z := Z.mk Λ (g,h)
    simpa only [L, LinearMap.comp_apply, ← End.mul_apply, ← map_mul, inv_mul_cancel_right] using
      hℓ (a z*g⁻¹) (b z*h⁻¹) (Z.mk_eq_mk.mp (eq z).symm)
        (U.mul_mem (hb z) (U.inv_mem hu)) (σ.ρ g x)
  have shift (g : G) (h : H) (hu : h ∈ U) (x : σ) (z : Z Λ) :
      L ((g,h)⁻¹ • z) x = L z (σ.ρ g x) := by
    obtain ⟨_,_,hy,rfl⟩ := cover z
    rw [← Z.mk_mul, Prod.mk_mul_mk, Lmk _ _ hy,
      Lmk _ _ (U.mul_mem hy hu), map_mul, End.mul_apply]
  let m : M :=
    { toFun := fun x => ⟨fun z => L z x, by
        change SmoothFn (G × H) (fun z => L z x)
        filter_upwards [continuous_fst.continuousAt.eventually (hs x),
          continuous_snd.continuousAt (ho.mem_nhds U.one_mem)]
        rintro ⟨g,h⟩ hg hu z
        change σ.ρ g x = x at hg
        simpa only [inv_smul_smul, hg] using (shift g h hu x ((g,h) • z)).symm⟩
      map_add' := fun x y => ext fun z => map_add (L z) x y
      map_smul' := fun c x => ext fun z => map_smul (L z) c x
      isIntertwining' := fun g => LinearMap.ext (fun x => ext fun z =>
        (shift _ _ U.one_mem x z).symm) }
  refine ⟨m,(M).mem_Fixed.mpr (fun h hu =>
    DFunLike.ext _ _ fun x => ext fun z => ?_),LinearMap.ext fun x => ?_⟩
  · simpa only [map_one, End.one_apply] using! shift 1 h hu x z
  · simpa only [map_one, End.one_apply] using! Lmk 1 1 U.one_mem x
end OAI.NumberTheory.Transcendence.Modularity.JL.B
