module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.ModuleFlag
public import OAI.NumberTheory.Transcendence.Groups.RSys.RectField
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Basic
import OAI.NumberTheory.PadicHodge.HodgeNumber

/-!
# Tensor product of flags

Line 19591–3, elementary vector-space calculation.
`map_tensor` is `Groups.map_convSub`; the pullback formula uses
a filtered retraction for a finite decreasing flag.

Adapted code for the filtered retraction from
`OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy.Criterion`: here over any field
and simpler case. Cf. also prior filtered splittings in frames
(`PeriodBounds.FlagInterpolation.Catch`, `OAI.NumberTheory.Transcendence.Schanuel.Flags.Pivot`),
and on pure tensor swap cf. `OAI.NumberTheory.Transcendence.PeriodRelations.Tyndall.KnotProof`.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags

open Groups MatrixApprox Matrix
open scoped Kronecker

namespace ModuleFlag

variable {l m n p : Type}

section
variable {R : Type} [CommRing R] {F : ModuleFlag R m} {G : ModuleFlag R n} {i j k : ℤ}

lemma tensor_memH {x y} (e : i + j = k) (hx : x ∈ F i) (hy : y ∈ G j) :
    vecTensor x y ∈ F.tensor G k := by
  subst k
  exact apply_mem_convSub (A := F) (B := G) vecTensor hx hy

lemma tensor_le {S : Submodule R (m × n → R)}
    (h : ∀ i j, i + j = k → ∀ x ∈ F i, ∀ y ∈ G j, vecTensor x y ∈ S) :
    F.tensor G k ≤ S :=
  convSub_le fun i j e => Submodule.map₂_le.mpr (fun x hx y hy => h i j e x hx y hy)

lemma tensor_mono {F' : ModuleFlag R m} {G' : ModuleFlag R n} (h : F ≤ F') (g : G ≤ G') :
    F.tensor G ≤ F'.tensor G' :=
  fun _ => tensor_le fun i j e _ hx _ hy => tensor_memH e (h i hx) (g j hy)

lemma plus_le {S : Submodule R (m ⊕ n → R)}
    (h : ∀ x ∈ F i, Sum.elim x 0 ∈ S)
    (g : ∀ y ∈ G i, Sum.elim (0 : m → R) y ∈ S) :
    F.plus G i ≤ S := by
  intro v hv
  convert S.add_mem (h _ hv.1) (g _ hv.2) using 1
  ext (_|_) <;> simp

private lemma plus_le' {S : Submodule R (m ⊕ n → R)}
    (h : F i ≤ S.comap ((vecSumEquiv ..).toLinearMap ∘ₗ LinearMap.inl ..))
    (g : G i ≤ S.comap ((vecSumEquiv ..).toLinearMap ∘ₗ LinearMap.inr ..)) :
    F.plus G i ≤ S :=
  plus_le (fun _ hx => h hx) (fun _ hy => g hy)

lemma map_le_iff [Fintype m] {M : Matrix n m R} :
    F.map M ≤ G ↔ F ≤ G.comap M :=
  forall_congr' fun _ => Submodule.map_le_iff_le_comap

variable [Fintype m] [Fintype n] (F G)

lemma map_tensor (A : Matrix p m R) (B : Matrix l n R) :
    (F.tensor G).map (A ⊗ₖ B) = (F.map A).tensor (G.map B) :=
  funext (map_convSub (a := A.mulVecLin) (b := B.mulVecLin)
    (c := (A ⊗ₖ B).mulVecLin) (kronecker_mulVec_vecTensor A B) F G)

lemma tensor_swap :
    (F.tensor G).map (basisMap R (Equiv.prodComm ..)) = G.tensor F := by
  have e (x y) :
      basisMap R (Equiv.prodComm m n) *ᵥ vecTensor x y = vecTensor y x := by
    rw [basisMap_mulVec_equiv]
    exact funext fun _ => mul_comm ..
  refine le_antisymm (map_le_iff.mpr fun k => tensor_le ?_) (fun k => tensor_le ?_)
  · intro i j he x hx y hy
    rw [mem_comap, e]
    exact tensor_memH ((add_comm ..).trans he) hy hx
  · intro i j he y hy x hx
    exact ⟨_, tensor_memH ((add_comm ..).trans he) hx hy, e _ _⟩

lemma tensor_plus [Fintype p] (H : ModuleFlag R p) :
    ((F.plus G).tensor H).map (basisMap R (Equiv.sumProdDistrib ..)) =
      (F.tensor H).plus (G.tensor H) := by
  refine le_antisymm (map_le_iff.mpr fun _ => tensor_le ?_)
    (fun _ => plus_le' (tensor_le ?_) (tensor_le ?_))
  · intro i j e u hu z hz
    rw [mem_comap, basisMap_mulVec_equiv, mem_plus]
    exact ⟨tensor_memH e hu.1 hz, tensor_memH e hu.2 hz⟩
  · intro i j e x hx z hz
    have : Sum.elim x 0 ∈ F.plus G i := ⟨hx, (G i).zero_mem⟩
    rw [Submodule.mem_comap]
    refine mem_map.mpr ⟨_, tensor_memH e this hz, ?_⟩
    rw [basisMap_mulVec_equiv]
    exact funext (Sum.rec (fun _ => rfl) (fun _ => zero_mul _))
  · intro i j e y hy z hz
    have : Sum.elim (0 : m → R) y ∈ F.plus G i := ⟨(F i).zero_mem, hy⟩
    rw [Submodule.mem_comap]
    refine mem_map.mpr ⟨_, tensor_memH e this hz, ?_⟩
    rw [basisMap_mulVec_equiv]
    exact funext (Sum.rec (fun _ => zero_mul _) (fun _ => rfl))

end

variable {K : Type} [Field K] {F : ModuleFlag K m}

open OAI.NumberTheory.PadicHodge

-- Generalizing Inherit.exists_projection
lemma exists_projection [Finite m] (h : F.Good)
    (U : Submodule K (m → K)) :
    ∃ P : Module.End K (m → K), (∀ x, P x ∈ U) ∧ (∀ x ∈ U, P x = x) ∧
      ∀ i, F i ≤ (F i).comap P := by
  let E i := (F i).map U.mkQ
  have e : FiniteFiltration E := {
    anti := fun _ _ hi => Submodule.map_mono (h.anti hi)
    high := h.bot.imp fun i hi => by simp [E, hi]
    low := h.top.imp fun i hi => by simp [E, hi]
  }
  obtain ⟨b,w,a⟩ := e.adapted (Module.finBasis _ _)
  choose f hf heq using fun i => Submodule.mem_map.mp (a.mem i)
  let s := b.constr K f
  have sb i : s (b i) = f i := b.constr_basis ..
  have sec : U.mkQ ∘ₗ s = LinearMap.id :=
    b.ext fun i => by rw [LinearMap.comp_apply, sb, heq]; rfl
  refine ⟨LinearMap.id - (s ∘ₗ U.mkQ), ?_, ?_, ?_⟩
  · intro x; exact (Submodule.Quotient.eq U).mp (LinearMap.congr_fun sec (U.mkQ x)).symm
  · intro x hx
    have : U.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero U).mpr hx
    simp [this]
  · intro i x hx
    have : E i ≤ (F i).comap s := by
      rw [a.span e, Submodule.span_le]
      rintro _ ⟨⟨j,hj⟩,rfl⟩
      change s (b j) ∈ F i
      rw [sb]
      exact h.anti hj (hf j)
    exact (F i).sub_mem hx (this ⟨x,hx,rfl⟩)

variable [Fintype l] [Fintype m]

-- After Inherit.retract
lemma retract [DecidableEq l] (h : F.Good)
    {J : Matrix m l K} (inj : Function.Injective J.mulVec) :
    ∃ R : Matrix l m K, R * J = 1 ∧ F.map R ≤ F.comap J := by
  classical
  obtain ⟨P,hP,hfix,hf⟩ := exists_projection h J.mulVecLin.range
  obtain ⟨L,hL⟩ := J.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  refine ⟨LinearMap.toMatrix' (L ∘ₗ P), ?_, map_le_iff.mpr ?_⟩
  · apply Matrix.ext_of_mulVec_single
    intro v
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply,
      hfix (J *ᵥ Pi.single v 1) ⟨_,rfl⟩, one_mulVec]
    exact LinearMap.congr_fun hL _
  · intro i y hy
    rw [mem_comap, mem_comap, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply]
    have : J *ᵥ L (P y) = P y := by
      obtain ⟨x,e⟩ := hP y
      rw [← e, show L (J.mulVecLin x) = x from LinearMap.congr_fun hL x]
      rfl
    rw [this]
    exact hf i hy

variable [Fintype n] [DecidableEq n]

lemma comap_tensor_left (h : F.Good) (G : ModuleFlag K n)
    {J : Matrix m l K} (inj : Function.Injective J.mulVec) :
    (F.tensor G).comap (J ⊗ₖ (1 : Matrix n n K)) = (F.comap J).tensor G := by
  classical
  apply le_antisymm
  · obtain ⟨R,e,le⟩ := retract h inj
    have : (F.tensor G).map (R ⊗ₖ (1 : Matrix n n K)) ≤ (F.comap J).tensor G := by
      rw [map_tensor, map_one_mat]
      exact tensor_mono le le_rfl
    intro i v hv
    apply this
    exact mem_map.mpr ⟨_, mem_comap.mp hv, by rw [mulVec_mulVec, ← mul_kronecker_mul,
      e, Matrix.one_mul, one_kronecker_one, one_mulVec]⟩
  · rw [← map_le_iff, map_tensor, map_one_mat]
    exact tensor_mono (map_le_iff.mpr le_rfl) le_rfl

end ModuleFlag

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags
