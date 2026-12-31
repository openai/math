module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Columns.Pair

/-!
# The cokernel description
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Columns

open Module
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {G E : Type} [Group G] [Field E] [Algebra ℚ_[p] E]

variable [PeriodRings] [PeriodRingFacts] {i : G →* Gp p} (Y : FRep E G)

local notation "k" => ℚ_[p]
local notation "K" => fixedUnram i
local notation "B" => BSt p

local notation "J" => Algebra.TensorProduct.map (AlgHom.id E E) (BSt.base i)

variable (σ : Emb i E)

lemma viaSt (x : Y.dual.DCris i) :
    x ∈ D i Y σ ↔ Y.dual.DCrisToSt i x ∈ fiber i Y.dual σ := by
  refine forall_congr' fun (a : K) => ?_
  change PT.rmul k E Y.dual (BCris.base i a) x.val = σ a • x.val ↔ _
  rw [← (PT.crisToSt_injective p E Y.dual).eq_iff, map_smul]
  exact eq_iff_iff.mp (congrArg (· = _)
    (PT.map_rmul LinearMap.id (IsScalarTower.toAlgHom k (BCris p) B) _ x.val))

def into : D i Y σ →ₗ[E] fiber i Y.dual σ :=
  (Y.dual.DCrisToSt i).restrict fun x => (viaSt Y σ x).mp

lemma into_inj : Function.Injective (into Y σ) :=
  fun _ _ h => Subtype.ext (Y.dual.DCrisToSt_injective i (congrArg Subtype.val h))

private lemma Nbase (a : K) : BSt.N p (BSt.base i a) = 0 :=
  BSt.N_cris (BCris.base i a)

private lemma commute (a : K) (x : PT k E Y B) :
    PT.stMon p E Y (PT.rmul k E Y (BSt.base i a) x) =
      PT.rmul k E Y (BSt.base i a) (PT.stMon p E Y x) := by
  induction x using PT.induction_on with
  | zero => simp
  | add _ _ h h' => simp only [map_add, h, h']
  | tmul => simp [BSt.N_mul, Nbase]

private def N : End E (fiber i Y σ) :=
  (Y.DStN i).restrict fun x hx a => by
    change PT.rmul k E Y (BSt.base i a) (PT.stMon p E Y x.val) =
      σ a • PT.stMon p E Y x.val
    rw [← commute, ← map_smul]
    exact congrArg _ (hx a)

private lemma kerN (z : fiber i Y.dual σ) :
    N Y.dual σ z = 0 ↔ ∃ x, into Y σ x = z := by
  rw [Subtype.ext_iff]
  change Y.dual.DStN i z.val = 0 ↔ _
  rw [Y.dual.DCrisToSt_exact]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨⟨x, (viaSt Y σ _).mpr (hx.symm ▸ z.prop)⟩, Subtype.ext hx⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x.val, rfl⟩

private lemma product (x : PT k E Y.dual B) (y : PT k E Y B) :
    (BSt.N p).baseChange E (PT.dual x y) =
      PT.dual (PT.stMon p E Y.dual x) y + PT.dual x (PT.stMon p E Y y) := by
  induction x using PT.induction_on with
  | zero => simp
  | add _ _ h h' =>
    simp only [map_add, LinearMap.add_apply, h, h']
    exact add_add_add_comm ..
  | tmul =>
    induction y using PT.induction_on with
    | zero => simp
    | add _ _ h h' =>
      simp only [map_add, h, h']
      exact add_add_add_comm ..
    | tmul =>
      rw [PT.stMon_tmul, PT.stMon_tmul, PT.dual_tmul, PT.dual_tmul, PT.dual_tmul,
          LinearMap.baseChange_tmul, BSt.N_mul, TensorProduct.tmul_add]

private lemma skew (hi : IsOpen (Set.range i)) (x : fiber i Y.dual σ) :
    pair Y σ (N Y.dual σ x) + (N Y σ).dualMap (pair Y σ x) = 0 := by
  refine LinearMap.ext fun y => ?_
  change evalLift σ (PT.dual (PT.stMon p E Y.dual x.val.val) y.val.val) +
    evalLift σ (PT.dual x.val.val (PT.stMon p E Y y.val.val)) = 0
  have hz (z : E ⊗[k] K) : (BSt.N p).baseChange E (J z) = 0 := by
    induction z using TensorProduct.inductionOn with
    | add _ _ h h' => rw [map_add, map_add, h, h', add_zero]
    | tmul =>
      rw [Algebra.TensorProduct.map_tmul, LinearMap.baseChange_tmul,
          Nbase, TensorProduct.tmul_zero]
  obtain ⟨z, h, _⟩ := value hi σ x y
  rw [← map_add, ← product, ← h, hz, map_zero]

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

lemma bridge (hi : IsOpenMap i) (hy : Y.PotStAdmissible i) (hd : Y.dual.PotStAdmissible i) :
    Bridge i Y σ := by
  obtain ⟨hinj, hsurj⟩ := perfect σ hi hy hd
  let Z := LinearMap.ker (N Y σ).dualMap
  have h (x) : pair Y σ x ∈ Z ↔ ∃ v, into Y σ v = x := by
    rw [← kerN, ← hinj.eq_iff, map_zero]
    change _ = 0 ↔ _
    have e := skew Y σ hi.isOpen_range x
    exact ⟨fun hz => by rwa [hz, add_zero] at e, fun hz => by rwa [hz, zero_add] at e⟩
  let f := (pair Y σ ∘ₗ into Y σ).codRestrict Z (fun x => (h _).mpr ⟨x, rfl⟩)
  have hf : Function.Bijective f := by
    constructor
    · exact fun _ _ e => into_inj Y σ (hinj (congrArg Subtype.val e))
    · rintro ⟨z, hz⟩
      obtain ⟨x, rfl⟩ := hsurj z
      obtain ⟨v, rfl⟩ := (h x).mp hz
      exact ⟨v, rfl⟩
  exact ⟨N Y σ, fun _ => rfl, LinearEquiv.ofBijective f hf,
    fun x y => value hi.isOpen_range σ (into Y σ x) y⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Columns
