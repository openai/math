module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle.Fledge
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle.Weave
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Vanishing
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Joint

/-!
# Sheaf H¹ vanishing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle

open CategoryTheory Pre

variable {k : Type} [CommRing k] {D : Display k} {X Y Z : D.Test}
variable {M N : Vest D} {ι : Type}

namespace Vest.Hom

variable {M' N' : Vest D} {p : M.Hom N}

def Onto (p : M.Hom N) : Prop :=
  ∀ X (z : N.obj X), Locally X fun Y f => ∃ v, p.app Y v = N.res f z

theorem via (a : M'.Iso M) (b : N'.Iso N)
    (h : ∀ q : M'.Hom N', q.Onto → q.Splits) (ho : p.Onto) : p.Splits := by
  let q := b.symm.hom.comp (p.comp a.hom)
  have nat (X) (x) : b.app X (q.app X x) = p.app X (a.app X x) :=
    (b.app X).apply_symm_apply _
  have sur : q.Onto := fun X z =>
    (ho X (b.app X z)).mono fun Y f ⟨v, hv⟩ =>
      ⟨(a.app Y).symm v, (b.app Y).injective (by
        rw [nat, (a.app Y).apply_symm_apply, hv, b.natural])⟩
  obtain ⟨s, hs⟩ := h q sur
  refine ⟨a.hom.comp (s.comp b.symm.hom), fun X z => ?_⟩
  change p.app X (a.app X (s.app X ((b.app X).symm z))) = z
  rw [← nat, hs, LinearEquiv.apply_symm_apply]

end Vest.Hom

open scoped Matrix

variable [IsSite D] {j : Type} [Fintype ι] [DecidableEq ι] [Fintype j] [DecidableEq j]

theorem Needle.onto_point
    {T : TransLaw D (FrameGL ι)} {U : TransLaw D (FrameGL j)}
    (a : Needle T U) (ho : (stitch a).Onto) (x : X.base.space) :
    ∃ m : Matrix ι j ℂ, a.val X x * m = 1 := by
  have pre (z : j → ℂ) : ∃ v, a.val X x *ᵥ v = z := by
    obtain ⟨Y, f, y, -, ⟨v, hv⟩, rfl⟩ := (ho X (Vector.const _ z)).point x
    let w := (show Vector Y ι from v).down y
    have h : a.val Y y *ᵥ w = (U.trans f y).val *ᵥ z :=
      congrArg (fun u : Vector Y j => u.down y) hv
    let v₀ := (T.trans f y)⁻¹.val *ᵥ w
    have e : (U.trans f y).val *ᵥ (a.val X (locMap f y) *ᵥ v₀) =
        (U.trans f y).val *ᵥ z := by
      rw [Matrix.mulVec_mulVec, ← a.natural]
      dsimp only [v₀]
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, h]
    exact ⟨v₀, by
      change a.val X (locMap f y) *ᵥ v₀ = z
      simpa using congrArg ((U.trans f y)⁻¹.val.mulVec) e⟩
  choose v hv using fun d => pre fun e => (1 : Matrix j j ℂ) e d
  exact ⟨Matrix.of fun i d => v d i, Matrix.ext fun e d => congrFun (hv d) e⟩

variable {S : Type} [Finite S]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {L : TransLaw D G} {σ : Sheeting G S}

theorem weave_split (u : Universal L) (V : SheetRep σ ι) (W : SheetRep σ j)
    (p : (weave (V.bundle L)).Hom (weave (W.bundle L))) (ho : p.Onto) : p.Splits := by
  obtain ⟨b, rfl⟩ := (weave_bijective _ _).2 p
  obtain ⟨a, ha⟩ := u.bundle_ext_split V W b (fun X x s =>
    (pins b).onto_point (X := plain (L.push σ) X s) ho x)
  have h := congrArg weaveMap ha
  rw [weaveComp, weaveId] at h
  exact ⟨weaveMap a, fun A z => congrArg (fun v => Vest.Hom.app v A z) h⟩

theorem bundle_split (u : Universal L) (c : SheetConnected (L.push σ))
    {M N : Vest (Slice (L.push σ))} (hM : M.FLF) (hN : N.FLF)
    (p : M.Hom N) (ho : p.Onto) : p.Splits := by
  obtain ⟨n, V, ⟨a⟩⟩ := weave_essSurj u c hM
  obtain ⟨m, W, ⟨b⟩⟩ := weave_essSurj u c hN
  exact Vest.Hom.via a b (weave_split u V W) ho

/-- Vanishing of ordinary H¹ (torsor formulation). -/
theorem bundle_vanish (u : Universal L) (c : SheetConnected (L.push σ))
    {M : Vest (Slice (L.push σ))} (hM : M.FLF) : M.Vanish :=
  fun P => point_of_split P
    (bundle_split u c (cone_flf P hM) unit_flf (aug P)
      fun A _ => (aug_loc P A).mono fun _ _ h => h _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle
