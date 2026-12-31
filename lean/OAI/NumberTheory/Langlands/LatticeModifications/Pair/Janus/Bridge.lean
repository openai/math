module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Janus.Rotor
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal.BatchDeal
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.PlotAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Janus.Rotor.Coupler

/-! # Twin lights to landing -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Janus

open CategoryTheory.Langlands
open scoped Ac
open ActionA


variable {S E : Ac.{0}} [Tensor S] [Abel S] [Measured S] [Abel E] [Measured E]
  {F : AF S E} {A : Active F}
  {T : Store.{0}} {d : Stored T A} {r : T.Region}
  {y : ActionA E S} {z : (regular S).ModData y F}
  {X Y Z : TriCat.{0}} {I J : Type*}
  {u : Album F X I} {v : Album F Y J}
  {ι : Type} [Finite ι] {dims : ι → ℕ} {p : Panel dims}
  {b : Budget} {price : Price Z}
  {f : AF X.ac Z.ac} {g : AF Y.ac Z.ac}
  {E' : Ac.{0}} [Abel E'] [Measured E'] {e : AF E E'}

theorem bridge [TensorExact S]
    (m : u.SetUp z d r) (n : v.SetUp z d r)
    (a : u.Band p) (priceOld : Price X)
    {t : p.Point → J}
    {δ : ∀ x, IsoA (u.wire (a.tile x)) (v.wire (t x))}
    (shiftF : Shift f) (shiftG : Shift g) (scale : e.Scales 1)
    (lights : TwinLights u v a.tile t f g e b price (fun x => F.iso (δ x)))
    {y₀ : Hall S} {M : Type}
    {D : Deal m.hall y₀ M} {D' : Deal n.hall y₀ M}
    (rule : ∀ x j Ω, D'.ker (t x) j Ω =
      ((δ x).inv ▷ₐ y₀.wire j).pull (D.ker (a.tile x) j Ω))
    {w : Z → ℝ}
    (bounded : IsCharge w ∧ ∃ C, ∀ U, |w U| ≤ C * price.mass U) :
    ∃ (h : Landing S) (i : Port m.hall.batch h) (j : Port n.hall.batch h) (w' : h.cat → ℝ),
      Overlap D'.batch D.batch (m.booth a b priceOld) j i ∧
      h.Bounded w' ∧
      (∀ x, w' (i.obj x) = w (Z.unpack (f (X.pack x)))) ∧
      (∀ x, w' (j.obj x) = w (Z.unpack (g (Y.pack x)))) := by
  obtain ⟨ρ⟩ := rotor_exists m n shiftF shiftG lights
  let D₀ := (ρ.deal D).batch
  let booth := ρ.mosaic.booth b price
  obtain ⟨i,hi,ix,gi,ei⟩ := land D.batch D₀ ρ.left booth ⟨scale, shiftF⟩
    (m.booth a b priceOld).idx (fun k => ρ.left_batch D scale.exact (p.entry b k))
  have r (k) : ∃ j, Connect D'.batch D₀ ρ.right j (booth.idx k) :=
    ρ.right_batch D scale.exact rule _
  choose jx cj using r
  obtain ⟨j,hj,_,gj,ej⟩ := land D'.batch D₀ ρ.right booth ⟨scale, shiftG⟩ jx cj
  exact ⟨booth.here, i, j, w,
    ⟨ρ.projects, gj, gi, fun k => ⟨k,ix k⟩, fun _ _ _ _ h =>
      (ej _ _ _ _ h).trans (ei _ _ _ _ h).symm⟩,
    bounded,
    fun x => congrArg w (hi x), fun x => congrArg w (hj x)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Janus
