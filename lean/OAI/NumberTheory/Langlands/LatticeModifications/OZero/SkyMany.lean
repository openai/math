module

public import OAI.NumberTheory.Langlands.LatticeModifications.OZero.SkyCoin
import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Portfolio
import OAI.NumberTheory.Langlands.LatticeModifications.Market

/-!
# Snapshot earnings at joint prices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.OZero

open scoped Ac

open Filter Supply PressureRoots Emolument

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {I : Type} [GenericKit.{0}]
  {p : Nat.Primes} {K : LabelKit} {R : RateAtlas K}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {l : S.Scope p} {y : ℕ → S.QuakeShape} [Serre.Available.{0}]
  {U : UFrame I} {T : I → Terrain l y} {t : Terrain l y}
  {z : I → Badge → ℕ} {A : Badges} {q : Gears} {v : Viewport U}
  {h : ∀ i, (T i).venue.Pose A.slots → ℝ}

lemma shines_of_earns (one : ∀ i, v.width i = 1)
    (cred : Credited U D T q A z v.W h)
    (a : Coin D T t q A z v) (x)
    (earns : Earns U D T q A z v.W h x)
    (sh : ((globe D T t q A z).sound v).Shows x a) :
    Shines D T t q A z v h a := by
  refine ⟨cred, fun y => ?_⟩
  let S := (globe D T t q A z).sound v
  let m := rate U T q (fun i => A.withZoom (z i))
  have scale (i) : S.scale i = m.unit i := by
    change v.width i * _ = _
    rw [one, one_mul]
    exact Terrain.cap_unit (fun _ => D) z T t q A i
  have below (x y : ∀ i, Sb ((globe D T t q A z).bus v i)) :
      S.sub x ≤ S.sub y ↔ m.Below x y := by
    simp only [Sound.sub_le_iff, scale, Emolument.Micro.Below]
  change _ ↔ S.Shows y a
  erw [Sound.Shows, ← sh.val, le_antisymm_iff, below, below]
  exact ⟨fun hy => ⟨hy.least earns.covers, earns.least hy.covers⟩,
    fun hy => earns.congr hy.2 hy.1⟩

variable {α : Type} [Fintype α]

/-- Joint earnings in the same workspace, through same capsule year. -/
theorem shines_joint (one : ∀ i, v.width i = 1) (desk : (Terrain.land T t z).Valid U A)
    (h : α → ∀ i, (T i).venue.Pose A.slots → ℝ)
    (a : α → Coin D T t q A z v)
    (hs : ∀ j, Shines D T t q A z v (h j) (a j)) :
    Shines D T t q A z v (fun i x => ⨆ j, h j i x)
      (Finset.univ.sup a) := by
  choose y sh using fun j => ((globe D T t q A z).sound v).exists_shows (a j)
  have shsup (s : Finset α) : ((globe D T t q A z).sound v).Shows
      (fun i => s.sup fun j => y j i) (s.sup a) := by
    classical
    induction s using Finset.induction with
    | empty => simp only [Finset.sup_empty]; exact ((globe D T t q A z).sound v).shows_bot
    | @insert j s _ ih => simp only [Finset.sup_insert]; exact (sh j).sup ih
  refine shines_of_earns one
    (Credited.ciSup h ⟨.of_forall v.W_pos, _, desk⟩ fun j => (hs j).1) _ _ ?_ (shsup _)
  exact ZPay.envelope_ciSup (b := .double) h y fun j => ((hs j).2 _).mpr (sh j)

end OAI.NumberTheory.Langlands.LatticeModifications.OZero
