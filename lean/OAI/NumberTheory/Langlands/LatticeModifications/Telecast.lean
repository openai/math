module

public import OAI.NumberTheory.Langlands.LatticeModifications.ScaleRedeem
public import OAI.NumberTheory.Langlands.LatticeModifications.Film.Boxes
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.SeaAir

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Lab Film _root_.Filter _root_.Topology Euler Wall Wall.Ordnance
open scoped CoeffNorm

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type} [Finite σ] [Finite τ]
    {b : A.ChartBook σ} {d : B.ChartBook τ}
    {f : Chord A σ B τ}
    {X : A.Rig} {Y : B.Rig}
    {x : b.shelf.Active X} {y : d.shelf.Active Y}

open ChartBook
namespace Matinee.Valid
variable {F : Matinee b} (v : F.Valid)

lemma cap_at {u r z t l m a}
    (x : b.shelf.Active X) (ok : (orthant σ).NN u)
    (B : Box (orthant σ) u r z t l m a) (k) :
    (v.meter x t l).CapAt u k r
      (rateCap k l.length F.dim r m a * F.mass z) :=
  fun _ c => v.value x ok c B

lemma trail (sb : b.Scaffold) (t l) :
    ∃ U : Ultrafilter b.Spot, (U : Filter b.Spot) ≤ b.season ∧
      ∀ᶠ x in (U : Filter b.Spot), x.meter = v.meter x.active t l := by
  let := sb.ample
  let p : b.Spot → Prop := fun x => x.meter = v.meter x.active t l
  have : (b.season ⊓ 𝓟 {y | p y}).NeBot := by
    rw [← frequently_iff_neBot]
    intro h
    obtain ⟨X,x,j⟩ := (sb.active.and ((in_season _).mp h)).exists
    exact j x (v.meter x t l) rfl
  exact ⟨Ultrafilter.of _,(Ultrafilter.of_le _).trans inf_le_left,
    ((Ultrafilter.of_le _).trans inf_le_right) (mem_principal_self _)⟩



variable (sb : b.Scaffold) {U : Ultrafilter b.Spot} {t l}
    (hi : (U : Filter b.Spot) ≤ b.season)
    (g : ∀ᶠ x in (U : Filter b.Spot), x.meter = v.meter x.active t l)

include sb hi g in
theorem on_trail {u} (h : u ∈ b.purse) :
    Now U u (runeAt t l (v.redeem u)) := by
  rintro s rfl
  apply tendsto_const_nhds.congr'
  filter_upwards [g,((in_season
    (fun x =>
      runeAt t l (v.redeem s) = snapshot s x.active (v.meter x.active t l))).mpr
    (by
      filter_upwards [redemption sb s h,h.1 s rfl] with X e k x _
      rw [e x v,v.at_kiosk x t l (k x)]))
    |>.filter_mono hi] with x a e
  rw [← a] at e
  exact e

include sb in
lemma redeem_degree {u} (h : u ∈ b.purse) :
    (v.redeem u).totalDegree ≤ F.dim := by
  let := sb.ample
  induction u using Germ.inductionOn with | _ s =>
  obtain ⟨_,x,k⟩ := (sb.active.and (redemption sb s h)).exists
  rw [k x v]
  exact degree ..

end Matinee.Valid

namespace Film

lemma box_for {ι : Type} (L : Lab ι) (u r t l) :
    ∃ z m a, Box L u r z t l m a := by
  obtain ⟨y,h⟩ := L.exists_pos
  let z : ι → ℂ := fun i => ⟨0,y i⟩
  obtain ⟨_,_,-,-,k⟩ := compact_box u r
    isCompact_singleton (Set.singleton_subset_iff.mpr (show z ∈ L.tube from h))
    (isCompact_singleton (x := t+z)) (List.finite_toSet l).isCompact
  exact ⟨_,_,_,k z rfl t rfl l fun _ i => i⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Film
