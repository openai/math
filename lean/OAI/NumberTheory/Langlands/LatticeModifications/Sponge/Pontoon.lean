module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Banked
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Slate
public import OAI.NumberTheory.Langlands.GateBound
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.SoftSeat

/-!
Passive gap bound on a Gallery kernel from Banked.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge

open Pair.Illum Supply PIT Cuisine
open scoped Ac

variable {I : Type} {f : Starlight} {U : UFrame I}
variable {m : f.records I} [Serre.Available.{0}]
local notation "P" => U.ranked (fun _ => f.H)
local notation "Q" => U.ranked (fun _ => f.W.C)
local notation "W" => f.lamp m

section

variable (x y : Slate f U m)

private lemma xok :
    (P).ok fun i => f.t.contract (x.tray.val i) :=
  (P).ok_rep x.full

private lemma viaYear :
    ((f.via U).mul x.tray y.tray).hom =
      (P).map (x.full ⊗ₒ y.full) (f.via U (x.tray ⊗ₒ y.tray))
        (fun i => (f.t.contract.mul (x.tray.val i) (y.tray.val i)).hom) :=
  rfl

private lemma seeYear (X Y : f.A U) (δ : ∀ i, Mor (X.rep i) (Y.rep i)) :
    (f.see U).map ((P).map X Y δ) =
      (Q).map _ _ (fun i => f.W.F.map (δ i)) :=
  (P).sendFamily_map (h := U.pass_ranked _ (fun _ => f.scale)) ..

local notation "z" => glow W (x.box.mul y.box)
local notation "hit" => Pattern.hit (p := W) (fusion _ x.box y.box)

private lemma fuse (hz : (Q).ok z) :
    x.fuse y = seam U f.scale (xok x) (xok y) hz hit := by
  let A := f.see U (x.full ⊗ₒ y.full)
  let B := f.see U (f.via U (x.tray ⊗ₒ y.tray))
  erw [Slate.fuse, viaYear, seeYear]
  change (Q).map A B _ ≫ₐ ((Q).totalIso B.rep _).inv ≫ₐ
    (Q).totalMap _ z hit = _
  unfold seam
  apply ((Q).totalIso z hz).hom_monic.cancel.mp
  erw [Mor.seq_assoc, Mor.seq_assoc, ULPlan.totalMap_hom (a := (Q).ok_rep B),
    IsoA.inv_hom_seq]
  erw [Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid, ← ULPlan.map_seq]
  rfl

variable (R : Stock.Step U (fun _ => f.W) (fun _ => f.scale))

private lemma soften (K : Sb (meal U W (x.box.mul y.box))) {s r : ℝ}
    (h : Cushion (fusion _ x.box y.box) K s r) :
    Spring R.stock ((x.fuse y).pull K) s r := by
  by_cases hz : (Q).ok z
  · rw [fuse x y hz]
    exact hem U f.tight f.scale _ _ R hz hit K h
  have gapz : ∀ B C : Sb (meal U W (x.box.mul y.box)), gap B C = 0 := by
    change ∀ B C : Sb ((Q).totalObj z), gap B C = 0
    rw [ULPlan.totalObj, dite_eq_right hz]
    intro B C
    have zr (D : Sb (0 : (Q).cat)) : rk D = 0 :=
      le_antisymm ((rk_mono (le_top : D ≤ ⊤)).trans (by simp)) ((len _).sb_nonneg D)
    rw [gap, zr, zr, sub_self]
  intro V'
  obtain ⟨V,rfl⟩ := (Q).sub_surjective (f.see U x.full) V'
  have rank : rk ((Q).totalSub _ V) =
      rk ((Q).sub (f.see U x.full) V) := by
    rw [ULPlan.totalSub_eq _ _ ((Q).ok_rep (f.see U x.full))]
    exact (len _).sb_push_monic (IsoA.inv_monic _) _
  calc
    _ = s * rk ((Q).totalSub _ V) := by rw [rank]
    _ ≤ _ := h V
    _ ≤ _ := by
      gcongr
      rw [gapz]
      exact gap_nonneg ..

end

open Filter

variable {Z : Type} [GeneralizedBooleanAlgebra Z] {F : Face} {S T : Finset ℕ}
variable {r : Recipe U (f.lamp m) Z} {area : Z → ℝ} {κ : ℝ}

/-- Gate bound at a pair of Photos. Here both boxes should be unit mass;
`test` says that kernel is contained in the indicated pullback after developing.
Use Spool.step as R. -/
theorem Banked.photo (R : Stock.Step U (fun _ => f.W) (fun _ => f.scale))
    (x y : Photo f U m)
    (h : Banked (m.station U F) r area κ S T x.w y.w)
    (beat : Beat (f.press m) (m.station U F) S T x.w y.w 1 1 x.box y.box)
    (gate : y.ι.IsIso)
    (test : ∀ z, (f.see U).sub (x.kernel y r z) ≤
      (x.twice y).pull (r.k (x.w+y.w) (x.box.mul y.box) z)) :
    ∀ ε > 0, ∀ Ω, ∀ᶠ π : Finpartition Ω in atBot, ∀ z ∈ π.parts,
      GapBound (x.kernel y r z) (κ * area z) (ε * area z) := by
  intro ε he Ω
  filter_upwards [h beat ε he Ω] with π hp z hz
  apply seat f.tight R (soften x.toSlate y.toSlate R _ (hp z hz)) x.mono gate.iso
  rw [R.scales.exact.sub_push, Mor.push_le_iff, ← Mor.seq_pull]
  exact test z

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
