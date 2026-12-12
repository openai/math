module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.LowerMeterBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.CyclicCrossing
import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.PermutationIdentities

/-!
# Transfer at a crossing

Meter transfer needed in §F.5 (binary and quinary).
Cf. Schanuel.MatrixAction.Translation;
crossed-geodesic calculation
as PeriodBounds.Current.Bellows (adaptation; arbitrary temperatures).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit ComplexGL Shear CAT Filter Topology CuspComparison
open scoped Alphabet unitInterval

namespace LeverCalc

variable {R : Type*} [GateSystem R] {A B C : R}
  (g : A ◇ B ⇝ A ◇ B) (h : A ◇ C ⇝ A ◇ C)

def gray (g : A ◇ B ⇝ A ◇ B) (C : R) : A ◇ B ◇ C ⇝ A ◇ B ◇ C :=
  (invG assocG ⨟ g ⨷ idG) ⨟ assocG

def pivot : A ◇ B ◇ C ⇝ (A ◇ C) ◇ B :=
  idG ⨷ swapG ⨟ invG assocG

def sync := gray g C ⨟ ((pivot ⨟ h ⨷ idG) ⨟ invG pivot)

end LeverCalc

open Crossing
variable [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
variable {X Q : Type} [Alphabet X] [Alphabet Q] [AddCommGroup Q]

section

variable (Q)

abbrev turn := F.oldTileKey Q Q Equiv.addLeft

abbrev start (l u : ℝ) := F.beam Q l ⊠ frost F Q u
abbrev curve (u t : ℝ) := run (turn F Q) (F.beam Q u ⊠ F.tile Q u t)

lemma curve_joint (u : ℝ) : curve F Q u u = start F Q u u :=
  F.oldTileKey_fix Q Q _ le_rfl le_rfl

variable [Crossing.Claims]

lemma curve_sq {l u t : ℝ} (h : l ≤ u) (g : u ≤ t) :
    dist (start F Q l u) (curve F Q u t) ^ 2 = (t-l)^2 * width Q := by
  apply ((F.paint_beam Q 0 l).pack (F.paint_tile Q 0 u u)).dist_sq
    (((F.paint_beam Q 0 u).pack (F.paint_tile Q 0 u t)).act
      (g := turn F Q) Reel.strict_ok le_rfl)
  filter_upwards [F.bottom_le l] with j hb
  let z i := Fin ((F.sites 0).length i) → Q
  have s := (Crossing.Claims.paths F.C F.C.jarLeague).highPath (F.warm_page 0 Q)
    (fun i => @Equiv.addLeft (z i) _) (fun i => latin_add (z i))
    (F.k_mono (hb.trans h)) le_rfl
    (Or.inl ⟨F.k_mono hb, F.k_mono h, rfl⟩) (Or.inr ⟨F.k_mono g, rfl⟩)
  simp only [ThermalInput.flask, ← CoreState.dist_val, CoreState.val_pack, CoreState.val_run,
    Dome.val_ghz, ← AuxiliaryCompletion.put_pack, ← AuxiliaryCompletion.put_run, AuxiliaryCompletion.dist_put]
  rw [← CoreState.dist_val, CoreState.val_pack, CoreState.val_run, CoreState.val_pack,
      F.rate_page] at s
  apply s.trans
  rw [F.unit_sq]
  ring

end

open Arena

variable (j : X → Q)

abbrev oldShear := F.oldZip X Q ⨟ F.oldMap (shear j) ⨟ invG (F.oldZip X Q)
abbrev subBy := fun x => Equiv.subRight (j x)
abbrev freshShear := F.oldTileKey X Q (subBy j)

lemma old_fix {l : ℝ} {a : F.A X} (ha : Lower l a) :
    run (oldShear F j) (F.R.embed a ⊠ F.beam Q l) =
      F.R.embed a ⊠ F.beam Q l := by
  rw [← F.R.embed_anchor, oldShear, run_seq, run_seq, ← F.R.embed_pack, ← F.R.embed_run,
    ha,F.R.embed_pack,run_inv]

lemma old_cost (a : F.A X) (u : ℝ) :
    dist (run (oldShear F j) (F.R.embed a ⊠ F.beam Q u)) (F.R.embed a ⊠ F.beam Q u) =
      displacement j a (F.A.anchor Q u) := by
  rw [← F.R.embed_anchor, oldShear, run_seq, run_seq, ← dist_run (F.oldZip X Q), run_inv',
    ← F.R.embed_pack, ← F.R.embed_run,F.R.dist_embed]
  rfl

lemma row_shift :
    idG ⨷ turn F Q ⨟ LeverCalc.sync (oldShear F j) (freshShear F j) =
      LeverCalc.gray (oldShear F j) _ ⨟ idG ⨷ turn F Q := by
  sea_gate (n,k)
  rintro i ⟨a,b,c⟩
  refine Prod.ext rfl ?_
  refine Prod.ext rfl ?_
  funext v
  change (b v + c v) - j (a v) = (b v - j (a v)) + c v
  abel

attribute [local instance low] Fintype.ofFinite
open Classical Panel

variable [PreservesMeans] [F.MatchedTemperature]

omit [AddCommGroup Q] in
lemma license_all [Fintype Q] [DecidableEq Q]
    (a : F.A X) (u : ℝ) (g : ComplexGL Q) (h : Uni g) :
    License F a u (fun _ => g) := by
  rw [license_iff,
    ← dues_first F a (F.A.anchor X u), dues_second F _ _ _ (fun _ => g)]
  exact license_iff.mp (anchor_license _ _ (fun _ => h))

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
