module

public import OAI.NumberTheory.Langlands.LocalWindow

/-!
# Construction of comparison in limits

Define comparison first on pairs reduced to the width. This descends
for naturality reasons without needing to lift short exacts etc.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LocalRecipe

open CategoryTheory.Langlands

open Filter MeasureTheory Depths
open scoped Ac Topology

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}}
variable [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
variable [∀ i, LocalCore (C i)]
variable [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
variable (R : LocalRecipe U C)
variable [Serre.Available.{max u v}] [LocalLimitsKit.{u,v}]

variable {X Y X' Y' Z Z' : R.cat} {d : ℝ}

def pref (d : ℝ) (X : R.cat) : Mor (X ⋆ₒ win d (winUnit R.cat)) X :=
  R.plan.map _ _ (fun i => winPref (R.depth i d) (X.rep i))

theorem pref_nat (d : ℝ) (f : Mor X Y) :
    R.pref d X ≫ₐ f = f ▷ₛ win d (winUnit R.cat) ≫ₐ R.pref d Y := by
  symm
  refine R.plan.natural (sRight _) (AF.id _) (R.pref d) ?_ f
  intro X Y g
  change R.plan.map X Y g ▷ₛ _ ≫ₐ _ = _ ≫ₐ R.plan.map X Y g
  unfold pref
  rw [← map_swr, ← ULPlan.map_seq, ← ULPlan.map_seq]
  exact R.plan.map_congr _ _ fun i => (winPref_nat _ (g i)).symm

def Shallow (d : ℝ) (X : R.cat) : Prop :=
  ∀ᶠ i in U.f, Killed (R.depth i d) (X.rep i)

omit [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)] [∀ i, StarTensor (C i)]
  [∀ i, WindowTensor (C i)] [LocalLimitsKit] in
theorem Shallow.killed {R : LocalRecipe U C} {X : R.cat} (h : R.Shallow d X) :
    Killed d X := by
  rw [killed_iff_tau, ← map_tau]
  rw [← R.plan.map_zero X X]
  exact R.plan.map_congr_ae _ _ (h.mono fun _ hx => killed_iff_tau.mp hx)

def rawComp (d : ℝ) (X Y : R.cat) : Mor (X ⊗ₒ Y) (X ⋆ₒ Y) :=
  R.plan.map _ _ (fun i => winComp (R.depth i d) (X.rep i) (Y.rep i))

omit [LocalLimitsKit] in
theorem rawComp_map
    (hx : R.Shallow d X) (hy : R.Shallow d Y)
    (hx' : R.Shallow d X') (hy' : R.Shallow d Y')
    (f : ∀ i, Mor (X.rep i) (X'.rep i))
    (g : ∀ i, Mor (Y.rep i) (Y'.rep i)) :
    R.plan.map X X' f ⊗ₐ R.plan.map Y Y' g ≫ₐ R.rawComp d X' Y' =
      R.rawComp d X Y ≫ₐ R.plan.map X X' f ⋆ₐ R.plan.map Y Y' g := by
  unfold rawComp
  rw [← map_star, ← ULPlan.map_tensor, ← ULPlan.map_seq, ← ULPlan.map_seq]
  apply ULPlan.map_congr_ae
  filter_upwards [hx,hy,hx',hy'] with i x y x' y'
  exact (winComp_nat x y x' y' (f i) (g i)).symm

local notation "T" d:arg => win d (winUnit R.cat)
local notation "c(" d "," X ")" => (X ⊗ₒ T d)

omit [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] in
theorem shallow_unit (d : ℝ) : R.Shallow d (T d) :=
  Eventually.of_forall fun _ => killed_win _ _

omit [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] in
theorem shallow_c (d : ℝ) (X : R.cat) : R.Shallow d c(d,X) :=
  (R.shallow_unit d).mono fun _ h => h.tensor_left _

theorem rawComp_one (hy : R.Shallow d Y) (f : Mor X X') :
    (f ▷ₐ T d) ▷ₐ Y ≫ₐ R.rawComp d c(d,X') Y =
      R.rawComp d c(d,X) Y ≫ₐ (f ▷ₐ T d) ▷ₛ Y := by
  let F := tRight (T d)
  refine R.plan.natural (F.seq (tRight Y)) (F.seq (sRight Y))
    (fun X => R.rawComp d c(d,X) Y) ?_ f
  intro X X' a
  change (R.plan.map X X' a ▷ₐ T d) ▷ₐ Y ≫ₐ _ =
    _ ≫ₐ (R.plan.map X X' a ▷ₐ T d) ▷ₛ Y
  rw [← R.plan.map_whiskerRight]
  exact R.rawComp_map (R.shallow_c ..) hy (R.shallow_c ..) hy _ (fun _ => aid _)

theorem rawComp_two (hx : R.Shallow d X) (g : Mor Y Y') :
    X ◁ₐ (g ▷ₐ T d) ≫ₐ R.rawComp d X c(d,Y') =
      R.rawComp d X c(d,Y) ≫ₐ X ◁ₛ (g ▷ₐ T d) := by
  let F := tRight (T d)
  refine R.plan.natural (F.seq (tLeft X)) (F.seq (sLeft X))
    (fun Y => R.rawComp d X c(d,Y)) ?_ g
  intro Y Y' b
  change X ◁ₐ (R.plan.map Y Y' b ▷ₐ T d) ≫ₐ _ =
    _ ≫ₐ X ◁ₛ (R.plan.map Y Y' b ▷ₐ T d)
  rw [← R.plan.map_whiskerRight]
  exact R.rawComp_map hx (R.shallow_c ..) hx (R.shallow_c ..) (fun _ => aid _) _

theorem rawComp_c (d : ℝ) (f : Mor X X') (g : Mor Y Y') :
    (f ▷ₐ T d) ⊗ₐ (g ▷ₐ T d) ≫ₐ R.rawComp d c(d,X') c(d,Y') =
      R.rawComp d c(d,X) c(d,Y) ≫ₐ (f ▷ₐ T d) ⋆ₐ (g ▷ₐ T d) := by
  rw [← wr_seq_wl, Mor.seq_assoc, rawComp_two _ (R.shallow_c ..),
    ← Mor.seq_assoc, rawComp_one _ (R.shallow_c ..), Mor.seq_assoc, swr_seq_swl]

def starIso (a : IsoA X X') (b : IsoA Y Y') : IsoA (X ⋆ₒ Y) (X' ⋆ₒ Y') :=
  @IsoA.tensor _ StarTensor.alt _ _ _ _ a b

theorem star_tail_iso (hx : Killed d X) (hy : Killed d Y) :
    (winTail d X ⋆ₐ winTail d Y).IsIso :=
  (R.starIso ((tailProj_winTail _ _).isIso hx).iso ((tailProj_winTail _ _).isIso hy).iso).hom_isIso

open Classical in
def passage (d : ℝ) (X Y : R.cat) : Mor (X ⊗ₒ Y) (X ⋆ₒ Y) :=
  if h : Killed d X ∧ Killed d Y then
    (winTail d X ⊗ₐ winTail d Y ≫ₐ R.rawComp d c(d,X) c(d,Y)) ≫ₐ
      (R.star_tail_iso h.1 h.2).iso.inv
  else 0

theorem passage_tail (hx : Killed d X) (hy : Killed d Y) :
    R.passage d X Y ≫ₐ winTail d X ⋆ₐ winTail d Y =
      winTail d X ⊗ₐ winTail d Y ≫ₐ R.rawComp d c(d,X) c(d,Y) := by
  rw [passage,dite_eq_left (And.intro hx hy),Mor.seq_assoc]
  erw [(R.star_tail_iso hx hy).iso.inv_hom, Mor.seq_aid]

theorem passage_eq (hx : R.Shallow d X) (hy : R.Shallow d Y) :
    R.passage d X Y = R.rawComp d X Y := by
  apply (R.star_tail_iso hx.killed hy.killed).cancel_right.mp
  rw [R.passage_tail hx.killed hy.killed, ← R.map_winTail, ← R.map_winTail]
  exact R.rawComp_map hx hy (R.shallow_c ..) (R.shallow_c ..) _ _

theorem passage_nat
    (hx : Killed d X) (hy : Killed d Y)
    (hx' : Killed d X') (hy' : Killed d Y')
    (f : Mor X X') (g : Mor Y Y') :
    R.passage d X Y ≫ₐ f ⋆ₐ g = f ⊗ₐ g ≫ₐ R.passage d X' Y' := by
  apply (R.star_tail_iso hx' hy').cancel_right.mp
  rw [Mor.seq_assoc, sMap_seq_sMap, winTail_nat _ f, winTail_nat _ g, sMap_seq,
    ← Mor.seq_assoc, passage_tail R hx hy, Mor.seq_assoc, ← rawComp_c,
    Mor.seq_assoc (f ⊗ₐ g), passage_tail R hx' hy', ← Mor.seq_assoc, ← tMap_seq,
    ← winTail_nat _ f, ← winTail_nat _ g, tMap_seq, Mor.seq_assoc]

end OAI.NumberTheory.Langlands.LocalRecipe
