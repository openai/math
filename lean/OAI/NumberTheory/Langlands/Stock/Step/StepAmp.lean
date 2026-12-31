module

public import OAI.NumberTheory.Langlands.Stock.Step.StepHide
public import OAI.NumberTheory.Langlands.WireSys.Amplifier.LiftAmp

/-!
# Stepping a stock amplifier
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Stock.Step

open scoped Ac

variable {I : Type} {U : UFrame I} {H : Ac.{0}} [Abel H] [Measured H]
  [Tensor H] [TensorMeasured H] [Serre.Available.{0}]
  {S : Store.{0}} {B : ChartBook S} {K : PackOn B H}

local notation "P" => U.ranked (fun _ => H)
local notation "w" => WireSys.ofCategory H
local notation "u" => WireSys.ofCategory (ULPlan.cat P)
local notation "L" => K.after (U.rankedDiagT H)

variable {W : Stock H S} [W.Sound] {h : ∀ _ : I, W.F.Scales 1}
  (R : Step U (fun _ => W) h) (A : (WireSys.ofCategory H).Amplifier K W.sys)

local notation "Q" => U.ranked (fun _ => W.C)

theorem shut_install {a b c : B.Chart} (g : B.Split a b c)
    {X : (P).cat} (s : Sb ((L).bat b ⊗ₒ X)) :
    R.shut A c X ((L).install u g s) = R.shut A b X s := by
  obtain ⟨p,rfl⟩ := (P).sub_surjective _ s
  erw [install_sub_ranked, shut_sub, shut_sub]
  exact (Q).sub_congr _ fun i => A.close_install g (p i)

theorem shut_lcyl (a : B.Chart) (X : (P).cat) (p : ∀ i, Sb (X.rep i)) :
    R.shut A a X ((u).ten.lcyl ((L).bat a) ((P).sub X p)) =
      (Q).sub (R.stock.F X) (fun i => A.base (p i)) := by
  rw [lcyl_sub_ranked, shut_sub]
  exact (Q).sub_congr _ fun i => A.close_lcyl a (p i)

/-- Amplifier on a step, for the diagonally embedded pack. -/
def amplifier : (u).Amplifier L R.stock.sys where
  small := amp_small A
  base := (R.ampHide A B.empty).comp ((u).spectateEmb _ _)
  hide := R.ampHide A
  hide_install {_ _ _} g {_} s := R.shut_install A g s
  hide_lcyl a {X} s := by
    obtain ⟨p,rfl⟩ := (P).sub_surjective X s
    exact (R.shut_lcyl A a X p).trans (R.shut_lcyl A B.empty X p).symm

theorem amplifier_close_sub (a : B.Chart) (X : (P).cat)
    (p : ∀ i, Sb (K.bat a ⊗ₒ X.rep i)) :
    (R.amplifier A).close a ((P).sub ((L).bat a ⊗ₒ X) p) =
      (Q).sub (R.stock.F X) (fun i => A.close a (p i)) :=
  R.shut_sub A a X p

theorem amplifier_base_sub (X : (P).cat) (p : ∀ i, Sb (X.rep i)) :
    (R.amplifier A).base ((P).sub X p) =
      (Q).sub (R.stock.F X) (fun i => A.base (p i)) :=
  R.shut_lcyl A B.empty X p

omit [W.Sound] in
theorem move_sub_stock (X : (P).cat) (m : I → S.Move)
    (p : ∀ i, Sb (W.F (X.rep i))) :
    (R.stock.ctrl.storage X).move (U.cls m) ((Q).sub (R.stock.F X) p) =
      (Q).sub (R.stock.F X) (fun i => (W.ctrl.storage _).move (m i) (p i)) :=
  R.move_sub m X p

theorem amplifier_dances (d : A.Dances (.id S) W.ctrl.storage)
    (ρ : S.Hom (U.store fun _ => S))
    (r : ∀ x, ρ.region x = U.cls (fun _ => x))
    (m : ∀ x, ρ.move x = U.cls (fun _ => x)) :
    (R.amplifier A).Dances ρ R.stock.ctrl.storage where
  support {X} a s := by
    obtain ⟨p,rfl⟩ := (P).sub_surjective ((L).bat a ⊗ₒ X) s
    erw [amplifier_close_sub, r]
    intro j k e
    obtain ⟨j,rfl⟩ := U.cls_surjective j
    obtain ⟨k,rfl⟩ := U.cls_surjective k
    rw [move_sub_stock, move_sub_stock]
    exact (Q).sub_congr_ae _ (((U.store_agree _ ..).mp e).mono fun i ei => d.support a (p i) ei)
  equiv {j a b} g {X} s := by
    obtain ⟨p,rfl⟩ := (P).sub_surjective ((L).bat a ⊗ₒ X) s
    erw [amplifier_close_sub, m, move_sub_stock, relocate_sub_ranked, amplifier_close_sub]
    exact (Q).sub_congr _ fun i => d.equiv g (p i)

end OAI.NumberTheory.Langlands.Stock.Step
