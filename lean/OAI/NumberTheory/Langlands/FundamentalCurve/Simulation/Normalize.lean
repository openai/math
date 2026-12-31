module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Simulation.Lab
public import OAI.NumberTheory.Langlands.UFrame.NSABasic
import OAI.NumberTheory.Langlands.WireSys.Fore
import OAI.NumberTheory.Langlands.WireSys.OfCategory
import OAI.NumberTheory.Langlands.TensorPP.OfCategoryInterchange

/-!
# Normalizing a family

We can refine to a countably incomplete ultrafilter, and normalize
spectators to length 1 by padding. Here we use availability of arbitrary
positive lengths in the category.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Simulation

open scoped Ac
open Filter hiding map_inf map_sup

variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
variable {I : C → Type} {X Y : C}

namespace Lab
variable (L : Lab I) (K : C)

local notation "W" => WireSys.ofCategory C

@[instance_reducible] private def pad : Lab I where
  H := K ⊗ₒ L.H
  cut x := (W).fore K (L.cut x)

private theorem cut_pad (x : I X) : (L.pad K).cut x = (W).fore K (L.cut x) := rfl

private theorem left_pad (x : I X) (Y : C) :
    (L.pad K).left x Y = (W).fore K (L.left x Y) :=
  ((W).fore_cyl12 K (L.cut x) Y).symm

private theorem right_pad (X : C) (y : I Y) :
    (L.pad K).right X y = (W).fore K (L.right X y) :=
  ((W).fore_cyl13 K (L.cut y) X).symm

private theorem old_pad (z : Sb X) :
    (tLeft (L.pad K).H).sub z = (W).fore K ((tLeft L.H).sub z) := by
  rw [← TensorPP.ofCategory_lcyl, ← TensorPP.ofCategory_lcyl]
  exact ((W).fore_lcyl K z).symm

private theorem sends_pad (x : I X) (y : I Y) (g : Mor X Y)
    (h : (L.H ◁ₐ g).push (L.cut x) ≤ L.cut y) :
    ((L.pad K).H ◁ₐ g).push ((L.pad K).cut x) ≤ (L.pad K).cut y :=
  ((W).fore_map_wl K g (L.cut x)).ge.trans (((W).fore K).monotone h)

end Lab

variable {A : Type} {l : Filter A} [l.NeBot] {lab : A → Lab I} {s : Size I}

private theorem refineUltra {P : A → Prop} (h : ∀ᶠ a in l, P a) :
    ∃ (B : Type) (U : UFrame B) (p : B → A), U.CI ∧ Tendsto p U.f l ∧ ∀ b, P (p b) := by
  classical
  obtain ⟨a₀,h₀⟩ := h.exists
  let p (a) := if P a then a else a₀
  have hp : Tendsto p l l := tendsto_id.congr' (h.mono fun _ ha => (ite_eq_left ha).symm)
  let V : UFrame A := ⟨Ultrafilter.of l⟩
  refine ⟨_, V.prod UFrame.omega, p ∘ Prod.fst, inferInstance,
    (hp.mono_left (Ultrafilter.of_le _)).comp (V.prodFst _).tendsto, fun b => ?_⟩
  dsimp [p]
  split <;> assumption

theorem Family.normalize (h : Family l lab s) (r : ∀ x : ℝ, 0 < x → ∃ K, len C K = x) :
    ∃ (B : Type) (U : UFrame B) (L : B → Lab I),
      U.CI ∧ Family U.f L s ∧ (∀ b, len C (L b).H = 1) ∧
      ∀ f, Simulates U.f L s f → Simulates l lab s f := by
  obtain ⟨B,U,p,hU,t,pos⟩ := refineUltra h.pos
  choose K hK using fun b => r _ (inv_pos.mpr (pos b))
  have one (b) : len C ((lab (p b)).pad (K b)).H = 1 :=
    (len_tObj (K b) (lab (p b)).H).trans (by rw [hK, inv_mul_cancel₀ (pos b).ne'])
  refine ⟨B,U,_,hU,?_,one,?_⟩
  · refine ⟨.of_forall (fun b => by rw [one]; exact zero_lt_one), ?_, ?_, ?_⟩
    · intro X x
      apply ((h.rank x).comp t).congr
      intro b
      rw [Function.comp_apply, one, div_one, Lab.cut_pad, RankHom.rk_apply, WireSys.fore_scale,
        WireSys.mass_ofCategory, hK, div_eq_mul_inv, mul_comm]
    · intro X Y x y
      obtain ⟨z,e,hz⟩ := h.both x y
      refine ⟨z,e,?_⟩
      filter_upwards [t.eventually hz] with b hb
      rw [Lab.cut_pad, Lab.left_pad, Lab.right_pad, ← map_inf]
      exact RankHom.monotone _ hb
    · intro X Y x y
      obtain ⟨z,e,hz⟩ := h.either x y
      refine ⟨z,e,?_⟩
      filter_upwards [t.eventually hz] with b hb
      rw [Lab.cut_pad, Lab.left_pad, Lab.right_pad, hb, map_sup]
  · intro f s'
    refine ⟨s'.rank, ?_, ?_, ?_, ?_⟩
    · intro X x z hz
      apply s'.old
      filter_upwards [t.eventually hz] with b hb
      rw [Lab.cut_pad, Lab.old_pad, hb]
    · intro X Y x y g hg
      apply s'.sends
      filter_upwards [t.eventually hg] with b hb
      exact Lab.sends_pad _ _ _ _ _ hb
    · intro X Y x z hz
      apply s'.left
      filter_upwards [t.eventually hz] with b hb
      rw [Lab.left_pad, Lab.cut_pad, hb]
    · intro X Y y z hz
      apply s'.right
      filter_upwards [t.eventually hz] with b hb
      rw [Lab.right_pad, Lab.cut_pad, hb]

end OAI.NumberTheory.Langlands.FundamentalCurve.Simulation
