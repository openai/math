module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk
import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Market.Display

/-!
# Realization lemmas
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk

open ArithmeticIntersections FundamentalCurve
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level} {ι : Type}
open Pairing
variable {n : ℕ} {K : Kit B.k} {b : Bunch K.G.Z n} {J P : Type}
variable [AddCommMonoid P] [LE P] {d : Desk L ι J K b P}
variable {X Y : L.Spool} {C D : Type} [CommRing C] [CommRing D]
variable [Algebra B.k C] [Algebra B.k D]
variable {ρ : ι → C →ₐ[B.k] X.End} {σ : ι → D →ₐ[B.k] Y.End}

public lemma Realizes.pulls {g a} (h : d.Realizes Y σ g a)
    (hd : d.m.Valid)
    {f : X.End →ₐ[B.k] Y.End} (hf : Later f)
    (p : C →ₐ[B.k] D) (hp : ∀ i c, σ i (p c) = f (ρ i c)) :
    d.Realizes X ρ (g.comp f) (a.comp p) :=
  ⟨hd.placed hf h.placed, fun i c => (h.eval i (p c)).trans (congrArg g (hp i c))⟩

namespace Ready

variable (hd : d.Ready) (hx : X.Pos) (hρ : d.back.Paints X ρ)
include hd hx hρ

public lemma displays {u : (Op J X)ˣ} {p q} (hp : d.m.Lower u.val p)
    (hq : d.m.Lower (u⁻¹).val q)
    (hc : ∀ c, Commute u.val (d.cut X fun i => ρ i c)) :
    ∃ f a, d.Realizes X ρ f a ∧ d.m.sale (onOp f u.val) p ∧ d.m.sale (onOp f (u⁻¹).val) q := by
  let r := AlgHom.pi ρ
  let s := (d.cut X).comp r
  obtain ⟨f,hf,he,hp,hq⟩ := hd.market.display_pair (s := Set.range s) hx
    (by rintro _ ⟨c,rfl⟩; exact hd.cash (hρ c))
    (by rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩; exact (Commute.all ..).map _)
    (by rintro _ ⟨c,rfl⟩; exact hc c)
    (by rintro _ ⟨c,rfl⟩; exact (hc c).units_inv_left)
    ((Commute.refl u.val).units_inv_left) hp hq
  let e := AlgEquiv.ofInjective d.evals hd.inj
  let g := ((onOp f).comp r).codRestrict d.evals.range fun c =>
    hd.reflects hx hf _ (hρ c) (he (Set.mem_range_self c))
  refine ⟨f,e.symm.toAlgHom.comp g,⟨hf,fun i c => ?_⟩,hp,hq⟩
  exact congrArg (fun x => x.val i) (e.apply_symm_apply (g c))

public lemma realizes : ∃ f a, d.Realizes X ρ f a := by
  have h : d.m.Lower (1 : Op J X) 0 := hd.market.lower_cash (d.m.cash X).one_mem
  obtain ⟨f,a,h,_⟩ := hd.displays hx hρ (u := 1) h h (fun _ => Commute.one_left _)
  exact ⟨f,a,h⟩

end Ready
end OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk
