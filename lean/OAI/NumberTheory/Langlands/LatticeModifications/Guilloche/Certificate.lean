module

public import OAI.NumberTheory.Langlands.LatticeModifications.Guilloche.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Look
import OAI.NumberTheory.Langlands.LatticeModifications.Guilloche.Null

/-!
# E-Gear. Signed economics at a joint appointment

When a rank Year and a second Year share a tray and their plans on it
are literally related by a passive embedding, not only do both have the
agreed-upon economics, at viewer level these fractions specialize
exactly via the active leg.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Guilloche
open scoped Ac
open Supply Dust

open Couture

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
  {Ω : Store.{0}} {book : ChartBook Ω} {M : PackOn book B.N.op}
  (g : Foundry B S)
  {X Y : WireSys B.N} (e : X.Emb Y)
  (T : Tray) {m : (B.script S X).Plan} {n : (B.script S Y).Plan}

lemma passive_specializes
    (a b : Scale) (names : T.Names)
    (plan : ∀ w, w ⊆ T.sigils → e (m w) = n w)
    {A} (ha : A ⊆ T.kit.tokens) :
    (passive g (W := X) ⟨T,m,a⟩ A).Specializes e.op.spec
      (passive g ⟨T,n,b⟩ A) := by
  let r : (B.script S X).Record := ⟨T,m,a⟩
  let r' : (B.script S Y).Record := ⟨T,n,b⟩
  let c := T.cell A
  have fit : c.Fits T.badges := names.fits ha
  have null {ι : Type} [Fintype ι] (d : ι → Badges) (sub : ∀ i, d i ⊆ T.badges) :
      e.op.spec.sp (g.nulls X r c.G d) = g.nulls Y r' c.G d := by
    unfold Foundry.nulls
    rw [sp_bipro]
    refine Finset.inf_congr rfl fun i _ => ?_
    erw [e.op.spec.sp_cyl, Foundry.raw, e.op.spec.sp_cyl, e.op.spec_sp, e.op_apply,
        plan _ (Badges.withZoom_mono (sub i))]
  refine ⟨?_, null _ (fun _ => fit.sub)⟩
  change e.op (g.ink X r c) = g.ink Y r' c
  erw [Foundry.ink, Foundry.ink, e.op.app_pre]
  exact congrArg (Y.op.pre _) (null _ (fun i =>
    Finset.union_subset fit.sub (Finset.mem_powerset.mp (fit.grains i.mates.mem))))

variable [Reamp.{0}] (d : RankDress X.op M) (z : Look M Y)

private lemma leg {C} (p : X.op.pred C) :
    (z.leg d e.spec).sp (d.special.sp p) = z.special.sp (e.op.spec.sp p) :=
  (WireSys.Amplifier.liftSpec_base ..).trans (z.shine.path _)

variable {g}

/-- Joint appointment: Year receipts, and compatibility via active leg
for individual and for pair vouchers. -/
theorem certificate
    (h : Hallway M g) (k : h.Keyed (h.look d)) (l : h.Keyed z)
    (a b : Scale)
    (hr : (⟨T,m,a⟩ : (B.script S X).Record).Sound)
    (hs : (⟨T,n,b⟩ : (B.script S Y).Record).Sound)
    (plan : ∀ w, w ⊆ T.sigils → e (m w) = n w) :
    let x := h.look d
    let r : (B.script S X).Record := ⟨T,m,a⟩
    let s : (B.script S Y).Record := ⟨T,n,b⟩
    let f := z.leg d e.spec
    let U := slip g x.y x.v r
    let V := slip g z.y z.v s
    Receipt x.y x.v r h.shop ∧ Receipt z.y z.v s h.shop ∧
    (∀ A, A ⊆ T.kit.tokens → (U A).Specializes f (V A)) ∧
    (∀ A D, A ⊆ T.kit.tokens → D ⊆ T.kit.tokens →
      ((U A).pair (U D)).Specializes f ((V A).pair (V D))) := by
  intro x r s f U V
  have I := receipt x.v k.key hr
  have J := receipt z.v l.key hs
  have H (A) (ha : A ⊆ T.kit.tokens) : (U A).Specializes f (V A) :=
    let P := passive_specializes g e T a b hr.names plan ha
    ⟨(leg e d z _).trans (congrArg _ P.ink), (leg e d z _).trans (congrArg _ P.nil)⟩
  exact ⟨I,J,H, fun A D ha hd =>
    (H A ha).pair (H D hd) (I.balanced ha hd) (J.balanced ha hd)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Guilloche
