module

public import OAI.NumberTheory.Transcendence.Deep.Artin.BET
public import OAI.NumberTheory.Transcendence.Deep.Et.Along
public import OAI.NumberTheory.Transcendence.Geo.Betti.ZigOps
public import OAI.NumberTheory.Transcendence.Geo.Along.Betti

/-!
# Functoriality of EB

Most results given just `ZigComparison` (quasi-isomorphisms in
singular–sheaf comparison). Preservation of the unit also uses
`EtaleAnFacts`.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Function

attribute [local implicit_reducible] SFT.forget SFT.baseChangeFunctor

namespace OAI.NumberTheory.Transcendence
attribute [local irreducible] CxSh.god CxSh.Arrow.rg CxSh.Hom.rg CxSh.sectionCx
  Cell.coh Cell.cohNat Cx.Hom.H

variable {S T : Scheme.{0}} {u : S ⟶ T} {s : S.pt ℂ} {t : T.pt ℂ}
    {A B : Type} [AddCommGroup A] [AddCommGroup B] {i : ℤ}

namespace Arch

open Opposite

variable [ZigComparison]

lemma EB_eq (X : SFT S) (x y) :
    EB X.π s A i x = y ↔
      Betti.ClassZig y ((relCompare X.π s A).H i x) :=
  (by rw [EB_apply, Betti.shBet, bridgeOver_eq (ZigComparison.zig X s A i)]; exact eq_comm)

lemma zig_EB (X : SFT S) (s : S.pt ℂ) (x) :
    Betti.ClassZig (EB X.π s A i x) ((relCompare X.π s A).H i x) :=
  (EB_eq X ..).mp rfl

lemma EB_square (X : SFT S) (Y : SFT T)
    (g : X.X ⟶ Y.X) (c : C(X.pt s, Y.pt t))
    (h : ∀ x, g.pt x.val = (c x).val) (x) :
    EB X.π s A i ((Et.pull A g).H i x) =
      (Betti.pull A c).H i (EB Y.π t A i x) := by
  rw [EB_eq X, Cx.Hom.H_square (relCompare_pull X.π Y.π s t A g c h)]
  exact (zig_EB Y t x).pull c

lemma EB_pull {X Y : SFT S} (f : X ⟶ Y) (s : S.pt ℂ) (x) :
    EB X.π s A i ((Et.pull A f.hom).H i x) =
      (Betti.pull A (f.an s)).H i (EB Y.π s A i x) :=
  EB_square X Y f.hom (f.an s) (fun _ => rfl) x

lemma EB_post (X : SFT S) (s : S.pt ℂ) (a : A →+ B) (x) :
    EB X.π s B i ((Et.post X.X a).H i x) =
      (Betti.post _ a).H i (EB X.π s A i x) := by
  rw [EB_eq X, Cx.Hom.H_square (relCompare_post _ _ a)]
  exact (zig_EB X s x).post a

lemma EB_constClass [EtaleAnFacts] (X : SFT S) (s : S.pt ℂ) (a : A) :
    EB X.π s A 0 (Et.constClass _ a) = Betti.constClass _ a := by
  rw [EB_eq X, Et.constClass_def, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, relCompare_unit]
  exact Betti.classZig_const a

lemma bijective_EB [ArtinComparison] {k : Type} [Field k] [IsAlgClosed k]
    (X : SchFT k) (s : (Sp k).pt ℂ) (n : ℕ) [NeZero n] (i : ℤ) :
    Bijective (EB X.π s (ZMod n) i) := by
  refine (show ⇑(EB X.π s (ZMod n) i) = _ from funext (EB_apply _ _ _ _)) ▸ ?_
  suffices h : Bijective (Betti.shBet (ZMod n) (X.π.An s) i) from
    h.comp (ArtinComparison.qiso X s n i)
  rw [Betti.shBet, bridgeOver, dite_eq_left (ZigComparison.zig X s (ZMod n) i)]
  exact (AddEquiv.ofBijective _ (ZigComparison.zig X s (ZMod n) i)).symm.bijective.comp
    (ZigComparison.zag X s (ZMod n) i)

end Arch

namespace Cell

open Opposite

section Along

open Functor SFT
open Cx (NatX)

variable {X : Cell (SFT S)} {Y : Cell (SFT T)}
    {F : SFT S ⥤ TopCat.{0}} {G : SFT T ⥤ TopCat.{0}}

/-- Applying the along-pull to a presheaf on topological spaces. -/
abbrev Along.spacePull (f : Along X Y u) (τ : baseChangeFunctor u ⋙ F ⟶ G)
    (P : TopCat.{0}ᵒᵖ ⥤ Cx) :
    Y.coh (G.op ⋙ P) ⟶ₖ X.coh (F.op ⋙ P) :=
  f.pull (.ofNatTrans (whiskerRight (NatTrans.op τ) P))

lemma Along.spacePull_nat (f : Along X Y u) (τ : baseChangeFunctor u ⋙ F ⟶ G)
    {P : TopCat.{0}ᵒᵖ ⥤ Cx} {Q : TopCat.{0}ᵒᵖ ⥤ Cx} (a : NatX P Q) :
    (f.spacePull τ Q).comp (Y.cohNat (a.whisker G.op)) =
      (X.cohNat (a.whisker F.op)).comp (f.spacePull τ P) := by
  symm
  unfold spacePull
  apply Along.pull_square
  exact fun j => (a.naturality ((τ.app j).op)).symm

lemma Zig.along {x : Y.HS G A i} {y : Y.HSh G A i} (h : Zig x y)
    (f : Along X Y u) (τ : baseChangeFunctor u ⋙ F ⟶ G) :
    Zig (F := F) ((f.spacePull τ (Betti.cochains A)).H i x)
      ((f.spacePull τ (Betti.sheafTheory A)).H i y) :=
  h.maps ((f.spacePull τ (Betti.middle A)).H i)
    (Cx.Hom.H_square (f.spacePull_nat τ (Betti.toMiddle A)) i x)
    (Cx.Hom.H_square (f.spacePull_nat τ (Betti.constToMiddle A)) i y)

variable (A)

lemma Along.cmp_pullCet (f : Along X Y u) (h : u.pt s = t) :
    (X.cohNat (Arch.cmp s A)).comp (f.pullCet A) =
      (f.spacePull (anBC u h) (Betti.sheafTheory A)).comp (Y.cohNat (Arch.cmp t A)) := by
  unfold pullCet spacePull
  apply pull_square
  exact fun j => Arch.relCompare_pull _ _ s t A (j.cart u).hom ((anBC u h).app j).hom
    (fun _ => rfl)

end Along

variable [ZigComparison] (X : Cell (SFT S))

lemma EB_eq (x : X.Het A i) (y : X.HB s A i) :
    X.EB s A i x = y ↔ Zig y ((X.cohNat (Arch.cmp s A)).H i x) := by
  rw [EB_apply]
  exact (ZigComparison.zigs X s A i).shBet_eq _ y

variable (s)

lemma zig_EB (x : X.Het A i) :
    Zig (X.EB s A i x) ((X.cohNat (Arch.cmp s A)).H i x) :=
  (X.EB_eq x _).mp rfl

lemma EB_post (i : ℤ) (a : A →+ B) (x) :
    X.EB s B i (X.postEX (SFT.forget S) i a x) =
      X.postS (SFT.anFunctor s) i a (X.EB s A i x) := by
  have h := (X.zig_EB s (i := i) x).post a
  rw [Sites.Map.contra_id_eq] at h
  rw [EB_eq, postEX, X.cohNat_H_square (Arch.cmp_post s a)]
  exact h

variable {X s}

lemma Along.EB_pullCet {Y : Cell (SFT T)} (f : Along X Y u)
    (i : ℤ) (h : u.pt s = t) (x) :
    X.EB s A i ((f.pullCet A).H i x) =
      (f.spacePull (SFT.anBC u h) (Betti.cochains A)).H i (Y.EB t A i x) := by
  rw [EB_eq, Cx.Hom.H_square (f.cmp_pullCet A h)]
  exact (Y.zig_EB t x).along f (SFT.anBC u h)

variable (R : Type) [Ring R]

lemma Along.EB_pullHet {Y : Cell (SFT T)} (f : Along X Y u) (R : Type) [Ring R]
    (i : ℤ) (h : u.pt s = t) (x) :
    X.EB s R i (f.pullHet R i x) =
      f.pullB R i h (Y.EB t R i x) :=
  f.EB_pullCet i h x

variable (s)

lemma EB_pullEX {Y : Cell (SFT S)} (i : ℤ) (f : X ⟶ Y) (x) :
    X.EB s R i (pullEX (SFT.forget S) R i f x) =
      pullB s R i f (Y.EB s R i x) := by
  rw [EB_eq, pullEX_apply, Cx.Hom.H_square (cohNat_naturality _ f).symm]
  exact (Y.zig_EB s x).pull f

lemma EB_singleEX (i : ℤ) (V : SFT S) (x) :
    Arch.EB V.π s R i (singleEX (SFT.forget S) R i V x) =
      singleB s R i V ((single V).EB s R i x) := by
  rw [Arch.EB_eq V]
  have h := (zig_single_iff V ..).mp ((single V).zig_EB s x)
  erw [Cx.Hom.H_square (cohSingleIso_nat _ (Arch.cmp s R) V)] at h
  exact h

lemma EB_shiftEX (X : Cell (SFT S)) (s : S.pt ℂ) (R : Type) [Ring R]
    {d j : ℤ} (e : d + j = i) (x) :
    X.EB s R j (X.shiftEX (SFT.forget S) R e x) =
      X.shiftB s R e ((X.shift d).EB s R i x) := by
  rw [EB_eq, shiftEX_apply, ← HShift_nat]
  exact (zig_shift_iff (SFT.anFunctor s) R e ..).mp ((X.shift d).zig_EB s x)

lemma EB_δEX {Y : Cell (SFT S)} (f : X ⟶ Y) {j : ℤ} (e : i+1=j) (x) :
    (cone f).EB s R j (δEX (SFT.forget S) R f e x) =
      δB s R f e (X.EB s R i x) := by
  rw [EB_eq, δEX_apply, ← AddMonoidHom.comp_apply,
    ← (coneLES_nat _ f (Arch.cmp s R)).comm_δ e]
  exact (X.zig_EB s x).delta f e

variable [ArtinComparison] {k : Type} [Field k] [IsAlgClosed k]

lemma bijective_EB (X : Cell (SchFT k)) (s : (Sp k).pt ℂ) (n : ℕ) [NeZero n] (i : ℤ) :
    Bijective (X.EB s (ZMod n) i) := by
  rw [funext (X.EB_apply s (ZMod n) i)]
  exact (ZigComparison.zigs X s (ZMod n) i).bijective_shBet.comp
    (X.qiso_cohNat (f := Arch.cmp s (ZMod n))
      (fun j => ArtinComparison.qiso (X.X j) s n) i)

end Cell
end OAI.NumberTheory.Transcendence
