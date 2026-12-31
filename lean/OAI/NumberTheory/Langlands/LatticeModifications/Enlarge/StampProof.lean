module

public import OAI.NumberTheory.Langlands.LatticeModifications.Look
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Stamp
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.DG.LayerSb

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge

open _root_.CategoryTheory DG
open scoped Ac

/-!
Stamps preserve validity. We compare complex acyclicity
through the change of coefficients by comparing blocks.
-/

namespace Stamp

variable {H K : Heart} {F : AF H.C K.C}

private theorem ink_add : (inkFunctor F).Additive :=
  ⟨F.map_add _ _⟩

attribute [local instance] ink_add

open cpx

private theorem survives (s : F.Exact)
    (A : (cpx H.C).Obj) (n) (h : Eff A n) :
    Eff ((map (inkFunctor F)).obj A) n := by
  let B := (map (inkFunctor F)).obj A
  let i (k) : {j // A.shift j = k} → A.idx := Subtype.val
  have a (k) : Enumerates A k (i k) :=
    ⟨Subtype.val_injective, Subtype.property, fun j h => ⟨⟨j,h⟩, rfl⟩⟩
  have b (k) : Enumerates B k (i k) :=
    ⟨Subtype.val_injective, fun j => j.2, fun j h => ⟨⟨j,h⟩, rfl⟩⟩
  have t := ExactA.iff_range.mpr ((eff_iff_block (a _) (a _) (a _)).mp h)
  apply (eff_iff_block (b _) (b _) (b _)).mpr
  apply ExactA.iff_range.mp
  let e k := F.biproIso (fun j => A.cell (i k j))
  exact (s.map_exact t).of_iso (e _) (e _) (e _)
    (F.biproIso_matrix _) (F.biproIso_matrix _)

variable {ι : Type} {S : Test ι} {p q : S.Packet → Prop}
    {x : S.Packet → H.C} {y : S.Packet → K.C}
    {u : ∀ {a b}, (a ⟶ b) → (x a ⟶ x b)}
    {v : ∀ {a b}, (a ⟶ b) → (y a ⟶ y b)}

private theorem prints (s : F.Exact) (j : S.Print p x u)
    (l : ∀ a, q a → p a)
    (e : ∀ a, q a → ((inkFunctor F).obj (x a) ≅ y a))
    (w : ∀ {a b} (f : a ⟶ b) (ha : q a) (hb : q b),
      (inkFunctor F).map (u f) ≫ (e b hb).hom = (e a ha).hom ≫ v f) :
    S.Print q y v := by
  have k : S.Ink q y v := by
    constructor
    · intro a ha
      rw [← cancel_epi (e a ha).hom, ← w _ ha ha, j.id (l _ ha), (inkFunctor F).map_id,
        Category.comp_id, Category.id_comp]
    · intro a b c f g ha hb hc
      rw [← cancel_epi (e a ha).hom, ← w _ ha hc, j.comp _ _ (l _ ha) (l _ hb) (l _ hc),
        Functor.map_comp, Category.assoc, w _ hb hc, ← Category.assoc, w _ ha hb, Category.assoc]
    · intro a b f g ha hb
      rw [← cancel_epi (e a ha).hom, ← w _ ha hb, j.add _ _ (l _ ha) (l _ hb),
        Functor.map_add, Preadditive.add_comp, w _ ha hb, w _ ha hb, Preadditive.comp_add]
  refine ⟨k, fun Z hz h n => ?_⟩
  apply (survives s _ n (j.valid Z hz (fun a => l _ (h a)) n)).of_iso
  exact permIso _ _ (Equiv.refl Z.idx) (fun _ => rfl) (fun a => e _ (h a))
    (fun a b => (w (Z.d a b) (h a) (h b)).symm)

variable {U : Studio ι} {d : Stamp U} {r : ℝ} {L : Lab ι} {b : ℕ}

theorem valid (g : d.Good r) (v : U.Valid L b) : d.studio.Valid L b where
  rich := v.rich
  print a := by
    obtain ⟨i,rfl⟩ := g.cover a
    obtain ⟨e⟩ := g.agrees
    exact prints g.exact (v.print i) (fun _ => e.live) (e.iso i) (e.test i)
  tail a := by
    obtain ⟨i,rfl⟩ := g.cover a
    obtain ⟨x,l⟩ := v.tail i
    exact ⟨x,fun t p => g.live (l t p)⟩
  natural := g.natural
  inside := v.inside
  plank := by
    obtain ⟨_, f, _, _, p, c, h⟩ := v.plank
    refine ⟨_, f, _, _, p, c, fun a => ?_⟩
    obtain ⟨i,rfl⟩ := g.cover a
    exact (h i).mono (fun _ => g.live)

/-- Contravariance becomes covariance on unchanged live domains. -/
private def flipVia {G : Graph} {X T A : Type} [Category.{0} X] [Category.{0} T] [Category.{0} A]
    {R R' : Roll G T A} (e : R.Match R') (l : ∀ {i t}, R.live i t → R'.live i t)
    (f : X ⥤ T) :
    (R'.via f).Match (R.via f) where
  live h := l h
  iso _ _ h := (e.iso _ _ (l h)).symm
  test i _ _ k h h' := by
    simp only [Roll.via, Iso.symm_hom]
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact (e.test i (f.map k) (l h) (l h')).symm
  edge z t h h' := by
    simp only [Roll.via, Iso.symm_hom]
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact (e.edge z (f.obj t) (l h) (l h')).symm

open Probe

/-- Detection in enlarged coefficients, using the old plank and the beam
of the new Studio. -/
theorem shows [MintLaw] [PrismLaw] [PricingAPI] [ComparisonAPI] [SealLaw]
    (g : d.Good r) (w : U.Works L) (k : U.Plank L)
    (w' : d.studio.Works L) (m) :
    d.At L m r := by
  obtain ⟨e⟩ := g.agrees
  obtain ⟨_, _, _, _, p, c, h⟩ := k
  let M := d.heart.mint
  let Y : Mint U.heart := ⟨M.metal, d.ink.seq M.lift⟩
  have n : M.Good 1 := d.heart.master.toGood
  have y : Y.Good (r * 1) := by
    rw [mul_one]
    exact ⟨n.metal, g.exact.seq n.exact, g.pos,
      fun x => (n.mass (d.ink x)).trans ((one_mul _).trans (g.mass x))⟩
  exact w.transfer m p c h (fun _ z => w'.ready.complete m z) y
    (((w'.beam m p).pre d.inc).restrict ((flipVia e g.live p.f).post M.up))

end Stamp

theorem stampLaw [CanvasLaw] : StampLaw where
  enlarge g v :=
    let v' := Stamp.valid g v
    ⟨v', Stamp.shows g v.works v.plank v'.works⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge
