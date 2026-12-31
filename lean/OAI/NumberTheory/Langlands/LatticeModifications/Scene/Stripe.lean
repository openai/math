module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Checkout
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Passport
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.QuotesUtil

/-!
# Tender naturality along invertible zig-zags
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene

open CategoryTheory DG Lab
variable {ι κ : Type} {L : Lab ι} {M : Lab κ}

structure Stripe (L : Lab ι) (M : Lab κ) where
  scene : Scene L
  v : Venue M
  cast : scene.seed.Rep v.C.Obj

namespace Stripe
variable {a b d : Stripe L M} {c : Seal.Mode} {p : Route ι κ}

abbrev box (a : Stripe L M) (c : Seal.Mode) := a.scene.sec c
abbrev rebate (a : Stripe L M) (c : Seal.Mode) (p : Route ι κ) :=
  a.scene.tender c a.v p a.cast

structure Ready (a : Stripe L M) (c : Seal.Mode) (p : Route ι κ) : Prop where
  source : a.scene.Ready
  staffed : (a.box c).Staffed
  license : a.v.License L p
  sold : a.scene.Sold c a.v p a.cast

structure Move (a b : Stripe L M) (c : Seal.Mode) (p : Route ι κ) (r s : ℝ)
    (f : (a.box c).C ⟶ (b.box c).C) (F : a.v.C ⟶ b.v.C) : Prop where
  src : a.Ready c p
  tgt : b.Ready c p
  in_pass : (a.box c).Passport (b.box c) (.id _) r f
  out_pass : a.v.Passport b.v (.id _) s F
  rebate_eq {y} : b.v.Through (p L.base) y →
    f.collect r (b.rebate c p y) = a.rebate c p (F.collect s y)

variable [BookLaw]

omit [BookLaw] in
lemma Ready.base (h : a.Ready c p) : p L.base ∈ M.ctube :=
  h.license.safe.maps_closed (L.tube_subset_ctube L.base_mem)

lemma Ready.charge (h : a.Ready c p) {y} (hy : a.v.Through (p L.base) y) :
    IsCharge (C := (a.box c).C.triCat) (a.rebate c p y) :=
  (h.sold.tender y).isCharge h.license hy

namespace Move

variable {f : (a.box c).C ⟶ (b.box c).C} {F : a.v.C ⟶ b.v.C} {r s : ℝ}

lemma comp (m : a.Move b c p r s f F) {g G t u} (n : b.Move d c p t u g G) :
    a.Move d c p (r*t) (s*u) (f ≫ g) (F ≫ G) where
  src := m.src
  tgt := n.tgt
  in_pass := m.in_pass.comp n.in_pass
  out_pass := m.out_pass.comp n.out_pass
  rebate_eq hy := by
    rw [(n.tgt.charge hy).collect_comp, hy.isCharge.collect_comp,
      n.rebate_eq hy, m.rebate_eq (hy.collect_quotes (n.out_pass.quotes n.src.base))]

lemma backward (m : a.Move b c p r s f F) [IsIso f] [IsIso F] :
    b.Move a c p r⁻¹ s⁻¹ (inv f) (inv F) where
  src := m.tgt
  tgt := m.src
  in_pass := m.in_pass.inv
  out_pass := m.out_pass.inv
  rebate_eq hy := by
    have h := hy.collect_quotes (m.out_pass.inv.quotes m.tgt.base)
    have e := m.rebate_eq h
    rw [hy.isCharge.collect_inv F m.out_pass.pos.ne'] at e
    rw [← e, (m.tgt.charge h).inv_collect f m.in_pass.pos.ne']

lemma checked [Price.InitialAPI] [SealLaw]
    (src : a.Ready c p) (tgt : b.Ready c p)
    (inside : (a.box c).Passport (b.box c) (.id _) r f)
    (outside : a.v.Passport b.v (.id _) s F)
    (check : a.scene.CheckAcross c a.cast b.scene c b.cast f F) :
    a.Move b c p r s f F where
  src := src
  tgt := tgt
  in_pass := inside
  out_pass := outside
  rebate_eq hy :=
    check.collect src.source src.license tgt.license
      (fun _ hz => (inside.open_quotes hz).shows src.staffed.bench tgt.staffed.bench hz hz)
      (fun _ hz => outside.quotes (src.license.safe.maps_closed hz)) hy
      (src.sold.tender _) (tgt.sold.tender _)

end Move
end Stripe
end OAI.NumberTheory.Langlands.LatticeModifications.Scene
