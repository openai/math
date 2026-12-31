module

public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry.Shop.Official
public import OAI.NumberTheory.Langlands.LatticeModifications.Backdrop.Opals.Opal
public import OAI.NumberTheory.Langlands.LatticeModifications.Costume.Treasury
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Incidence
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Race

/-!
# Awarding opals
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac
open Supply PIT Filter

abbrev Supply.Tray.currencyWord (D : Tray) (A : Tokens) : Sigils :=
  (D.base A).withZoom D.badgeZoom

lemma Supply.Tray.currencyWord_eq {D D' : Tray} {A : Tokens}
    (n : D'.Names) (s : D ⊆ D') (h : A ⊆ D.kit.tokens) :
    D.currencyWord A = D'.currencyWord A := by
  have m : D.Names := Set.InjOn.mono s n
  unfold currencyWord
  rw [← base_eq n s h]
  apply Badges.withZoom_congr
  intro b hb
  -- as zoom_eq in Lander/Memo
  obtain ⟨t,ht,e⟩ := (of_badge (m.base_sub h hb)).1
  unfold badgeZoom zoom
  rw [← e, m.lookup ht, n.lookup (s ht)]

namespace Backdrop.Opals

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {W : WireSys B.N}
variable (o : B.Opals S W)

def peg (g : Foundry B S) (x : Tailor W) (c : ℚ) (w : Sigils) :
    Mor (x.wire (g.coin w)) (x.wire (g.coin w)) :=
  if c = 0 then aid _ else g.pinboard.peg x w (o.gem c w)

variable {g : Foundry B S}

@[instance_reducible]
def treasury (s : g.Shop) (x : Tailor W) : (x.actor s).Treasury where
  soak D c A := o.peg g x c (D.currencyWord A)

lemma sound (s : g.Shop) (x : Tailor W) : (o.treasury s x).Sound where
  free T A := by rfl
  guard n e A h _ c := by
    change ArrowEq (o.peg g x c _) (o.peg g x c _)
    rw [Tray.currencyWord_eq n e h]
    exact .rfl

lemma annual_mass {s : g.Shop} {x : Tailor W} (a : (x.actor s).Staffed) :
    W.op.mass = g.rank := by
  obtain ⟨v⟩ := x.a.nonempty
  funext X
  have h := (x.special v).rk_sp (⊤ : W.op.pred X)
  rw [(x.special v).sp_top] at h
  exact h.symm.trans (((x.port v).mass_eq X).trans
    ((x.a.rank v (x.wire X)).trans (a.rank X)))

variable {s : g.Shop} {x : Tailor W} (k : s.Official)
  (d : x.Conductive) (a : (x.actor s).Staffed)
include k d a

lemma fits (c w) : g.pinboard.Fits x w (o.gem c w) :=
  k.pinboard x d (annual_mass a) _ _ (by rintro rfl; exact .inl (o.gem_empty c))

lemma peg_eq (c w) : o.peg g x c w = g.pinboard.peg x w (o.gem c w) := by
  unfold peg
  split
  next n =>
    subst c
    have fit := o.fits k d a 0 w
    apply x.a.joint
    intro v
    have t := fit.range v
    have ht : g.dye w (o.gem 0 w) = ⊤ := congrArg (g.dye w) (o.gem_zero w) |>.trans
      (W.op.ten.cyl_top _)
    erw [ht,(x.special v).sp_top] at t
    apply (Mor.epic_iff_range.mpr (show ((x.a.eye v).eval.map
      (g.pinboard.peg x w (o.gem 0 w))).range = ⊤ from t)).cancel.mp
    rw [AF.map_aid,Mor.seq_aid,← AF.map_seq,fit.idem]
  next => rfl

lemma peg_idem (c w) : o.peg g x c w ≫ₐ o.peg g x c w = o.peg g x c w := by
  rw [o.peg_eq k d a]
  exact (o.fits k d a c w).idem

lemma peg_range (c w v) :
    (x.port v).tag (((x.a.eye v).eval.map (o.peg g x c w)).range)
      = (x.special v).sp (g.dye w (o.gem c w)) := by
  rw [o.peg_eq k d a]
  exact (o.fits k d a c w).range _

lemma peg_ker (c w) : ∃ X, ∃ f : Mor X (g.coin w), (g.pinboard.flag w).mem f ∧
    ∀ v, ((x.a.eye v).eval.map (o.peg g x c w)).ker =
      ((x.a.eye v).eval.map (x.wire.map f)).range := by
  rw [o.peg_eq k d a]
  exact (o.fits k d a c w).ker

end Backdrop.Opals
end OAI.NumberTheory.Langlands.LatticeModifications
