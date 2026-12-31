module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Turn
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Event
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Desk
import Mathlib.Tactic.Linarith

/-!
# Commands acting from a controller position
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

/-- A natural lattice action at an embedding of the controller palette,
with tunable precision n. -/
structure Command (P : Palette) where
  act {Q : Palette} (n : ℕ) (e : P.Emb Q) : Turn Q.Single
  natural {Q R : Palette} (n) (e : P.Emb Q) (f : Q.Emb R) (x) :
    act n (f.comp e) (f x) = f (act n e x)
  central {Q : Palette} (n) (e : P.Emb Q)
    (z : Event Q.Single) (hz : ∀ x, z.Splits x) : act n e z.yes = z.yes

namespace Command
variable {P : Palette} (g h : Command P)

protected def id : Command P where
  act _ _ := .id
  natural _ _ _ _ := rfl
  central _ _ _ _ := rfl

def trans : Command P where
  act n e := (g.act n e).trans (h.act n e)
  natural n e f x := by simp only [Turn.trans_apply,natural]
  central n e z hz := by simp only [Turn.trans_apply,central _ _ _ z hz]

def symm : Command P where
  act n e := (g.act n e).symm
  natural n e f x := by
    apply (g.act n (f.comp e)).iso.injective
    simp only [Turn.iso_apply, Turn.apply_symm, natural]
  central n e z hz := by rw [← g.central n e z hz,Turn.symm_apply,g.central _ _ z hz]

def run (n : ℕ) : Turn P.Single := g.act n (.id _)

lemma run_as {Q : Palette} (n) (e : P.Emb Q) (x) :
    g.act n e (e x) = e (g.run n x) := g.natural n (.id _) e x

end Command

variable {t : Terrain}

/-- Allowed pitch displacements in a bout. -/
abbrev Zone (t : Terrain) := t.good → ℤ → Prop

/-- Test a command at a pair of positions with central sector. -/
structure Bout (d : Desk t) (A : Zone t) where
  p : Palette
  ctrl : d.F.Emb p
  tgt : d.S.Emb p
  hor (x : d.H.Single) : tgt (d.hs x) = ctrl (d.hf x)
  z : Event p.Single
  central (x) : z.Splits x
  rule {u v : d.S.Single} {x : d.F.Single} (compl : IsCompl u v)
      (jump : ∀ p i, A p i → d.Switch p i u v x) :
    let y := ctrl x ⊓ z.yes
    y ⊓ tgt u ⊔ y ⊓ tgt v = y

variable {d : Desk t} {A : Zone t} (b : Bout d A)

def Bout.zone (x : d.S.Single) := b.tgt x ⊓ b.z.yes

lemma Bout.sup (x y) : b.zone (x ⊔ y) = b.zone x ⊔ b.zone y := by
  unfold Bout.zone
  rw [b.tgt.app_sup]
  exact (b.central _).distrib (b.central _)

lemma Bout.inf (x y) : b.zone (x ⊓ y) = b.zone x ⊓ b.zone y := by
  unfold Bout.zone
  rw [b.tgt.app_inf,inf_inf_inf_comm,inf_idem]

open Filter

/-- Carries a target reading x to y up to error tending uniformly to zero. -/
def Sways (g : Command d.F) (A : Zone t) (x y : d.S.Single) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ b : Bout d A,
    rdist (g.act n b.ctrl (b.zone x)) (b.zone y) ≤ ε

namespace Sways
variable {g h : Command d.F} {x y w v : d.S.Single}

lemma exact_eq (e : ∀ n (b : Bout d A), g.act n b.ctrl (b.zone x) = b.zone y) :
    Sways g A x y :=
  fun _ he => Eventually.of_forall fun n b => by rw [e,rdist_self]; exact he.le

lemma id : Sways .id A x x := exact_eq (fun _ _ => rfl)

lemma trans (a : Sways g A x y) (c : Sways h A y w) : Sways (g.trans h) A x w := by
  intro ε he
  filter_upwards [a _ (half_pos he),c _ (half_pos he)] with n ha hc b
  change rdist (h.act n b.ctrl _) _ ≤ _
  apply (rdist_triangle _ (h.act n b.ctrl (b.zone y)) _).trans
  rw [Turn.rdist_eq]
  exact (add_le_add (ha b) (hc b)).trans (add_halves ε).le

lemma symm (a : Sways g A x y) : Sways g.symm A y x := by
  intro ε he
  filter_upwards [a ε he] with n ha b
  change rdist ((g.act n b.ctrl).symm _) _ ≤ _
  rw [← (g.act n b.ctrl).rdist_eq,Turn.apply_symm,rdist_comm]
  exact ha b

lemma top : Sways (d:=d) g A ⊤ ⊤ := exact_eq fun n b => by
  rw [Bout.zone,b.tgt.app_top,top_inf_eq,g.central n _ _ b.central]

lemma bot : Sways (d:=d) g A ⊥ ⊥ := exact_eq fun n b => by
  rw [Bout.zone,b.tgt.app_bot,bot_inf_eq,map_bot (g.act n b.ctrl)]

lemma inf (a : Sways g A x y) (c : Sways g A w v) : Sways g A (x ⊓ w) (y ⊓ v) := by
  intro ε he
  filter_upwards [a _ (half_pos he),c _ (half_pos he)] with n ha hc b
  rw [b.inf,b.inf,map_inf (g.act n b.ctrl)]
  refine (le_add_of_nonneg_left (rdist_nonneg ..)).trans ((rdist_sup_add_rdist_inf ..).trans ?_)
  exact (add_le_add (ha b) (hc b)).trans (add_halves ε).le

lemma sup (a : Sways g A x y) (c : Sways g A w v) : Sways g A (x ⊔ w) (y ⊔ v) := by
  intro ε he
  filter_upwards [a _ (half_pos he),c _ (half_pos he)] with n ha hc b
  rw [b.sup,b.sup,map_sup (g.act n b.ctrl)]
  refine (le_add_of_nonneg_right (rdist_nonneg ..)).trans ((rdist_sup_add_rdist_inf ..).trans ?_)
  exact (add_le_add (ha b) (hc b)).trans (add_halves ε).le

end Sways

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
