module

public import OAI.NumberTheory.Langlands.LatticeModifications.Legation.Parity
public import OAI.NumberTheory.Langlands.LatticeModifications.Galaxy.Disc
public import OAI.NumberTheory.Langlands.LatticeModifications.Reactor.Reception
import OAI.NumberTheory.Langlands.WireSys.RankHom
import OAI.NumberTheory.Langlands.OfCategoryIndependent

/-!
# Twirl displacement from one accessible occurrence

Amplification-tolerant: even if the signal is read
in an interval that need not itself be defined horizontally.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Reactor

open scoped Ac
open IndepPair

section

variable {L M N : Type}
    [Lattice L] [BoundedOrder L] [Ranked L]
    [Lattice M] [BoundedOrder M] [Ranked M]
    [Lattice N] [BoundedOrder N] [Ranked N]
    (P : IndepPair L M N) {a b : M}

private lemma stripe (h : a ≤ b) (p : L) :
    rk (P.right a ⊔ P.rect p b) =
      rk (P.right a) + rk p * (rk b - rk a) := by
  rw [eq_sub_iff_add_eq.mpr (rk_sup_add_rk_inf _ _), ← top_rect, rect_inf_rect,
    top_inf_eq, inf_eq_left.mpr h, rk_rect, rk_rect, rk_rect]
  ring

private lemma strip (h : a ≤ b) (p x : L) :
    rk ((P.right a ⊔ P.rect p b) ⊓ P.left x) =
      rk x * rk a + rk (p ⊓ x) * (rk b - rk a) := by
  have e : (P.right a ⊔ P.rect p b) ⊓ P.left x ≤ P.right b :=
    inf_le_left.trans (sup_le (OrderHomClass.monotone _ h) inf_le_right)
  rw [← inf_eq_left.mpr e, inf_assoc, ← rect]
  rw [eq_sub_iff_add_eq'.mpr (rk_sup_add_rk_inf _ _), sup_assoc, ← sup_rect,
    stripe P h, stripe P h, rk_rect,
    eq_sub_iff_add_eq.mpr (rk_sup_add_rk_inf p x)]
  ring

end

private lemma changeBound {L : Type} [Lattice L] [Ranked L] (s t x y : L) :
    (rk (s ⊓ x) - rk (s ⊓ y)) - (rk (t ⊓ x) - rk (t ⊓ y)) ≤ rdist s t := by
  have a := gap_triangle x s t
  have b := gap_triangle y t s
  rw [gap, gap] at a b
  rw [inf_comm s x, inf_comm t x, inf_comm s y, inf_comm t y, rdist]
  linarith


section

variable {C : Ac.{0}} [Tensor C] {M E R : WireSys C} [R.Independent] {X : C}

private lemma displacement {r : M.Emb R} {p u v : R.pred X}
    (hp : Reached r p) (close : rdist u p ≤ 1 / 100 * rk u) (eq : rk u = rk v)
    (fixes : ∀ D, ∀ c : M.pred (X ⊗ₒ D),
      rk (r c ⊓ R.ten.cyl D u) = rk (r c ⊓ R.ten.cyl D v)) :
    rdist v u ≤ 1 / 20 * rk u := by
  obtain ⟨D, a, b, hab, h, c, hc⟩ := hp
  have bound := (changeBound _ _ (R.ten.cyl D u) (R.ten.cyl D v)).trans
    ((rdist_comm ..).le.trans hc)
  have s (t) :
      rk ((R.ten.lcyl X a ⊔ R.ten.rect p b) ⊓ R.ten.cyl D t) =
        rk t * rk a + rk (p ⊓ t) * (rk b - rk a) :=
    strip (R.pair X D) hab p t
  rw [s, s, fixes, sub_self, sub_zero, eq, add_sub_add_left_eq_sub, ← sub_mul] at bound
  have b := le_of_mul_le_mul_right bound (sub_pos.mpr h)
  have d := changeBound u p u v
  rw [inf_idem] at d
  have e := (abs_le.mp (abs_rk_sub_le_rdist u p)).1
  rw [rdist, gap, gap, inf_comm v]
  linarith [R.rk_nonneg u]

private lemma twirl {G : Galaxy M E} {r : E.Emb R} {p : R.pred X} {u : E.pred X}
    (hp : Reached (r.comp G.inc) p) (close : rdist (r u) p ≤ 1 / 100 * rk (r u)) (g) :
    rdist (G.twirl g u) u ≤ 1 / 20 * rk u := by
  rw [rdist, ← r.gap_app, ← r.gap_app u _, ← r.rk_app]
  refine displacement hp close (by simp) ?_
  intro D c
  simp only [WireSys.Emb.comp_app, ← r.app_cyl, ← r.app_inf, r.rk_app]
  rw [← (G.twirl g).rk_app, (G.twirl g).app_inf, (G.twirl g).app_cyl, G.stable_app]

end

open Supply Legation Tender Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {B : Backdrop} [GenericKit.{0}] [VelocityKit.{0}] {M E : WireSys B.N}
  {G : Galaxy M E} {x : Row S E} {f : Face}

/-- Produce probing winners in E, displaced by little relative to their rank.
The smaller row hypothesis is on the very same terrain and the compatible specialization. -/
public theorem Sample.displacements
    (h : Sample (W := M) {x with turn := x.turn.comp G.inc} f)
    (back : x.Backs f) (hy : Hydra (fun _ : Unit => x) f) :
    ∃ (I : Type) (U : UFrame I), ∃ A z, Rate U f A z ∧
      ∃ u, x.Wins U A z u ∧
        ∃ᶠ i in U.f, ∀ g, rdist (G.twirl g (u i)) (u i) ≤ 1 / 20 * rk (u i) := by
  obtain ⟨I, U, A, z, rate, p, hp, hr⟩ := h
  obtain ⟨u, hu⟩ := hy U A z rate
  refine ⟨I, U, A, z, rate, u, hu (), ?_⟩
  let act : Row S x.o.sys := {x with turn := .id _}
  have support : act.Backs f := ⟨back.income, back.fits⟩
  have near : Near U (fun i => x.turn (u i)) p :=
    support.near rate (hu ()) hp
  exact (hr.and_eventually (near.small (ε := 1 / 100) (by norm_num))).mono
    (fun _ a => twirl a.1 a.2)

end OAI.NumberTheory.Langlands.LatticeModifications.Reactor
