/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.MW.Ticket.Penalty

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj
set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {G : Scale}
namespace Book

variable {κC : HX.Sig G} {C : HX G κC} {B : Book C} {X Y Z : C.Obj} {T : C.Obj}

namespace Label
open Ticket

/-- CRT: two whole tickets span. -/
def CRT (a b c : B.Label X) : Prop :=
  a.cut ⊤ ≤ b.cut ⊤ ⊔ c.cut ⊤

/-- Diamond

              p
           a --- b
           |     |
           c --- e
              p

Horizontal drops have price `p`; right and bottom smaller.
-/
structure Diamond (a b c e : B.Label X) (p : G.R) : Prop where
  top : a.Drop b p
  bot : c.Drop e p
  left : c.Arrow a (Hom.id X)
  cheap {U} : a.Cheap U ↔ c.Cheap U
  right : e.Arrow b (Hom.id X)
  crt : a.CRT b c

namespace Diamond

variable {a b c e : B.Label X} {p : G.R}

/-- The two right columns are interchangeable in marginals for lower tickets. -/
theorem marginal (h : a.Diamond b c e p)
    {P : B.Ticket X} (i : P ≤ c.cut ⊤) :
    P.m (b.cut ⊤) =ₐ[B.r] P.m (e.cut ⊤) := by
  have rt := h.right.cutLE (le_refl ⊤)
  have rb : a.cut ⊤ ≤ c.cut ⊤ ⊔ b.cut ⊤ := LE.le.trans h.crt (supLE sub₂ sub₁)

  trop only [diminish P rt, split i (b.cut ⊤), split i (e.cut ⊤),
    diminish (c.cut ⊤) (lub (le_refl P) rt), charge rb le_rfl,
    h.top.price h.top.solid.top, h.bot.price h.bot.solid.top]

theorem descend (h : a.Diamond b c e p)
    {P : B.Ticket X} (i : P ≤ c.cut ⊤)
    {U} (u : a.Cheap U) (test : P ≤ a.cut U ⊔ b.cut ⊤) :
    P ≤ c.cut U ⊔ e.cut ⊤ := by
  have j : P ⊔ c.cut U ≤ a.cut U ⊔ b.cut ⊤ :=
    supLE test ((h.left.cutLE le_rfl).trans sub₁)
  rw [le_iff]
  trop only [h.marginal (supLE i (c.cut_mono (le_top (a := U)))), charge j le_rfl,
    chain P (c.cut U) (e.cut ⊤), h.top.price u, h.bot.price (h.cheap.mp u)]

theorem span (h : a.Diamond b c e p) {U} (u : a.Cheap U) :
    a.cut U ≤ c.cut U ⊔ b.cut ⊤ := by
  rw [le_iff]
  trop only [split (h.left.cutLE (le_refl U)) (b.cut ⊤), h.top.price u,
    h.marginal (c.cut_mono (le_top (a := U))), h.bot.price (h.cheap.mp u)]


/-- Further conditioning on either side, the two leftover pieces jointly
cost no more than the initial residual entropy. -/
theorem two (h : a.Diamond b c e p) {U} (u : a.Cheap U) (P : B.Ticket X) :
    (a.cut U).m (P ⊔ b.cut ⊤) + (a.cut U).m (P ⊔ c.cut ⊤) ≤ₐ[B.r]
      (a.cut U).m (P ⊔ e.cut ⊤) := by
  have i : a.cut U ≤ c.cut U ⊔ (P ⊔ b.cut ⊤) := (h.span u).trans (lub le_rfl sub₂)
  have j : c.cut U ⊔ (P ⊔ e.cut ⊤) ≤ P ⊔ c.cut ⊤ :=
    supLE ((c.cut_mono le_top).trans sub₂) (lub le_rfl (h.bot.arrow.cutLE le_rfl))
  trop only [split (h.left.cutLE (le_refl U)) (P ⊔ e.cut ⊤),
    charge i (lub le_rfl (h.right.cutLE (le_refl ⊤))), diminish (a.cut U) j]

end Diamond


/-- Ticket containment by splitting the map into two integral parts,
one landing in a given cut. -/
theorem send_add
    {s : B.Label Y} {a b : B.Label X} {g f : Y ⟶ₕ X} {D : Y.Sub} {U : X.Sub}
    (g₀ : s.Arrow a g) (diff : s.Arrow b (f - g))
    (bound : g.image D ≤ U) :
    s.send D f ≤ a.cut U ⊔ b.cut ⊤ := by
  refine Factor.le ⟨_, g₀.pair diff, ?_⟩
  change ∀ {o} {y : Y.El o}, y ∈ₕ D →
    g.pair (f - g) y ∈ₕ U.prod ⊤ ∧ (Hom.id X).copair (Hom.id X) (g.pair (f - g) y) = f y
  intro o y hy
  simpa using bound (g.mem_image_of_mem hy)

theorem Diamond.test
    {a b c e : B.Label X} {p} (h : a.Diamond b c e p)
    {s : B.Label Y} {g f} {D : Y.Sub} {U V : X.Sub}
    (eval : s.Arrow c f)
    (g₀ : s.Arrow a g) (diff : s.Arrow b (f - g))
    (bound : g.image D ≤ U)
    (u : a.Cheap U) (v : c.Cheap V)
    (tiny : B.leak U V ≺ₐ[B.r] 1) :
    s.send D f ≤ c.cut V ⊔ e.cut ⊤ :=
  (h.descend (eval.sendLE le_top) u (send_add g₀ diff bound)).trans
    (supLE (h.bot.close v (h.cheap.mp u) tiny) sub₂)

end Label
end Book
end OAI.NumberTheory.RankCircuits.MW
