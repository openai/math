module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Keystone
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bare.BareDock
public import OAI.NumberTheory.Langlands.LatticeModifications.Salad
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth

/-!
# Unary office charter

A unary Keystone, possibly a different roles allocation. Its rulings
pull through as one-sided credit rights on meals.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open Supply PIT Cube
open scoped Ac

variable {I D ι : Type} {M : Machine I}

abbrev rerole (e : Edict M D ι) (r : Roles I) : Edict M D ι :=
  { e with roles := r }

structure Enough (U : UFrame I) (r : Roles I) : Prop where
  roles : ManyRoles U r
  exterior : ManyRoles U (fun i => (r i)ᶜ)

variable [AddCommGroup D] [Serre.Available.{0}]

structure Guardian (e : Edict M D ι) (o : Office M D) : Prop where
  key : Keystone e o
  neutral {x b} : e.head.live x b → e.head.live x 0
  zero : o.duo.hi 0 = ⊤
  low b : o.duo.lo b = ⊥
  dock : Bare.Dock e.st o.lamp
  salad : ∃ vol, Salad e.st o.lamp vol

/-- Meal credit on a unary watch. -/
abbrev tip (U : UFrame I) (o : Office M D) (p : Sheet M.N D) : Sb (meal U o.lamp p.box) :=
  (o.duo.hi p.tag.yaw).salad U p.tag.width p.box

/-- Operating end of a stamped probe. -/
structure PierPoint (e : Edict M D ι) (x : Context M D) (p : Sheet M.N D) : Prop where
  ok : x.OK e.st
  use : x.Use e.st p.box.use
  packet : e.loom.OK p
  live : e.head.Live (x.sheet * p).tag

variable {e : Edict M D ι} {o : Office M D} {x : Context M D} {p q : Sheet M.N D}

omit [Serre.Available] in
lemma PierPoint.lit (h : PierPoint e x p) :
    Lit e.st e.head (x.sheet * p) :=
  h.ok.lit h.packet.toParcel h.use h.live

namespace Guardian
variable (g : Guardian e o)
include g

lemma enough : Enough e.st.U e.roles :=
  ⟨g.key.basic.roles,g.key.basic.exterior_roles⟩

lemma rerolled {r} (h : Enough e.st.U r) :
    Guardian (rerole e r) o :=
  have rise : (rerole e r).Rise := by
    intro z k r b m n A p t u
    obtain ⟨l,v,i⟩ := g.key.rise z k r b m n A p t u
    exact ⟨l,{ v with },i⟩
  have basic : (rerole e r).Basic :=
    { g.key.basic with roles := h.roles, exterior_roles := h.exterior }
  { g with key := { g.key with basic, rise } }

lemma valuable (u : Lit e.st e.head p) : Valuable e.st e.head p :=
  Lit.valuable g.key.aboard.pad g.key.basic.heading u

lemma tip_top (u : Lit e.st e.head p) (z : p.tag.yaw = 0) :
    tip e.st.U o p = ⊤ := by
  unfold tip
  rw [z, g.zero]
  exact g.salad.choose_spec.top (g.valuable u).swarm

variable [OpenWater] [HarborCore]

lemma laws : o.Laws e :=
  (HarborCore.write
    (g.key.aboard.sail.ward _ _ g.key.basic.heading g.key.regular.toRates g.key.regular.stretch)
    g.key.basic g.key.appro).laws

lemma tips (u : PierPoint e x p) (v : PierPoint e x q)
    {k f} (w : e.program.Go k p q f) :
    let value := (mealMap e.st.U o.lamp ((f.wl x.sheet.box).tape o.mask)).push
      (tip e.st.U o (x.sheet * p))
    value ≤ tip e.st.U o (x.sheet * q) ∧ (k = true → value ≤ ⊥) := by
  have lease := g.laws.valid.go x u.ok u.use v.use u.packet v.packet u.live v.live w
  obtain ⟨_,s⟩ := g.salad
  have a := (g.valuable u.lit).swarm
  have b := (g.valuable v.lit).swarm
  have h := s.sends a b (lease false)
  cases k
  · exact ⟨h, by simp⟩
  · have z : o.rate (x.sheet*q) (false || true) = ⊥ := g.low _
    rw [z, s.bot b] at h
    exact ⟨h.trans bot_le, fun _ => h⟩

end Guardian
end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
