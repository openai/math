module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Tune.Rows
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Mic

/-!
# Fix the saturated tree
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

namespace Tune

variable {t : Terrain} {R : Type} [CommRing R] {Q : Quest t R}
  (a : Tune Q)

abbrev Main := Bool × Q.Row × Fin a.L

lemma card_Main : Nat.card a.Main = a.M := by
  rw [Main,Nat.card_prod,Nat.card_prod,Nat.card_fin,M,mul_assoc]
  simp [Quest.b,Nat.card_eq_fintype_card]

/-- One term of the fixed sequence of tree layouts. -/
structure Layout (i : ℕ) where
  blk : Rack (Fin a.L) (a.c.d i)
  half : Rack Q.Row blk.e
  core : Rack Bool half.e
  tank : Rack (Fin a.n) (a.c.d i)
  reserve : Blade R a.c.k tank.e.toDesk
  chorus : Chorus tank.leg (fun _ => a.c.x i) reserve
  sharp : reserve.Sharp Q.c Q.r a.c.l (a.n * a.c.q i) (a.c.o * (a.n * a.c.q i))
  d : a.c.W.Kiosk
  stem : core.e.Push d
  hose : tank.e.Push d
  fusion : Desk.Fusion stem hose
  sat : d.Saturated

lemma world : a.c.W.World := Q.world _ a.c.live

variable [Finite R]

lemma layout_exists (i) : Nonempty (a.Layout i) := by
  obtain ⟨b⟩ := Rack.finite (a.c.d i) a.world a.L a.Lp
  obtain ⟨h⟩ := Rack.exists_rack b.e a.world Q.Row
  obtain ⟨j⟩ := Rack.exists_rack h.e a.world Bool
  obtain ⟨r⟩ := Rack.finite (a.c.d i) a.world a.n a.np
  obtain ⟨x,c,s⟩ := r.stack.power (a.c.sharp i)
  rw [Nat.card_fin,mul_left_comm _ a.c.o] at s
  obtain ⟨d,f,g,F,_⟩ := a.world.fusion j.e r.e
  obtain ⟨_,p,sat,_⟩ := a.world.saturation d
  exact ⟨b,h,j,r,x,c,s,_,_,_,F.push p,sat⟩

def rig (i) := (a.layout_exists i).some

variable (i : ℕ)

abbrev d := (a.rig i).d

lemma sat : (a.d i).Saturated := (a.rig i).sat

lemma rich : (a.d i).Rich := a.world.rich _

def twig (p : a.Main) : (a.c.d i).Push (a.rig i).core.e :=
  ((a.rig i).core.leg p.1).comp
    (((a.rig i).half.leg p.2.1).comp ((a.rig i).blk.leg p.2.2))

lemma core_stack : Stack (a.twig i) :=
  (a.rig i).core.stack.nest ((a.rig i).half.stack.nest (a.rig i).blk.stack)

def leaf (p) := (a.rig i).stem.comp (a.twig i p)

lemma main_stack : Stack (a.leaf i) :=
  (a.core_stack i).push _ (a.rich i)

def arm (b) := (a.rig i).stem.comp ((a.rig i).core.leg b)

lemma arms : Desk.Fusion (a.arm i false) (a.arm i true) :=
  ((a.rig i).core.stack.apart (by decide)).push _

lemma leaf_reserve (p) : Desk.Fusion (a.leaf i p) (a.rig i).hose :=
  (a.rig i).fusion.pull _ (.id _)

end Tune

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
