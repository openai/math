module

public import OAI.NumberTheory.Langlands.Gantry
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage

/-!
# Mechanics in the horizontal direction

Choose a proxy (thread) for each actor by matching length; thus
an active isomorphism over the seed bank. To lift a horizontal
edge with spectator the actor, use the step for the proxy.
We have to correct it: the active isomorphism may not commute
with this edge. Choose an alternative active isomorphism fresh
for this edge and conjugate the step accordingly. The resulting
edge, though specified as a composite, is still horizontal.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Nacelle
open DG Bench Thread Filter
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {M : Machine I} (H : Hedge M)

abbrev room := rooms H.st.U M.bench
abbrev base : (room H).Region := H.st.U.cls H.region

section shoot
variable {H} {x y z : H.grove.V}

def thenDo (o : H.Open) (e : H.grove.edge x y) (f : H.grove.edge y z) :
    H.grove.edge x z where
  shoot := e.shoot.seq f.shoot
  legal := {
    width := (e.legal.width.and f.legal.width).mono fun _ ⟨p,q⟩ => le_trans p q
    supports := (e.legal.supports.and f.legal.supports).mono fun _ ⟨p,q⟩ =>
      (Guard.coherent_ofRegion H.region).seq p q _
    accepts := .of_forall fun _ => by change H.guard.accepts ..; rw [o]; trivial }

def thin (e : H.grove.edge x y) (t : ∀ i, (M.bench i).S.Region) :=
  ∀ i, (M.bench i).s.Supports (t i) (e.shoot.val i).arr

end shoot

variable [Serre.Available.{0}] {A : Ac.{0}} [Tensor A]
  {s : Setting H.st.U M.bench} (c : s.Tinsel A)

abbrev here := c.vault.bank (base H)

/-- The choices, out front. -/
structure Mast where
  o : H.Open
  proxy : A → H.thread
  iso (a) : IsoA (c.F a) (c.F (c.via (proxy a)))
  hom (a) : (here H c).ok (iso a).hom
  inv (a) : (here H c).ok (iso a).inv
  fresh {x y} (e : H.grove.edge x y) (a) : IsoA (c.F a) (c.F (c.via (proxy a)))
  clean {x y} (e : H.grove.edge x y) (a) :
    ∃ t, thin e t ∧
      c.vault.holds (base H \ H.st.U.cls t) (fresh e a).hom ∧
      c.vault.holds (base H \ H.st.U.cls t) (fresh e a).inv
  lift {a b : H.thread} (f : Mor (c.F (c.via a)) (c.F (c.via b))) :
    (here H c).ok f → {g : Arr a b // Supported H.region g ∧ c.renderArr g = f}

lemma mast (o : H.Open) (hb : ∀ᶠ i in H.st.U.f, (M.bench i).S.Bank (H.region i))
    (v : c.Good) : Nonempty (Mast H c) := by
  have b : (room H).Bank (base H) := (H.st.U.store_bank _ _).mpr hb
  choose p hp using v.clear.spans
  choose iso hom inv using fun a => v.clear.deep.iso b (hp a)
  have h x y (e : H.grove.edge x y) (a) :
      ∃ f : IsoA (c.F a) (c.F (c.via (p a))), ∃ t, thin e t ∧
        c.vault.holds (base H \ H.st.U.cls t) f.hom ∧
        c.vault.holds (base H \ H.st.U.cls t) f.inv := by
    choose t ht w using fun i => (M.bench i).s.exists_tiny (e.shoot.val i).arr
    obtain ⟨f,hf⟩ := v.clear.deep.iso (b.sdiff ((H.st.U.store_tiny _ _).mpr (.of_forall ht))) (hp a)
    exact ⟨f,_,w,hf⟩
  choose f clean using h
  exact ⟨⟨o,p,iso,hom,inv,f _ _,clean _ _,fun _ k => ⟨_,(v.clear.lift b k).choose_spec⟩⟩⟩

namespace Mast
variable {H c} (m : Mast H c)

def insert (x : H.grove.V) {a b : H.thread}
    (f : Mor (c.F (c.via a)) (c.F (c.via b))) (h : (here H c).ok f) :
    H.grove.edge (H.attach x a) (H.attach x b) :=
  ⟨_, m.o.fromWire (x:=(H.attach x a).1) (y:=(H.attach x b).1)
    (f:=fun i => (M.bench i).A.wl (x.1.aux i) ((m.lift f h).val i)) rfl
    ((m.lift _ h).property.1.mono fun _ g => g.wl _)⟩

def push (x : H.grove.V) {a b} (f : Mor a b) :=
  let B := here H c
  m.insert x ((m.iso a).inv ≫ₐ c.F.map f ≫ₐ (m.iso b).hom)
    (B.seq (m.inv _) (B.seq (B.map _) (m.hom _)))

def pull {x y} (e : H.grove.edge x y) (a) :=
  let B := here H c
  let u := m.iso a
  let v := m.fresh e a
  have k : B.ok v.hom ∧ B.ok v.inv := by
    obtain ⟨_,-,p,q⟩ := m.clean e a
    exact ⟨c.vault.mono sdiff_le _ p,c.vault.mono sdiff_le _ q⟩
  Nacelle.thenDo m.o
    (m.insert x (u.inv ≫ₐ v.hom) (B.seq (m.inv _) k.1))
    (Nacelle.thenDo m.o (y:=H.attach y (m.proxy a)) (m.o.spectate e (m.proxy a).1)
      (m.insert y (v.inv ≫ₐ u.hom) (B.seq k.2 (m.hom _))))

def car : H.grove.graph.Carriage A where
  sit x a := H.attach x (m.proxy a)
  push x _ _ f := m.push x f
  edge := m.pull

end Mast
end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Nacelle
