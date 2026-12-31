module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Nacelle.GantryMast
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Booth

/-!
# Synchronizing gantry choices across a Show

Choose fresh replacements as a function of (the class of, in
the ultraproduct of stores) a tiny support for the horizontal
edge. That is compatible even when cloning can collapse horizontal
edges; we don't need edges literally to agree whenever their clones
agree.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Winch
open DG Supply PIT Bench Thread
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {S : Theme I} {U : UFrame I} (s : S.Show U)

abbrev B := s.scenery.bench
abbrev R := s.scenery.regionSeed
abbrev T := rooms U (B s)
abbrev base : (T s).Region := U.cls (R s)
abbrev Thread := thread U (B s)

def tint (b : Bench) {X Y} (f : b.Arr X Y) := (b.s.exists_tiny f).choose

variable {F G : Face} {m n : S.Records}

variable {x y : (s.hedge m F).grove.V}

def tints (e : (s.hedge m F).grove.edge x y) (i) := tint (B s i) (e.shoot.val i).arr

def tintBox (e : (s.hedge m F).grove.edge x y) : {t // (T s).Tiny t} :=
  ⟨U.cls (tints s e), (U.store_tiny _ _).mpr
    (.of_forall fun i => ((B s i).s.exists_tiny (e.shoot.val i).arr).choose_spec.1)⟩

lemma tintBox_map (u : s.Includes F m G n) (e : (s.hedge m F).grove.edge x y) :
    tintBox s (u.graph.map e) = tintBox s e := by
  refine Subtype.ext (U.cls_eq.mpr ?_)
  exact (u.twin x.2 y.2 e.shoot).mono fun i h =>
    h.subst (p := fun _ g => tint (B s i) g = _) rfl

variable [Serre.Available.{0}] {A : Ac.{0}} [Tensor A]
    {p : Setting U (B s)} (c : p.Tinsel A)

abbrev localBank := c.vault.bank (base s)

structure Kit where
  proxy : A → Thread s
  iso (a) : IsoA (c.F a) (c.F (c.via (proxy a)))
  hom (a) : (localBank s c).ok (iso a).hom
  inv (a) : (localBank s c).ok (iso a).inv
  fresh (t : {t // (T s).Tiny t}) (a) : IsoA (c.F a) (c.F (c.via (proxy a)))
  clean (t a) :
    c.vault.holds (base s \ t.val) (fresh t a).hom ∧
    c.vault.holds (base s \ t.val) (fresh t a).inv
  lift {a b : Thread s} (f : Mor (c.F (c.via a)) (c.F (c.via b))) :
    (localBank s c).ok f → {g : Thread.Arr a b // Supported (R s) g ∧ c.renderArr g = f}

lemma kit (hb : ∀ᶠ i in U.f, (B s i).S.Bank (R s i)) (v : c.Good) :
    Nonempty (Kit s c) := by
  have b : (T s).Bank (base s) := (U.store_bank _ _).mpr hb
  choose proxy hp using v.clear.spans
  choose iso hom inv using fun a => v.clear.deep.iso b (hp a)
  choose fresh clean using fun (t : {t // (T s).Tiny t}) a =>
    v.clear.deep.iso (b.sdiff t.2) (hp a)
  exact ⟨⟨proxy,iso,hom,inv,fresh,clean,fun _ k => ⟨_,(v.clear.lift b k).choose_spec⟩⟩⟩

variable {s c}

@[implicit_reducible]
def Kit.mast (k : Kit s c) (o : (s.hedge m F).Open) : Nacelle.Mast (s.hedge m F) c where
  o := o
  proxy := k.proxy
  iso := k.iso
  hom := k.hom
  inv := k.inv
  fresh e := k.fresh (tintBox s e)
  clean e a := ⟨tints s e, fun i =>
    ((B s i).s.exists_tiny (e.shoot.val i).arr).choose_spec.2, k.clean (tintBox s e) a⟩
  lift := k.lift

end OAI.NumberTheory.Langlands.LatticeModifications.Winch
