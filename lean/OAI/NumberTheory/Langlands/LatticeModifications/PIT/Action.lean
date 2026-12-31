module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Program.PackTest
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Packet

/-!
# Whiskering tiled functors into the tester

A functor preserving the tests already cube-wise can itself be acted on
by any packet compatible with its image, still preserving tests.

We also give the right-handed packet operations (isomorphic by swap).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open _root_.CategoryTheory

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} {U : UFrame I}
variable {P : Program M U D ι}

namespace Program

variable {I' D' ι' : Type} [AddCommGroup D'] {M' : Machine I'} {U' : UFrame I'}
  {Q : Program M' U' D' ι'}

def Tiled (F : Q.Packet ⥤ P.Packet) : Prop :=
  ∀ ⦃n⦄ ⦃X : Board M' D' n⦄ (r : Q.Runs X), Q.Tile X →
    ∃ Y : Board M D n, ∃ s : P.Runs Y, P.Tile Y ∧ r.cube ⋙ F = s.cube

namespace Tiled

variable {F : Q.Packet ⥤ P.Packet}

@[instance_reducible]
def morphism [F.Additive] (h : Tiled F) : Q.test.Morphism P.test where
  f := F
  add := inferInstanceAs F.Additive
  preserves := by
    rintro _ ⟨n, X, r, t, rfl⟩
    obtain ⟨Y, s, u, e⟩ := h r t
    rw [Cube.map_tot, e]
    exact u.rel _

theorem acted {x : P.Packet} (h : Tiled F)
    (d : ∀ y, Compatible x (F.obj y)) : Tiled (acted F d) := by
  intro n X r t
  obtain ⟨Y, s, u, e⟩ := h r t
  have h₁ : ∀ v, Compatible x ((r.cube ⋙ F).obj v) := fun v => d _
  have h₂ : ∀ v, Compatible x (s.cube.obj v) := by rw [← e]; exact h₁
  refine ⟨Y.wl x.val, s.wl x.ok h₂, u.wl s x.ok, ?_⟩
  rw [s.cube_wl h₂]
  change Program.acted _ h₁ = _
  congr 1

end Tiled
end Program

open Program

namespace Edict

variable {e : Edict M D ι} (h : e.Basic)
variable {x p q r : e.Packet}

def whiskR (a : Compatible p x) (b : Compatible q x) (f : p ⟶ q) : pair a ⟶ pair b :=
  e.program.arrow _ _ ((e.program.rep f).wr x.val.box)

theorem whiskR_add (a : Compatible p x) (b : Compatible q x) (f g : p ⟶ q) :
    whiskR a b (f + g) = whiskR a b f + whiskR a b g := by
  rw [whiskR, map_add, MX.wr_add, map_add]
  rfl

include h

theorem go_wr (a : Compatible p x) (b : Compatible q x)
    {t f} (hf : e.program.Go t p.val q.val f) :
    e.program.Go t (pair a).val (pair b).val (f.wr x.val.box) :=
  Loom.wr h.good hf p.ok q.ok x.ok (e.compatible_symm a) (e.compatible_symm b)

theorem whiskR_arrow (a : Compatible p x) (b : Compatible q x)
    {f} (hf : e.program.Go false p.val q.val f) :
    whiskR a b (e.program.arrow _ _ f) = e.program.arrow _ _ (f.wr _) := by
  rw [whiskR, ← sub_eq_zero, ← map_sub, ← MX.wr_sub]
  exact e.program.arrow_zero _ _ (go_wr h a b (e.program.go_rep_arrow_sub _ _ hf))

theorem whiskR_id (a : Compatible p x) : whiskR a a (𝟙 p) = 𝟙 _ := by
  rw [← e.program.arrow_id, whiskR_arrow h _ _ (.id _), MX.wr_id]
  rfl

theorem whiskR_comp (a : Compatible p x) (b : Compatible q x) (c : Compatible r x)
    (f : p ⟶ q) (g : q ⟶ r) :
    whiskR a c (f ≫ g) = whiskR a b f ≫ whiskR b c g := by
  have f' := e.program.go_rep f
  have g' := e.program.go_rep g
  rw [comp_eq, whiskR_arrow h _ _ (.seq q.ok f' g'), MX.wr_seq]
  exact (e.program.arrow_comp (go_wr h a b f') (go_wr h b c g')).symm

theorem whiskR_braid (a : Compatible p x) (b : Compatible q x) (f : p ⟶ q) :
    whiskR a b f ≫ (braid h b).hom =
      (braid h a).hom ≫ whisk (e.compatible_symm a) (e.compatible_symm b) f :=
  arrow_square (go_wr h a b (e.program.go_rep f)) (.wl p.ok q.ok x.ok (e.program.go_rep f))
    (Loom.braid h.good _ _).1 (Loom.braid h.good _ _).1 (by rw [Rib.braid_left])

variable {C : Type*} [Category* C]

@[instance_reducible]
def actedR (F : C ⥤ e.Packet) (d : ∀ y, Compatible (F.obj y) x) : C ⥤ e.Packet where
  obj y := pair (d y)
  map f := whiskR (d _) (d _) (F.map f)
  map_id y := by rw [F.map_id, whiskR_id h]
  map_comp f g := by rw [F.map_comp, whiskR_comp h _ (d _)]

instance [Preadditive C] (F : C ⥤ e.Packet) [F.Additive]
    (d : ∀ y, Compatible (F.obj y) x) : (actedR h F d).Additive where
  map_add {y z} f g := by
    change whiskR _ _ _ = _
    rw [F.map_add, whiskR_add]
    rfl

@[instance_reducible]
def actedRBraid (F : C ⥤ e.Packet) (d : ∀ y, Compatible (F.obj y) x) :
    actedR h F d ≅ acted F (fun y => e.compatible_symm (d y)) :=
  NatIso.ofComponents (fun y => braid h (d y)) fun _ => whiskR_braid h _ _ _

end Edict

namespace Program

/-- The arrow admits a representative supported in this region. -/
def WorksIn (s : Region M) {p q : P.Packet} (f : p ⟶ q) : Prop :=
  ∃ u, P.Go false p.val q.val u ∧ u.Uses U s ∧ P.arrow _ _ u = f

end Program

namespace Edict

variable {e : Edict M D ι} {p q x y : e.Packet} {s t : Region M}

theorem whisk_square (h : e.Basic)
    (a : Compatible p x) (b : Compatible p y)
    (c : Compatible q x) (d : Compatible q y)
    {f : p ⟶ q} {g : x ⟶ y} (hf : WorksIn s f) (hg : WorksIn t g)
    (hs : ∀ᶠ i in e.st.U.f, Disjoint (s i) (t i)) :
    whisk a b g ≫ whiskR b d f = whiskR a c f ≫ whisk c d g := by
  obtain ⟨u, hu, us, rfl⟩ := hf
  obtain ⟨v, hv, vt, rfl⟩ := hg
  rw [whiskR_arrow h _ _ hu, whiskR_arrow h _ _ hu, whisk_arrow _ _ hv, whisk_arrow _ _ hv]
  exact arrow_square (.wl x.ok y.ok p.ok hv) (.wl x.ok y.ok q.ok hv)
    (go_wr h a c hu) (go_wr h b d hu) (us.interchange vt hs).symm

end Edict

namespace Edict

variable {e : Edict M D ι}
variable {C E : Type*} [Category* C] [Category* E]

def Within (F : C ⥤ e.Packet) (s : Region M) : Prop :=
  ∀ ⦃p q⦄ (f : p ⟶ q), WorksIn s (F.map f)

/-- Two functors whose images are compatible, with maps supported apart. -/
structure Separate (F : C ⥤ e.Packet) (G : E ⥤ e.Packet) : Prop where
  compatible (a b) : Compatible (F.obj a) (G.obj b)
  apart : ∃ s t, Within F s ∧ Within G t ∧ ∀ᶠ i in e.st.U.f, Disjoint (s i) (t i)

namespace Separate

variable {F : C ⥤ e.Packet} {G : E ⥤ e.Packet} (k : Separate F G) (h : e.Basic)

/-- The paired bifunctor. Acts by the whiskerings on maps separately in each variable. -/
@[instance_reducible]
def tensor : C ⥤ E ⥤ e.Packet where
  obj a := acted G (k.compatible a)
  map {a c} f := {
    app b := whiskR (k.compatible a b) (k.compatible c b) (F.map f)
    naturality _ _ g := by
      obtain ⟨_, _, w, w', d⟩ := k.apart
      exact whisk_square h _ _ _ _ (w f) (w' g) d
  }
  map_id a := by
    ext b
    change whiskR _ _ _ = 𝟙 (pair (k.compatible a b))
    rw [F.map_id, whiskR_id h]
  map_comp {a c d} f g := by
    ext b
    change whiskR _ _ _ = _
    rw [F.map_comp, whiskR_comp h _ (k.compatible c b)]
    rfl

theorem tensor_obj (a) : (k.tensor h).obj a = acted G (k.compatible a) := rfl

theorem tensor_flip_obj (b) :
    (k.tensor h).flip.obj b = actedR h F (fun a => k.compatible a b) := rfl

instance [Preadditive E] [G.Additive] (a) : ((k.tensor h).obj a).Additive := by
  rw [tensor_obj]
  infer_instance

instance [Preadditive C] [F.Additive] (b) : ((k.tensor h).flip.obj b).Additive := by
  rw [tensor_flip_obj]
  infer_instance

end Separate
end Edict

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
