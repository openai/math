module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Assemble
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Null
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Slide

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits DG Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}


/-!
A launch provides a cubical deformation of any fresh vessel.
-/

open Program

variable {l : Launch M D} {C : Type*} [Category* C]

lemma pedestal_iso (b : e.Basic) (h : l.Local e) {r}
    (t : ThinZone e.st.U r) :
    ∃ u : (launch_runs b h).cube.obj ⊥ ≅ e.unit, Supported (Outside r) u.hom := by
  obtain ⟨u⟩ := pedestal b h (.of_forall fun _ => sdiff_le) (bank_sdiff b.bank t)
  exact ⟨u.iso,_,u.go,u.uses.mono (.of_forall fun _ => by rw [sdiff_eq]; exact inf_le_right),rfl⟩

structure Tide (l : Launch M D) (F : C ⥤ e.Packet) : Prop where
  basic : e.Basic
  lic : l.Local e
  fresh (x : C) : Away e.st l.all (addr (F.obj x))
  zone : ∃ r, ThinZone e.st.U r ∧ (∀ {x y : C} (f : x ⟶ y), Supported r (F.map f)) ∧
    ∀ v w (d : v ≤ w), (l.board.map d).Uses e.st.U (Outside r)

namespace Tide

variable {F : C ⥤ e.Packet} (t : Tide l F)

include t

abbrev L := (launch_runs t.basic t.lic).cube

lemma comp (v) (x) : Compatible (t.L.obj v) (F.obj x) :=
  compat.mpr (((t.fresh x).symm.of (.of_forall (use_all l v))).symm)

@[instance_reducible]
def atVert (v) := acted F (t.comp v)


@[instance_reducible]
def move {v w} (f : v ⟶ w) : t.atVert v ⟶ t.atVert w where
  app x := slide t.basic (t.comp v x) (t.comp w x) (t.L.map f)
  naturality x y g := by
    obtain ⟨r,_,a,s⟩ := t.zone
    have h : Supported (Outside r) (t.L.map f) :=
      ⟨_,(launch_runs t.basic t.lic).go (Cube.le f),s _ _ _,rfl⟩
    exact (slide_nat t.basic _ _ _ _ h (a g)).symm

@[instance_reducible]
def wave : Vtx l.n ⥤ (C ⥤ e.Packet) where
  obj := t.atVert
  map := t.move
  map_id v := by
    ext x
    change slide _ _ _ (t.L.map _) = 𝟙 _
    rw [t.L.map_id,slide_id]
  map_comp {v w z} f g := by
    ext x
    change slide _ _ _ (t.L.map _) = _
    rw [Functor.map_comp,slide_comp _ _ (t.comp w x)]
    rfl

instance [Preadditive C] [F.Additive] (v) : (t.wave.obj v).Additive :=
  inferInstanceAs (acted F (t.comp v)).Additive

lemma base : Nonempty (t.wave.obj ⊥ ≅ F) := by
  obtain ⟨_,a,s,_⟩ := t.zone
  obtain ⟨u,h⟩ := pedestal_iso t.basic t.lic a
  let d (x) := Edict.unit_compatible (F.obj x)
  refine ⟨Iso.trans (Y := acted F d) ?_ ?_⟩
  · exact NatIso.ofComponents
      (fun x => slideIso t.basic (t.comp ⊥ x) (d x) u)
      (fun f => (slide_nat t.basic _ _ _ _ h (s f)).symm)
  · exact NatIso.ofComponents _ (fun f => Edict.left_nat t.basic (F.map f))


abbrev band (x) := t.wave ⋙ (evaluation _ _).obj x

def band_iso (x) : t.band x ≅ acted t.L (fun v => sym (t.comp v x)) :=
  NatIso.ofComponents (fun v => Edict.braid t.basic (t.comp v x))
    fun f => slide_braid t.basic _ _ (t.L.map f)

lemma band_null {c : Course e} (a : c.Stable) (h : c.invites l) (x) :
    c.test.null (tot (t.band x)) :=
  iso_null (t.band_iso x).symm (acted_launch_null t.basic t.lic a h _)

lemma band_tag (x v) :
    ((t.band x).obj v).val.tag = (F.obj x).val.tag + l.bump v :=
  add_comm ..

end Tide

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
