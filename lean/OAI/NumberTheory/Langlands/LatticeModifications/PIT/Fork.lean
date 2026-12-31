module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Action
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.License
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.TesterCore
import OAI.NumberTheory.Langlands.DG.MapTrans

/-!
# Disjoint cuts of the tester

The packet testers on disjoint roles and storage areas act together into the
full tester. This is a binary additive functor on packets. With the first
packet fixed, it is a morphism of testers; with the second fixed, naturally
isomorphic to a morphism of testers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open _root_.CategoryTheory

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} {U : UFrame I} {n : ℕ}

namespace Program

variable {κ : Type}

/-- Inclusion on the generators. -/
structure Enlarges (P : Program M U D ι) (Q : Program M U D κ) : Prop where
  ok {p} : P.ok p → Q.ok p
  inv {b p q f} : P.inv b p q f → Q.inv b p q f
  cube {n : ℕ} {X : Board M D n} : P.cube X → Q.cube X

namespace Enlarges

variable {P : Program M U D ι} {Q : Program M U D κ} (k : Enlarges P Q)
include k

theorem go {b p q f} (h : P.Go b p q f) : Q.Go b p q f := by
  induction h with
  | invited a => exact .invited (k.inv a)
  | soft _ ih => exact .soft ih
  | id => exact .id _
  | zero a => exact .zero a
  | add _ _ i j => exact .add i j
  | smul c _ i => exact .smul c i
  | seq a _ _ i j => exact .seq (k.ok a) i j
  | wl a b c _ i => exact .wl (k.ok a) (k.ok b) (k.ok c) i

variable {X : Board M D n}

theorem runs (c : P.Runs X) : Q.Runs X where
  ok v := k.ok (c.ok v)
  go a := k.go (c.go a)
  comm := c.comm

theorem tile (t : P.Tile X) : Q.Tile X := by
  induction t with
  | root c a => exact .root (k.runs c) (k.cube a)
  | wl c a _ i => exact .wl (k.runs c) (k.ok a) i

@[instance_reducible]
def packet (p : P.Packet) : Q.Packet := ⟨p.val, k.ok p.ok⟩

variable {p q : P.Packet}

def send : (p ⟶ q) →ₗ[ℚ] (k.packet p ⟶ k.packet q) :=
  (Q.arrow _ _).comp P.rep

theorem send_arrow {f} (h : P.Go false p.val q.val f) :
    k.send (P.arrow p q f) = Q.arrow _ _ f := by
  change Q.arrow (k.packet p) (k.packet q) (P.rep (P.arrow p q f)) = _
  rw [← sub_eq_zero, ← map_sub]
  exact Q.arrow_zero _ _ (k.go (P.go_rep_arrow_sub _ _ h))

@[instance_reducible]
def inc : P.Packet ⥤ Q.Packet where
  obj := k.packet
  map := k.send
  map_id p := k.send_arrow (.id _)
  map_comp {p q r} f g := by
    have a := P.go_rep f
    have b := P.go_rep g
    rw [P.comp_eq, k.send_arrow (.seq q.ok a b)]
    exact (Q.arrow_comp (p := k.packet p) (q := k.packet q) (r := k.packet r)
      (k.go a) (k.go b)).symm

instance : k.inc.Additive where
  map_add {_ _} f g := map_add k.send f g

theorem map_arrow {f} (h : P.Go false p.val q.val f) :
    k.inc.map (P.arrow p q f) = Q.arrow _ _ f :=
  k.send_arrow h

theorem tiled : Tiled k.inc := by
  intro n X c t
  refine ⟨X, k.runs c, k.tile t, CategoryTheory.Functor.ext (fun _ => rfl) ?_⟩
  intro v w a
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact k.send_arrow (c.go (Cube.le a))

end Enlarges
end Program

open Program

namespace Edict

structure Subcut (e : Edict M D ι) (a : Roles I) (s : Region M) : Prop where
  roles : ∀ᶠ i in e.st.U.f, a i ⊆ e.roles i
  region : ∀ᶠ i in e.st.U.f, s i ≤ e.region i

variable {e : Edict M D ι} {a b : Roles I} {s t : Region M}

namespace Subcut

variable (k : e.Subcut a s)
include k

theorem ok {p} (h : (e.cut a s).program.ok p) : e.program.ok p := by
  have v := (e.cut a s).ok_iff.mp h
  refine e.ok_iff.mpr ⟨v.toClear, ⟨v.usage.toAllowed, v.usage.regular, ?_, v.usage.spare⟩, v.bound⟩
  filter_upwards [k.roles, v.usage.roles] with i hi hi' t ht using hi (hi' _ ht)

theorem legal {p q} {f : MX M p q} (h : (e.cut a s).loom.Legal f) : e.loom.Legal f :=
  ⟨h.1.mono k.region, h.2⟩

theorem candidate {c : Convoy M D n} (h : (e.cut a s).loom.Candidate c) :
    e.loom.Candidate c where
  ok v := k.ok (h.ok v)
  motion := h.motion
  sound := h.sound
  legal f := k.legal (h.legal f)

theorem enlarges : Enlarges (e.cut a s).program e.program where
  ok := k.ok
  inv h := by
    refine ⟨?_, k.legal h.2⟩
    cases h.1 with
    | static t x => exact .static t x
    | convoy c w f => exact .convoy c (k.candidate w) f
    | extra h =>
      apply Loom.Inv.extra
      change (e.cut a s).Extra .. at h
      cases h with
      | shot x => exact Extra.shot x
      | relief x => exact Extra.relief x
  cube h := by
    rcases h with h | ⟨c, w, h⟩ | h
    · exact .inl h
    · exact .inr (.inl ⟨c, k.candidate w, h⟩)
    · exact .inr (.inr h)

abbrev inc := k.enlarges.inc

theorem tiled : Tiled k.inc := k.enlarges.tiled

theorem within : Within k.inc s := by
  intro p q f
  have g := (e.cut a s).program.go_rep f
  exact ⟨_, k.enlarges.go g, Loom.uses g, rfl⟩

end Subcut

namespace Fork

variable (f : e.Fork a s b t)
include f

omit [AddCommGroup D] in
theorem fst : e.Subcut a s :=
  ⟨f.mono fun _ x => x.1, f.mono fun _ x => x.2.2.2.1⟩

omit [AddCommGroup D] in
theorem snd : e.Subcut b t :=
  ⟨f.mono fun _ x => x.2.1, f.mono fun _ x => x.2.2.2.2.1⟩

theorem separate : Separate f.fst.inc f.snd.inc where
  compatible p q := by
    rw [compatible]
    filter_upwards [f, ((e.cut a s).packet_parcel p).usage.roles, ((e.cut b t).packet_parcel q).usage.roles]
      with i h hp hq
    exact Finset.disjoint_left.mpr fun _ x y => Set.disjoint_left.mp h.2.2.1 (hp _ x) (hq _ y)
  apart := ⟨s, t, f.fst.within, f.snd.within, f.mono fun _ x => x.2.2.2.2.2⟩

abbrev tensor (h : e.Basic) := f.separate.tensor h

variable (h : e.Basic) (p : (e.cut a s).Packet) (q : (e.cut b t).Packet)

theorem tensor_val : (((f.tensor h).obj p).obj q).val = p.val * q.val := rfl

theorem tiled : Tiled ((f.tensor h).obj p) :=
  f.snd.tiled.acted _

theorem tensor_arrow {q' : (e.cut b t).Packet} {g}
    (w : (e.cut b t).program.Go false q.val q'.val g) :
    ((f.tensor h).obj p).map ((e.cut b t).program.arrow q q' g) =
      e.program.arrow _ _ (g.wl p.val.box) := by
  change whisk (f.separate.compatible p q) (f.separate.compatible p q')
    (f.snd.enlarges.inc.map _) = _
  rw [f.snd.enlarges.map_arrow w]
  exact whisk_arrow _ _ (f.snd.enlarges.go w)

theorem flip_arrow {p' : (e.cut a s).Packet} {g}
    (w : (e.cut a s).program.Go false p.val p'.val g) :
    ((f.tensor h).flip.obj q).map ((e.cut a s).program.arrow p p' g) =
      e.program.arrow _ _ (g.wr q.val.box) := by
  change whiskR (f.separate.compatible p q) (f.separate.compatible p' q)
    (f.fst.enlarges.inc.map _) = _
  rw [f.fst.enlarges.map_arrow w]
  exact whiskR_arrow h _ _ (f.fst.enlarges.go w)

end Fork
end Edict

/- Null preservation. -/

open DG

variable {I' D' ι' : Type} [AddCommGroup D'] {M' : Machine I'} {U' : UFrame I'}
  {P : Program M U D ι} {Q : Program M' U' D' ι'}
  {X : Q.test.Tw.Obj}

theorem Program.Tiled.null {F : Q.Packet ⥤ P.Packet} [F.Additive]
    (g : Tiled F) (nX : Q.test.null X) : P.test.null ((cpx.map F).obj X) := by
  have k : ∀ Y, Q.test.rel Y → P.test.null ((cpx.map F).obj Y) :=
    fun Y h => P.test.null_of_rel (g.morphism.preserves Y h)
  exact (P.test.thick_null.comap (cpx.map F).exact).thick_le k _ nX

namespace Edict

variable {e : Edict M D ι} (h : e.Basic)

theorem actedR_null {F : Q.Packet ⥤ e.Packet} [F.Additive]
    (g : Tiled F) {p : e.Packet} (d : ∀ y, Compatible (F.obj y) p)
    (nX : Q.test.null X) :
    e.program.test.null ((cpx.map (actedR h F d)).obj X) := by
  let i := (cpx.mapIso (actedRBraid h F d)).app X
  let r := Retract.ofIso i
  exact e.program.test.thick_null.retract r
    ((g.acted _).null nX)

namespace Fork

variable {a b : Roles I} {s t : Region M}

theorem tensor_null (f : e.Fork a s b t) (p : (e.cut a s).Packet)
    {Y} (nY : (e.cut b t).program.test.null Y) :
    e.program.test.null ((cpx.map ((f.tensor h).obj p)).obj Y) :=
  (f.tiled h p).null nY

theorem flip_null (f : e.Fork a s b t) (q : (e.cut b t).Packet)
    {Y} (nY : (e.cut a s).program.test.null Y) :
    e.program.test.null ((cpx.map ((f.tensor h).flip.obj q)).obj Y) :=
  actedR_null h f.fst.tiled (fun p => f.separate.compatible p q) nY

end Fork
end Edict

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
