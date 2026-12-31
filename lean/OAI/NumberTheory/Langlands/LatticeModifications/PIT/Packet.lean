module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Program.Pack
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterBasic

/-!
# Edict packets

Compatibility = fresh inventories. Basic raw rules and passive coherences on packets.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open _root_.CategoryTheory

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} {U : UFrame I}

namespace Program

variable {P : Program M U D ι}

/-- Raw square commutation. -/
theorem arrow_square {p q s t : P.Packet} {a b f g}
    (ha : P.Go false p.val q.val a) (hb : P.Go false s.val t.val b)
    (hf : P.Go false p.val s.val f) (hg : P.Go false q.val t.val g)
    (e : (a.seq g).Same U (f.seq b)) :
    P.arrow p q a ≫ P.arrow q t g = P.arrow p s f ≫ P.arrow s t b := by
  rw [P.arrow_comp ha hg, P.arrow_comp hf hb]
  exact P.arrow_congr _ _ e

@[instance_reducible]
def arrowIso {p q : P.Packet} {f g}
    (hf : P.Go false p.val q.val f) (hg : P.Go false q.val p.val g)
    (fg : (f.seq g).Same U (.id _ _)) (gf : (g.seq f).Same U (.id _ _)) : p ≅ q where
  hom := P.arrow p q f
  inv := P.arrow q p g
  hom_inv_id := by rw [P.arrow_comp hf hg, P.arrow_congr _ _ fg, arrow_id]
  inv_hom_id := by rw [P.arrow_comp hg hf, P.arrow_congr _ _ gf, arrow_id]

end Program

@[instance_reducible]
def Loom.Pass.iso {L : Loom M D ι} {p q : L.program.Packet} {d}
    (h : L.Pass p.val q.val d) : p ≅ q :=
  Program.arrowIso h.1 h.2 (by rw [Rib.hom_inv])
    (by rw [Rib.inv_hom])

namespace Edict

open Program

variable (e : Edict M D ι)

theorem ok_iff {p} : e.program.ok p ↔ Parcel M e.st e.roles p :=
  ⟨fun h => (show e.loom.OK _ from h).toParcel, fun h =>
    (show e.loom.OK _ from ⟨h,True.intro⟩)⟩

theorem packet_parcel (p : e.Packet) : Parcel M e.st e.roles p.val :=
  e.ok_iff.mp p.ok

theorem ok_base (d : D) : e.program.ok (base M d) := by
  have h : Parcel M e.st e.roles (1 : Sheet M.N D) := .one
  exact e.ok_iff.mpr ⟨⟨h.approaches,h.allowed,h.term⟩,h.usage,h.bound⟩

@[instance_reducible]
def pure (d : D) : e.Packet := ⟨_,e.ok_base d⟩

@[instance_reducible]
def unit : e.Packet := e.pure 0

theorem compatible (p q : e.Packet) :
    Compatible p q ↔ Fresh e.st.U p.val.box q.val.box :=
  ⟨fun d => (e.packet_parcel p).clean.fresh (e.packet_parcel q).clean (e.packet_parcel (pair d)).clean,
   fun d => e.ok_iff.mpr ((e.packet_parcel p).mul (e.packet_parcel q) d)⟩

theorem pure_compatible (d p) : Compatible (e.pure d) p := by
  rw [compatible]
  change Fresh _ (Batch.unit _) _
  unfold Fresh; rw [Batch.use_unit]
  exact .of_forall fun _ => Finset.disjoint_empty_left _

theorem compatible_symm {p q : e.Packet} (d : Compatible p q) :
    Compatible q p := by
  rw [compatible] at *
  exact d.mono fun _ h => h.symm

variable {e}

theorem Basic.good (h : e.Basic) : e.loom.guard.Good e.loom.U :=
  h.guard.mono fun _ => And.left

variable (h : e.Basic)

@[instance_reducible]
def braid {p q : e.Packet} (d : Compatible p q) : pair d ≅ pair (e.compatible_symm d) :=
  Loom.Pass.iso (Loom.braid h.good ..)

theorem unit_compatible (p : e.Packet) : Compatible e.unit p :=
  e.pure_compatible 0 _

@[instance_reducible]
def left (p : e.Packet) : pair (unit_compatible p) ≅ p :=
  Loom.Pass.iso (Loom.left h.good _)

@[instance_reducible]
def right (p : e.Packet) : pair (e.compatible_symm (unit_compatible p)) ≅ p :=
  Loom.Pass.iso (Loom.right h.good _)

include h

theorem left_nat {p q : e.Packet} (f : p ⟶ q) :
    whisk (unit_compatible p) (unit_compatible q) f ≫ (left h q).hom =
      (left h p).hom ≫ f := by
  conv_rhs => rw [← e.program.arrow_rep f]
  refine Program.arrow_square (p := pair (unit_compatible p))
    (q := pair (unit_compatible q)) (s := p) (t := q)
    (.wl p.ok q.ok e.unit.ok (e.program.go_rep f)) (e.program.go_rep f)
    (Loom.left h.good _).1 (Loom.left h.good _).1 ?_
  rw [Rib.left_nat]; exact .refl _

end Edict

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
