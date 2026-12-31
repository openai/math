module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.Interest
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict.Relief
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict.Breeze

/-!
# Authentic stamp on both legs of interleaving

If a scalar tightens through a yaw shift by matrix S, the interleaving
of a smaller direction by twice this scalar (Advance.interest)
returns through the smaller yaw shift by matrix S². This is checked
on every packet, so can also be read at live seeds (via Glint).
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict

open _root_.CategoryTheory DG Collapse

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} {e : Edict M D ι}

private lemma go_cast {p q r : Sheet M.N D} {f : MX M p.box q.box}
    (h : e.program.Go false p q f)
    (k : q = r) {g : MX M p.box r.box} (w : HEq f g) :
    e.program.Go false p r g := by
  cases k; cases w
  exact h

public lemma Leans.weaken (L : e.Leans) {p : e.Packet} {d c q : D}
    (hc : e.head.eff c) (hs : d + c = q)
    {S : MX M p.val.box p.val.box}
    (sun : e.program.Go false (e.lean p (-q)).val p.val S) :
    e.program.Go false (e.lean p (-d)).val p.val S := by
  have h : e.program.Go false (e.lean p (-d)).val (e.lean p (-q)).val (MX.id _ _) :=
    go_cast (L.slide hc) (by rw [← hs, neg_add, lean_add]) HEq.rfl
  have k := h.seq (e.lean p (-q)).ok sun
  erw [MX.id_seq] at k
  exact k

private lemma peek
    {A B : Type} [Category A] [Category B] {p : A}
    {F G : A ⥤ B} {D : A ⥤ A} (i : G ⟶ D ⋙ F)
    (u : p ⟶ D.obj p) (v : D.obj p ⟶ p) (t : p ⟶ p) (r : D.obj p ⟶ p)
    (w : u ≫ v = t) (k : D.map t ≫ v = r)
    (a : F.obj p ⟶ G.obj p) (b : G.obj p ⟶ F.obj p)
    (x : F.obj p ⟶ F.obj p) (y : G.obj p ⟶ G.obj p)
    (h : ∀ j, a ≫ j = x → b = y ≫ j)
    (tick : a ≫ i.app p = F.map u) (i₁ : x = F.map t) (i₂ : y = G.map t) :
    b = i.app p ≫ F.map r := by
  subst x
  subst y
  subst r
  rw [h (i.app p ≫ F.map v)]
  · erw [F.map_comp]; exact i.naturality_assoc t _
  · erw [← Category.assoc, tick, ← F.map_comp, w]

local notation "T" => e.program.test

variable {C : DGCat.{0}} [Stable C]

public theorem advance_stamp
    {m : Mark ((T).Rep C)}
    {t : 𝟭 ((T).Rep C).Obj ⟶ 𝟭 ((T).Rep C).Obj}
    (l : m.Advance t) (s : m.Self) {back : m.h ⟶ 𝟭 _}
    (h : m.Interest t back)
    (p : e.Packet) (S : MX M p.val.box p.val.box)
    {d : D} (hd : e.head.eff d) (L : e.Leans)
    (sun : e.program.Go false (e.lean p (-d)).val p.val S)
    (warm : ∀ X : ((T).Rep C).Obj, ((T).atPacket C p).h.map (t.app X) =
      ((T).gen ⋙ X.h).map (e.program.arrow p p S))
    (X : ((T).Rep C).Obj)
    (i : (T).gen ⋙ (m.obj X).h ≅ L.wind (-d) ⋙ (T).gen ⋙ X.h)
    (mark : ((T).atPacket C p).h.map (m.arrow X) ≫ i.hom.app p =
      ((T).gen ⋙ X.h).map ((L.fly hd).app p)) :
    e.program.Go false (e.lean p (-d)).val p.val (S.seq S) ∧
    ((T).atPacket C p).h.map (back.app X) =
      i.hom.app p ≫ ((T).gen ⋙ X.h).map
        (e.program.arrow (e.lean p (-d)) p (S.seq S)) := by
  let b := e.program.arrow (e.lean p (-d)) p S
  let c := e.program.arrow p p S
  have up : Line ((L.fly hd).app p) (MX.id _ _) := ⟨L.slide hd, rfl⟩
  have down : Line b S := ⟨sun, rfl⟩
  have there := up.comp down
  erw [MX.id_seq] at there
  have cc : Line c S := ⟨there.go, rfl⟩
  have k := (cc.wind L (-d)).comp down
  refine ⟨k.go, ?_⟩
  exact peek (F := (T).gen ⋙ X.h) i.hom _ b c _
    there.arrow k.arrow _ _ _ _
    (l.observe s h ((T).atPacket C p).h X) mark (warm X) (warm _)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict
