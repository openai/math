module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.Staff
public import OAI.NumberTheory.Langlands.Sq.SqSquare
import OAI.NumberTheory.Langlands.AFSq

/-! # Plays descend to carried subquotients -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ocarina

open _root_.CategoryTheory DG
open scoped Ac

variable {G : DG.Graph} {T : Type} [Category* T]
  {C N : Ac.{0}} [Abel C] [Tensor N]

public structure Mute (W V : Staff G T C) (live : G.Obj → T → Prop) where
  q (x p) : live x p → Sq (W.obj x p) (V.obj x p)
  ray (x) {p p' : T} (g : p ⟶ p') (h h') :
    (q x p h).Square (q x p' h') (W.map x g) (V.map x g)
  edge {x y} (e : G.edge x y) (p h h') :
    (q x p h).Square (q y p h') (W.stroke e p) (V.stroke e p)

variable {W V : Staff G T C} {live : G.Obj → T → Prop}
  {r : G.Carriage N} {s : Radio C N}

public theorem Plays.mute (u : Plays W live r s) (m : Mute W V live)
    (fold : ∀ x a p h i,
      (u.go x a p h i).hom.push ((s.atKey a).sub (m.q x p h).lo) =
        (m.q (r.sit x a) p i).lo ∧
      (u.go x a p h i).hom.push ((s.atKey a).sub (m.q x p h).hi) =
        (m.q (r.sit x a) p i).hi) : Nonempty (Plays V live r s) := by
  let go x a p h i := ((s.exact a).sq (m.q x p h)).iso (m.q _ p i) (u.go x a p h i)
    (by rw [AF.Exact.sq_lo]; exact (fold ..).1)
    (by rw [AF.Exact.sq_hi]; exact (fold ..).2)
  have g x a p h i : ((s.exact a).sq (m.q x p h)).Square (m.q _ p i)
      (u.go x a p h i).hom (go x a p h i).hom := Sq.square_iso ..
  refine ⟨⟨go,?_,?_,?_,?_,?_⟩⟩
  · intro x a p q f hp hq ip iq
    apply (((s.exact a).square (m.ray x f hp hq)).seq (g ..)).unique
    rw [u.ray _ _ _ hp _ ip]
    exact (g ..).seq (m.ray ..)
  · intro x y e a p hx hy ix iy
    apply (((s.exact a).square (m.edge e p hx hy)).seq (g ..)).unique
    rw [u.edge _ _ _ hx _ ix]
    exact (g ..).seq (m.edge ..)
  · intro x a b f p hx ia ib
    apply (((s.exact a).square_app (s.exact b) (s.tune f) (m.q x p hx)).seq (g ..)).unique
    rw [u.push _ _ _ _ ia]
    exact (g ..).seq (m.edge ..)
  · intro x
    obtain ⟨e,he⟩ := u.unit x
    refine ⟨e,fun p h i => ((g ..).seq (m.edge e p i h)).unique ?_⟩
    rw [he]
    have k := (s.exact _).square_app (.id _) s.unit (m.q x p h)
    rw [AF.Exact.id_sq] at k
    exact k
  · intro x a b
    obtain ⟨e,he⟩ := u.assoc x a b
    refine ⟨e,fun p h i j k =>
      (((s.exact b).square (g ..)).seq ((g ..).seq (m.edge e p j k))).unique ?_⟩
    rw [he _ _ _ _ k]
    have v := ((s.exact a).seq (s.exact b)).square_app (s.exact _) (s.join a b) (m.q x p h)
    rw [AF.Exact.seq_sq] at v
    exact v.seq (g ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Ocarina
