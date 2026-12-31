module

public import OAI.NumberTheory.Langlands.TensorPP.PPActive
public import OAI.NumberTheory.Langlands.Stored.Active
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.AF.AFGraph

/-!
# Storage on tensor predicates

`Controller`: PP operations with storage. Moves rename cuts; renaming on
a tiny region is implemented by an active scalar there. Renaming arrows
is derived via graphs. An arrow respects cylinders on the opposite leg
when supports are disjoint; in particular, disjoint-support arrows commute.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.TensorPP

open scoped Ac

universe u

variable {N C : Ac.{u}} [Tensor N] [Abel C] {F : AF N C}

/-- Storage on tensor predicates. -/
structure Controller (T : TensorPP F.pp.toRawPP) (S : Store) where
  run : S.Move → F.pp.Hom F.pp
  one {X} (p : Sb (F X)) : (run 1).wireSb p = p
  mul (m n) {X} (p : Sb (F X)) : (run (m * n)).wireSb p = (run m).wireSb ((run n).wireSb p)
  compat (m) : T.Compat T (run m)
  tiny {X} (p : Sb (F X)) :
    ∃ r, S.Tiny r ∧ ∀ {m n}, S.Agree r m n → (run m).wireSb p = (run n).wireSb p
  disjoint {m n} (hd : Disjoint (S.act m ⊤) (S.act n ⊤))
    {X Y Y'} (p : Sb (F X)) (g : Mor (F Y) (F Y')) :
    (T.active.wl X ((run n).mapWire g)).push (T.cylSb Y ((run m).wireSb p)) ≤
      T.cylSb Y' ((run m).wireSb p)
  inner {r} (ht : S.Tiny r) {m} (hm : S.Agree rᶜ m 1) :
    ∃ u : IsoA (F (tUnit N)) (F (tUnit N)),
      (∀ {j k}, S.Agree r j k → (run j).mapWire u.hom = (run k).mapWire u.hom) ∧
      ∀ {X} (p : Sb (F X)), (T.active.wl X u.hom).push (T.cylSb (tUnit N) p) =
        T.cylSb (tUnit N) ((run m).wireSb p)

namespace Controller

variable {T : TensorPP F.pp.toRawPP} {S : Store} (D : T.Controller S)

variable {X Y Z Y' : N}

def storage (X : N) : Storage S (Sb (F X)) where
  move m := (D.run m).wireSb
  move_one := D.one
  move_mul m n := D.mul m n
  exists_tiny' := D.tiny

abbrev Supports (r : S.Region) (p : Sb (F X)) : Prop := (D.storage X).Supports r p

private theorem helper {p : Mor (F X) (F Y)} {q : Mor (F X) (F Y)} (g : Mor (F Z) (F Y'))
    (h : (T.active.wl _ g).push (T.cylSb Z (F.graphSb p)) ≤ T.cylSb Y' (F.graphSb q)) :
    T.active.wr p Z ≫ₐ T.active.wl Y g = T.active.wl X g ≫ₐ T.active.wr q Y' := by
  let a : AT ((tRight Z).seq F) ((tRight Y').seq F) :=
    ⟨fun _ => T.active.wl _ g, fun f => (T.active.wl_natural f g).symm⟩
  rw [cyl_graph, cyl_graph] at h
  exact a.natural_of_graph (X := X) (Y := Y) h

theorem run_cylSb (m) (p : Sb (F X)) (Y) :
    (D.run m).wireSb (T.cylSb Y p) = T.cylSb Y ((D.run m).wireSb p) :=
  D.compat m Y p

/-- Storage on the active arrows, via graphs. -/
def stored : Stored S T.active where
  move m {_ _} := (D.run m).mapWire
  move_one f := by
    apply F.graphSb_inj.mp
    rw [← RawPP.Hom.wireSb_graph, one]
  move_mul m n _ _ f := by
    apply F.graphSb_inj.mp
    simp only [← RawPP.Hom.wireSb_graph, D.mul]
  move_passive m := (D.run m).mapWire_map
  move_seq m := (D.run m).mapWire_seq
  move_add m := (D.run m).mapWire_add
  move_wr m {X Y} f Z := by
    apply (((tRight Z).seq F).graphSb_inj (X := X) (Y := Y)).mp
    rw [← RawPP.Hom.wireSb_graph_seq, ← cyl_graph, ← cyl_graph, run_cylSb,
      RawPP.Hom.wireSb_graph]
  exists_tiny' f := by
    obtain ⟨r, hr, h⟩ := D.tiny (F.graphSb f)
    refine ⟨r, hr, fun hm => F.graphSb_inj.mp ?_⟩
    simp only [← RawPP.Hom.wireSb_graph, h hm]
  commute_move hd _ _ _ _ f g := by
    apply helper
    rw [← RawPP.Hom.wireSb_graph]
    exact D.disjoint hd ..
  inner' ht m hm := by
    obtain ⟨u, hu, e⟩ := D.inner ht hm
    refine ⟨u, hu, fun f => helper _ ?_⟩
    rw [← RawPP.Hom.wireSb_graph, e]

theorem move_graph (m) (f : Mor (F X) (F Y)) :
    (D.run m).wireSb (F.graphSb f) = F.graphSb (D.stored.move m f) :=
  (D.run m).wireSb_graph f

theorem supports_graph_iff (r) (f : Mor (F X) (F Y)) :
    D.Supports r (F.graphSb f) ↔ D.stored.Supports r f := by
  change (∀ ⦃m n⦄, S.Agree r m n → (D.run m).wireSb (F.graphSb f) =
    (D.run n).wireSb (F.graphSb f)) ↔ _
  simp only [move_graph, AF.graphSb_inj]
  rfl

theorem supports_cylSb {r} {p : Sb (F X)} (hp : D.Supports r p) (Y : N) :
    D.Supports r (T.cylSb Y p) :=
  hp.map _ fun m => D.run_cylSb m p Y

theorem apart {r t} {p : Sb (F X)} {g : Mor (F Y) (F Y')}
    (hp : D.Supports r p) (hg : D.stored.Supports t g) (hd : Disjoint r t) :
    (T.active.wl X g).push (T.cylSb Y p) ≤ T.cylSb Y' p := by
  obtain ⟨m, n, hm, e, e'⟩ := Storage.exists_apart hp hg.storage hd
  rw [← e, ← e']
  exact D.disjoint hm p g

end Controller
end OAI.NumberTheory.Langlands.TensorPP
