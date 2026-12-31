module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.Air
public import OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.Piper.Link
public import OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.Staff

/-! # Active-wire links through the fog -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ocarina

open PIT DG _root_.CategoryTheory
open scoped Ac

variable {G : DG.Graph} {T : Type} [Category* T]
  {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
  {I : Type}

structure Orchestra (G : DG.Graph) (T : Type) [Category* T] (B : I → Bench) where
  wire : G.Obj → T → ∀ i, (B i).N
  ray (x) {p q : T} (g : p ⟶ q) (i) : (B i).Arr (wire x p i) (wire x q i)
  stroke {x y} (e : G.edge x y) (p i) : (B i).Arr (wire x p i) (wire y p i)

namespace Orchestra

variable {B : I → Bench} (W : Orchestra G T B)
    {P : ∀ i, Lamp (B i)} {k : ∀ i, AF N (B i).N}

structure Score (r : G.Carriage N) (g : ∀ i, Piper (P i) (k i)) where
  turn (x a p i) : IsoA (W.wire x p i ⊗ₒ k i a) (W.wire (r.sit x a) p i)
  ray (x a) {p q : T} (f : p ⟶ q) (i) :
    (B i).A.wr (W.ray x f i) (k i a) ≫ₐ (B i).F.map (turn x a q i).hom =
      (B i).F.map (turn x a p i).hom ≫ₐ W.ray (r.sit x a) f i
  edge {x y} (e : G.edge x y) (a p i) :
    (B i).A.wr (W.stroke e p i) (k i a) ≫ₐ (B i).F.map (turn y a p i).hom =
      (B i).F.map (turn x a p i).hom ≫ₐ W.stroke (r.edge e a) p i
  push (x) {a b} (f : Mor a b) (p i) :
    (B i).F.map (_ ◁ₐ (k i).map f) ≫ₐ (B i).F.map (turn x b p i).hom =
      (B i).F.map (turn x a p i).hom ≫ₐ W.stroke (r.push x f) p i
  unit (x) : ∃ e : G.edge (r.sit x (tUnit N)) x, ∀ p i,
    (B i).F.map (turn x (tUnit N) p i).hom ≫ₐ W.stroke e p i =
      (B i).F.map ((g i).wire.unit _).hom
  join (x a b) : ∃ e : G.edge (r.sit (r.sit x a) b) (r.sit x (a ⊗ₒ b)), ∀ p i,
    (B i).A.wr ((B i).F.map (turn x a p i).hom) (k i b) ≫ₐ
      (B i).F.map (turn (r.sit x a) b p i).hom ≫ₐ W.stroke e p i =
    (B i).F.map ((g i).wire.assoc _ a b).hom ≫ₐ (B i).F.map (turn x (a ⊗ₒ b) p i).hom

abbrev motors (g : ∀ i, Piper (P i) (k i)) :
    Ensemble (fun i => (P i).film) N :=
  fun i => (g i).motor

variable [Serre.Available.{0}] (U : UFrame I)

abbrev lights (P : ∀ i, Lamp (B i)) (x p i) := (P i).eval (W.wire x p i)

def stage (P : ∀ i, Lamp (B i)) :
    Staff G T (haze U (fun i => (P i).film)).world where
  obj x p := (haze U _).fuse.obj (W.lights P x p)
  map x {_ _} f := (haze U _).fuse.map fun i => (P i).eye.view.map (W.ray x f i)
  stroke e p := (haze U _).fuse.map fun i => (P i).eye.view.map (W.stroke e p i)

namespace Score

variable {W} {r : G.Carriage N} {g : ∀ i, Piper (P i) (k i)}
    (s : W.Score r g)

local notation "D" => haze U (fun i => Lamp.film (P i))

def go (x a p) : IsoA (((motors g).radio U).atKey a ((W.stage U P).obj x p))
    ((W.stage U P).obj (r.sit x a) p) :=
  (D).F.iso (Ac.piIso fun i => (g i).link a (s.turn x a p i))

theorem go_hom (x a p) :
    (s.go U x a p).hom =
      (D).fuse.map (fun i => ((g i).link a (s.turn x a p i)).hom) := rfl

def plays (live) : Plays (W.stage U P) live r ((motors g).radio U) where
  go x a p _ _ := s.go U x a p
  ray x a {_ _} f _ _ _ _ := by
    erw [go_hom,go_hom,Ensemble.key_map,← Fuse.map_seq,← Fuse.map_seq]
    apply congrArg
    exact funext fun i => (g i).link_natural _ _ (s.ray x a f i)
  edge e a p _ _ _ _ := by
    erw [go_hom,go_hom,Ensemble.key_map,← Fuse.map_seq,← Fuse.map_seq]
    apply congrArg
    exact funext fun i => (g i).link_natural _ _ (s.edge e a p i)
  push x {_ _} f p _ _ _ := by
    erw [go_hom,go_hom,Ensemble.tune,← Fuse.map_seq,← Fuse.map_seq]
    apply congrArg
    exact funext fun i => (g i).link_tune f _ _ (s.push x f p i)
  unit x := by
    obtain ⟨e,h⟩ := s.unit x
    refine ⟨e,fun p _ _ => ?_⟩
    erw [go_hom,Ensemble.unit,← Fuse.map_seq]
    apply congrArg
    exact funext fun i => (g i).link_unit _ (h p i)
  assoc x a b := by
    obtain ⟨e,h⟩ := s.join x a b
    refine ⟨e,fun p _ _ _ _ => ?_⟩
    erw [go_hom,go_hom,go_hom,Ensemble.key_map,Ensemble.join,
      ← Fuse.map_seq,← Fuse.map_seq,← Fuse.map_seq]
    apply congrArg
    exact funext fun i => (g i).link_join _ _ _ (h p i)

theorem fold (x a p) (c : ∀ i, Sb (W.lights P x p i)) :
    (s.go U x a p).hom.push ((((motors g).radio U).atKey a).sub ((D).fuse.cut c)) =
      (D).fuse.cut (fun i => ((P i).eval.map (s.turn x a p i).hom).push
        ((g i).w.cyl (k i a) (c i))) := by
  erw [go_hom,Ensemble.key_cut,← Fuse.cut_push]
  apply congrArg
  exact funext fun i => (g i).link_cut _ (c i)

end Score
end Orchestra
end OAI.NumberTheory.Langlands.LatticeModifications.Ocarina
