module

public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Box
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Represents
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Symbols

/-! Representing unit tuples. -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK
open Space Plus Global

variable {k : Type} [Field k] {X Y Z : SmFT k} {V W : RingSpace}

/-- Contravariance on global rings. -/
abbrev sections (f : X ⟶ Y) : Reg Y ⟶ Reg X := (gammaF k).map f.op

abbrev unitMap (f : X ⟶ Y) : (Reg Y)ˣ →* (Reg X)ˣ := f.base.hom.unitMap

lemma unitMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (u) :
    unitMap (f ≫ g) u = unitMap f (unitMap g u) := rfl

lemma sections_comp (V : RingSpace) (f : X ⟶ Y) (g : Y ⟶ Z) (x) :
    V.map (sections f) (V.map (sections g) x) = V.map (sections (f ≫ g)) x :=
  (ConcreteCategory.congr_hom (V.map_comp _ _) x).symm

def repUnit (k : Type) [Field k] : Rep (G k) torus where
  generic := Gm.coord k
  bij X := ⟨fun _ _ h => SmFT.torus_ext h,
    fun u => ⟨SmFT.torusOf X u, Gm.ofCoord_coord _⟩⟩

def repProd (l : Rep X V) (r : Rep Y W) : Rep (X.prod Y) (V ×ₚ W) where
  generic := (V.map (sections (X.fst Y)) l.generic, W.map (sections (X.snd Y)) r.generic)
  bij Z := by
    change Function.Bijective (fun f => (V.map (sections f) _, W.map (sections f) _))
    simp only [sections_comp]
    constructor
    · intro f g h
      exact SmFT.prod_ext ((l.bij Z).1 (congrArg Prod.fst h)) ((r.bij Z).1 (congrArg Prod.snd h))
    · rintro ⟨x,y⟩
      obtain ⟨f,rfl⟩ := (l.bij Z).2 x
      obtain ⟨g,rfl⟩ := (r.bij Z).2 y
      refine ⟨SmFT.pair f g, ?_⟩
      dsimp only
      rw [SmFT.pair_fst,SmFT.pair_snd]; rfl

def repVia (l : Rep X V) (p : V ⟶ W) (b : ∀ R, Function.Bijective (p.app R)) : Rep X W where
  generic := p.app _ l.generic
  bij Y := by
    change Function.Bijective (fun f => W.map (sections f) (p.app _ l.generic))
    simp only [← p.naturality_apply]
    exact (b _).comp (l.bij Y)

namespace Cube

def cons (n : ℕ) : (torus ×ₚ Cube n) ⟶ Cube (n+1) :=
  hom (fun _ p => Fin.cons p.1 p.2) (fun _ _ _ _ => funext (Fin.cases rfl (fun _ => rfl)))

lemma cons_bij (n R) : Function.Bijective ((cons n).app R) :=
  (Fin.consEquiv (fun _ : Fin (n+1) => Rˣ)).bijective

end Cube

namespace Box

variable (k)

def rep : ∀ n, Rep (box k n) (Cube n)
  | 0 => ⟨Fin.elim0, fun Y => ⟨fun _ _ _ => (SmFT.isTerminal k).hom_ext ..,
      fun _ => ⟨SmFT.toBase Y, funext (fun i => Fin.elim0 i)⟩⟩⟩
  | n+1 => repVia (repProd (repUnit k) (rep n)) _ (Cube.cons_bij n)

def tuple (n : ℕ) : Fin n → (Reg (box k n))ˣ := (rep k n).generic

lemma tuple_zero (n) : tuple k (n+1) 0 = coordinate (box k n) := by
  rw [tuple,rep]
  rfl

lemma tuple_succ {n} (i : Fin n) :
    tuple k (n+1) i.succ = unitMap (SmFT.snd _ _) (tuple k n i) := by
  rw [tuple,rep]
  rfl

lemma tuple_clean {n} (i j : Fin n) :
    unitMap (clean k i) (tuple k n j) =
      if j = i then 1 else tuple k n j := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    induction j using Fin.cases with
    | zero =>
      induction i using Fin.cases with
      | zero =>
        rw [tuple_zero, ite_eq_left rfl,clean_zero]
        exact Plus.collapse_coord _
      | succ i =>
        rw [tuple_zero,ite_eq_right (Fin.succ_ne_zero i).symm,clean_succ]
        exact Plus.cy_coord _
    | succ j =>
      rw [tuple_succ, ← unitMap_comp]
      induction i using Fin.cases with
      | zero => rw [clean_zero,SmFT.prodMap_snd,Category.comp_id,ite_eq_right j.succ_ne_zero]
      | succ i =>
        rw [clean_succ,SmFT.prodMap_snd,unitMap_comp,ih]
        by_cases h : j = i <;> simp [h]

lemma compatible_reset {n} (i : Fin n) :
    (Cube.reset i).app _ (rep k n).generic =
      (Cube n).map (sections (clean k i)) (rep k n).generic := by
  funext j
  rw [Cube.reset_apply]
  exact (tuple_clean k i j).symm

lemma tuple_point (u : kˣ) :
    unitMap (SmFT.pair (SmFT.torusPt u) (𝟙 _)) (tuple k 1 0) =
      Units.map Sp.global.toRingHom.toMonoidHom u := by
  rw [tuple_zero]
  change unitMap _ (unitMap (SmFT.fst _ _) _) = _
  rw [← unitMap_comp,SmFT.pair_fst]
  exact Gm.sectionOf_coord u

end Box
end OAI.NumberTheory.Transcendence.MixedTate.DAK
