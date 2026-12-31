module

public import OAI.NumberTheory.Langlands.Serre.Data.RightFrac.FractionsBi
public import OAI.CategoryTheory.Langlands.TensorBifunctor

/-!
# Tensor descends to a localization

A symmetric (semi)monoidal structure descends provided tensoring by any object inverts
denominators after localizing.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Serre.Data

open scoped Ac

variable {C : Ac}

@[instance_reducible] def repr (d : Data C) (X : d.cat) : C := X

def Monoidal (d : Data C) (W : {X Y : C} → Mor X Y → Prop) [SemTensor C] : Prop :=
  ∀ (X : C) ⦃Y Z⦄ ⦃s : Mor Y Z⦄, W s → (d.F.map (X ◁ₐ s)).IsIso

variable {d : Data C} {W : {X Y : C} → Mor X Y → Prop}

namespace RightFrac

open CategoryTheory.Langlands

variable (r : d.RightFrac W)

section

variable [SemTensor C] (h : d.Monoidal W)

include h

theorem monoRight (Y : C) {X X' : C} {s : Mor X X'} (w : W s) :
    (d.F.map (s ▷ₐ Y)).IsIso := by
  apply Mor.IsIso.of_seq_right _ (d.F.map_isIso (tBraid Y X).hom_isIso)
  rw [← d.F.map_seq, ← tBraid_nat, d.F.map_seq]
  exact (h Y w).seq (d.F.map_isIso (tBraid Y X').hom_isIso)

@[instance_reducible] def tb : BiAF d.cat d.cat d.cat :=
  { r.descBi r ((tensorBi C).post d.F) h (monoRight h) with
    obj := fun X Y => d.F (d.repr X ⊗ₒ d.repr Y) }

local notation "T" => r.tb h
local notation "m" => BiAF.map (r.tb h)
local notation "q" => d.F.map

theorem tb_map {X X' Y Y' : C} (f : Mor X X') (g : Mor Y Y') :
    m (q f) (q g) = q (f ⊗ₐ g) :=
  r.descBi_map r ((tensorBi C).post d.F) h (monoRight h) f g

@[instance_reducible] def assocIso (X Y Z : d.cat) : IsoA (T (T X Y) Z) (T X (T Y Z)) :=
  d.F.iso (tAssoc (d.repr X) (d.repr Y) (d.repr Z))

theorem assoc_map {X X' Y Y' Z Z' : C} (f : Mor X X') (g : Mor Y Y') (k : Mor Z Z') :
    m (m (q f) (q g)) (q k) ≫ₐ (r.assocIso h _ _ _).hom =
    (r.assocIso h _ _ _).hom ≫ₐ m (q f) (m (q g) (q k)) := by
  rw [tb_map, tb_map, tb_map, tb_map]
  change q ((f ⊗ₐ g) ⊗ₐ k) ≫ₐ q (tAssoc X' Y' Z').hom =
    q (tAssoc X Y Z).hom ≫ₐ q (f ⊗ₐ g ⊗ₐ k)
  rw [← d.F.map_seq, ← d.F.map_seq, tAssoc_nat]

theorem assoc_nat {X X' Y Y' Z Z' : d.cat} (f : Mor X X') (g : Mor Y Y') (k : Mor Z Z') :
    m (m f g) k ≫ₐ (r.assocIso h _ _ _).hom =
    (r.assocIso h _ _ _).hom ≫ₐ m f (m g k) := by
  obtain ⟨_, x, x', wx, hx⟩ := r.roof f
  obtain ⟨_, y, y', wy, hy⟩ := r.roof g
  obtain ⟨_, z, z', wz, hz⟩ := r.roof k
  exact natural_step (iso_map T (iso_map T (r.inverts wx) (r.inverts wy)) (r.inverts wz))
    (by rw [← BiAF.map_seq, ← BiAF.map_seq, hx, hy, hz])
    (by rw [← BiAF.map_seq, ← BiAF.map_seq, hx, hy, hz])
    (r.assoc_map h x y z) (r.assoc_map h x' y' z')

@[instance_reducible] def braidIso (X Y : d.cat) : IsoA (T X Y) (T Y X) :=
  d.F.iso (tBraid (d.repr X) (d.repr Y))

theorem braid_nat {X X' Y Y' : d.cat} (f : Mor X X') (g : Mor Y Y') :
    m f g ≫ₐ (r.braidIso h _ _).hom = (r.braidIso h _ _).hom ≫ₐ m g f := by
  refine r.naturalBi r T (T).flip (fun X Y => (r.braidIso h X Y).hom) ?_ f g
  intro A A' B B' a b
  change m (q a) (q b) ≫ₐ q (tBraid A' B').hom = q (tBraid A B).hom ≫ₐ m (q b) (q a)
  rw [tb_map, tb_map, ← d.F.map_seq, ← d.F.map_seq, tBraid_nat]

/-- Semimonoidal structure on the localization. -/
@[instance_reducible] def semTensor : SemTensor d.cat where
  tObj := T
  tMap := m
  tMap_aid := (T).map_aid
  tMap_seq := (T).map_seq
  add_tMap := (T).add_map
  tMap_add := (T).map_add
  tAssoc := r.assocIso h
  tAssoc_nat := r.assoc_nat h
  tBraid := r.braidIso h
  tBraid_nat := r.braid_nat h
  tPentagon A B C D := by
    have e := congrArg q (tPentagon (d.repr A) (d.repr B) (d.repr C) (d.repr D))
    rw [AF.map_seq, AF.map_seq, AF.map_seq, ← r.tb_map h, ← r.tb_map h] at e
    exact e
  tSymmetry A B := by
    have e := congrArg q (tSymmetry (d.repr A) (d.repr B))
    rw [AF.map_seq] at e
    exact e
  tHexagon A B C := by
    have e := congrArg q (tHexagon (d.repr A) (d.repr B) (d.repr C))
    rw [AF.map_seq, AF.map_seq, AF.map_seq, AF.map_seq,
      ← r.tb_map h, ← r.tb_map h] at e
    exact e

theorem tensor_map {X X' Y Y' : C} (f : Mor X X') (g : Mor Y Y') :
    letI := r.semTensor h
    q f ⊗ₐ q g = q (f ⊗ₐ g) := r.tb_map h f g

/-- The localization as a symmetric semimonoidal functor. -/
@[instance_reducible] def stFun :
    letI := r.semTensor h
    STFun C d.cat :=
  letI := r.semTensor h
  { toAF := d.F
    mul := fun _ _ => .refl _
    mul_nat := fun f g => by
      rw [IsoA.refl_hom, IsoA.refl_hom, Mor.aid_seq, Mor.seq_aid]
      exact r.tensor_map h f g
    assoc := fun X Y Z => by
      simp only [IsoA.refl_hom, tMap_aid, Mor.aid_seq, Mor.seq_aid]
      rfl
    braid := fun X Y => by
      rw [IsoA.refl_hom, IsoA.refl_hom, Mor.aid_seq, Mor.seq_aid]
      rfl }

end

section

variable [Tensor C] (h : d.Monoidal W)

/-- Monoidal structure on the localization. -/
@[instance_reducible] def tensor : Tensor d.cat :=
  letI := r.semTensor h
  { toSemTensor := r.semTensor h
    tUnit := d.F (tUnit C)
    tLUnit := fun X => d.F.iso (tLUnit (d.repr X))
    tRUnit := fun X => d.F.iso (tRUnit (d.repr X))
    tLUnit_nat := fun g =>
      r.natural (tLeft (d.F (tUnit C))) (.id _)
        (fun X => d.F.map (tLUnit (d.repr X)).hom)
        (fun f => by
          have e := congrArg d.F.map (tLUnit_nat f)
          rw [AF.map_seq, AF.map_seq, ← r.tensor_map h] at e
          exact e) g
    tRUnit_nat := fun g =>
      r.natural (tRight (d.F (tUnit C))) (.id _)
        (fun X => d.F.map (tRUnit (d.repr X)).hom)
        (fun f => by
          have e := congrArg d.F.map (tRUnit_nat f)
          rw [AF.map_seq, AF.map_seq, ← r.tensor_map h] at e
          exact e) g
    tTriangle := fun X Y => by
      have e := congrArg d.F.map (tTriangle (d.repr X) (d.repr Y))
      rw [AF.map_seq, ← r.tensor_map h, ← r.tensor_map h] at e
      exact e }

/-- The localization as a symmetric monoidal functor. -/
@[instance_reducible] def tFun :
    letI := r.tensor h
    TFun C d.cat :=
  letI := r.tensor h
  { toSTFun := r.stFun h
    unit := .refl _
    lunit := fun X => by
      rw [IsoA.refl_hom, tMap_aid, Mor.aid_seq]
      exact Mor.aid_seq _
    runit := fun X => by
      rw [IsoA.refl_hom, tMap_aid, Mor.aid_seq]
      exact Mor.aid_seq _ }

end

variable {D : Ac}

/-- Descend a semimonoidal functor along the localization. -/
@[instance_reducible] def descST [SemTensor C] [SemTensor D]
    (h : d.Monoidal W) (G : STFun C D) (hG : G.toAF.Inverts W) :
    letI := r.semTensor h
    STFun d.cat D :=
  letI := r.semTensor h
  let H := r.desc _ hG
  { toAF := H
    mul := fun X Y => G.mul (d.repr X) (d.repr Y)
    mul_nat := fun f g => r.naturalBi r
      ((tensorBi D).pre H H) ((tensorBi d.cat).post H)
      (fun X Y => (G.mul (d.repr X) (d.repr Y)).hom)
      (fun a b => by
        have e := G.mul_nat a b
        rw [← r.desc_map _ hG, ← r.desc_map _ hG, ← r.desc_map _ hG,
          ← r.tensor_map h] at e
        exact e)
      f g
    assoc := fun X Y Z => by
      have e := G.assoc (d.repr X) (d.repr Y) (d.repr Z)
      rw [← r.desc_map _ hG] at e
      exact e
    braid := fun X Y => by
      have e := G.braid (d.repr X) (d.repr Y)
      rw [← r.desc_map _ hG] at e
      exact e }

/-- Descend a monoidal functor along the localization. -/
@[instance_reducible] def descT [Tensor C] [Tensor D]
    (h : d.Monoidal W) (G : TFun C D) (hG : G.toAF.Inverts W) :
    letI := r.tensor h
    TFun d.cat D :=
  letI := r.tensor h
  { toSTFun := r.descST h G.toSTFun hG
    unit := G.unit
    lunit := fun X => by
      have e := G.lunit (d.repr X)
      rw [← r.desc_map _ hG] at e
      exact e
    runit := fun X => by
      have e := G.runit (d.repr X)
      rw [← r.desc_map _ hG] at e
      exact e }

end RightFrac

end OAI.NumberTheory.Langlands.Serre.Data
