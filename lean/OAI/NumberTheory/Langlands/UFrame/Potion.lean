module

public import OAI.NumberTheory.Langlands.Brew
public import OAI.NumberTheory.Langlands.UFrame.Pour
public import OAI.NumberTheory.Langlands.Cloud.Sim.EmbSim

/-!
# Embeddings from a brew
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.UFrame

open Depths Filter
open scoped Ac Topology

variable [Serre.Available.{0}] [Brew]
variable {I : Type} (U : UFrame I) (P : I → Cloud)

local notation "Src" => U.brew P

/-- Brew morphism data on raw sequences. -/
structure Potion (B : Cloud) (F : TFun (Src).N B.N) where
  raw (X Y : (Src).N) : U.JarRaw P X Y → B.W.Mat (F X) (F Y)
  wire (X Y : (Src).N) (f : Mor X Y) :
      raw X Y (fun i => (P i).W.wire.map ((U.pass P i).map f)) = B.W.wire.map (F.map f)
  seq (X Y Z : (Src).N) (f : U.JarRaw P X Y) (g : U.JarRaw P Y Z) :
      raw X Z (fun i => f i ≫ₐ g i) = raw X Y f ≫ₐ raw Y Z g
  add (X Y : (Src).N) (f g : U.JarRaw P X Y) :
      raw X Y (fun i => f i + g i) = raw X Y f + raw X Y g
  tendsto (X Y : (Src).N) (f : U.JarRaw P X Y) (d : ℝ) :
      Tendsto (fun i => (P i).W.crk d (f i)) U.f (𝓝 (B.W.crk d (raw X Y f)))
  wr (X Y : (Src).N) (f : U.JarRaw P X Y) (Z : (Src).N) :
      B.R.active.wr (raw X Y f) (F Z) ≫ₐ B.W.wire.map (F.mul Y Z).hom =
      B.W.wire.map (F.mul X Z).hom ≫ₐ raw (X ⊗ₒ Z) (Y ⊗ₒ Z)
        (fun i => (P i).R.active.wr (f i) (U.pass P i Z))

namespace Potion

variable {U P} {B : Cloud} {F : TFun (U.brew P).N B.N} (p : U.Potion P B F)

def pour : U.Pour P B.W (fun X => F X) 1 where
  raw := p.raw
  seq := p.seq
  add := p.add
  one X := by
    simpa only [AF.map_aid] using p.wire X X (aid X)
  scale X Y f d := by
    rw [mul_one]
    exact tendsto_nhds_unique (p.tendsto X Y f d) (U.tendsto_crk_bmat ..)

def sim : (Src).Sim B F where
  toSim := p.pour.sim
  wire f := ⟨_, U.bmat_wire P _ _ f, p.wire _ _ f⟩
  wr := by
    rintro X Y _ _ ⟨x,rfl,rfl⟩ Z
    exact ⟨_,⟨_, U.bmat_wr P X Y Z x, rfl⟩,p.wr X Y x Z⟩

@[instance_reducible] def emb : (Src).Emb B := p.sim.emb

theorem mat (X Y : (Src).N) (f : U.JarRaw P X Y) :
    p.emb.mat (U.bmat P X Y f) = p.raw X Y f :=
  p.sim.mat ⟨f,rfl,rfl⟩

theorem central [∀ i, (P i).Central] [B.Central]
    (h : ∀ s X, p.raw X X (fun i => (P i).W.scalar s (U.pass P i X)) =
      B.W.scalar s (F X)) :
    p.emb.Central := by
  intro s X
  rw [← bmat_scalar, mat, h]
  rfl

end Potion
end OAI.NumberTheory.Langlands.UFrame
