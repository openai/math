module

public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Staves
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous

/-! # Solo as singleton-word capsule -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands
open Lab

section
variable {K : LabelKit} {ι : Type*} [Subsingleton ι] {L : Lab K} {A : ι → Lab K}

def Lab.Parts.sole (p : Parts L A) (i : ι) : Gate L (A i) :=
  ⟨Equiv.ofBijective (p.get i) ⟨fun _ _ e => p.eq_of_get_eq fun j => by
    cases Subsingleton.elim i j; exact e,
    fun x => ⟨_, (p.get_equiv_symm i (fun j => Subsingleton.elim i j ▸ x))⟩⟩, p.isMap i⟩

lemma LatticeModifications.Weaver.weave_sole [Fintype ι] {D : Lab K → Type*}
    (G : Weaver D) (p : Parts L A) (x : ∀ i, D (A i)) (i : ι) :
    G.weave p x = G.act (p.sole i).symm (x i) := by
  apply Weaver.tile_id_eq.mp
  rw [Weaver.tile_weave,Weaver.tile_act,
    Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
  · rfl
  · exact fun _ _ n => (n (Subsingleton.elim ..)).elim
end

namespace LatticeModifications.Station

open CategoryTheory.Langlands
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type*}
  (r : Station I l y) (P : Reserve) (b : Badge) (i : I)

omit P in
def focal (x : r.poses {b} i) : ((r.v i).quake b.slot).Pair :=
  (x.pair ⟨b.slot,Finset.mem_image_of_mem _ (Finset.mem_singleton_self _)⟩).offset (x.offset b)

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [VelocityKit.{0}]
  (v : Vocalist R p C)

def singleIso : IsoA
    (v.vox.wire (S.chassis.keptLab R (r.x b) (r.micro i b) (P.bits b)))
    (r.bundle v.vox P {b} i) :=
  v.rep.gate ((r.hooks R P {b} i).sole ⟨_,Finset.mem_singleton_self _⟩).symm

lemma cut_single (x : r.poses {b} i) :
    r.cut v.vox P {b} i x =
    ((gen C).iso (r.singleIso P b i v)).sub
      (v.vox.chip (r.x b) (P.bits b)
        (((r.focal b i x).site ((r.s i).side b.col)).songs
          ((r.s i).color b.col) (r.micro i b)) ((r.s i).score b)) := by
  rw [cut_chip, v.vox.weave.weave_sole _ _ ⟨b,Finset.mem_singleton_self _⟩]
  unfold singleIso
  rw [← v.rep.fiber_gate]
  rfl

end LatticeModifications.Station
end OAI.NumberTheory.Langlands
