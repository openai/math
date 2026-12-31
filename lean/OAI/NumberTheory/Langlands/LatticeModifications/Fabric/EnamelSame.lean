module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.Enamel
import OAI.NumberTheory.Langlands.LatticeModifications.ChartAgreement

/-!
# Agreement of enamels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fabric

open scoped Ac

open Supply Dust

variable {K N : Ac.{0}} [Tensor K] [Tensor N] {H : TFun K N} {T : WireSys N}
  {X Y Z : N}

open Transverse

variable {m m' : Mill K Badge} {B A : Badges} {c : Cell Badge}
variable (r : Book K Badges) (ρ : K → ℝ)

private def padding {ι : Type} [Finite ι] (X Y Z : K) :
    IsoA ((bipro fun _ : ι => X ⊗ₒ Y) ⊗ₒ Z)
      (bipro fun _ : ι => X ⊗ₒ Y ⊗ₒ Z) :=
  (bipro.wrIso ..).trans (bipro.iso fun _ => tAssoc ..)

private theorem padding_same (ι : Type) [Finite ι]
    {X X' Y Y' : K} (x : X = X') (y : Y = Y') (Z : K) :
    ArrowEq (padding (ι := ι) X Y Z).hom (padding (ι := ι) X' Y' Z).hom := by
  cases x; cases y; exact .rfl

theorem padCol_same (h : Mill.Agrees B m m') (f : c.Fits B) :
    ArrowEq (m.padCol r c).hom (m'.padCol r c).hom :=
  padding_same (Bits c.G) (h.base.obj f.sub) (h.carrier.obj f.grains) (r.v c.G)

private def tar (T : WireSys N) (ρ : K → ℝ) {X U V : K} {Y : N}
    (i : IsoA (U ⊗ₒ V) X) (p : Slice (H X)) (f : Mor (H X) Y) :=
  let cols : Palette X := ⟨_, _, ruler ρ _ _, i⟩
  cols.onyx H T (solution T p f)

private theorem tar_same (T : WireSys N) (ρ : K → ℝ)
    {U U' V X X' : K} (u : U = U')
    {i : IsoA (U ⊗ₒ V) X} {i' : IsoA (U' ⊗ₒ V) X'} (e : ArrowEq i.hom i'.hom)
    {p : Slice (H X)} {p' : Slice (H X')} (hp : p.Same p')
    {Y Y' : N} {f : Mor (H X) Y} {f' : Mor (H X') Y'} (h : ArrowEq f f') :
    (tar T ρ i p f).Same (tar T ρ i' p' f') := by
  cases u; cases e.tgt
  cases IsoA.ext e.eq
  cases hp.eq
  cases h.tgt; cases h.eq
  exact .refl _

variable {r} (T) {g : Chart (m.pad r) H} {g' : Chart (m'.pad r) H}
  (s : Mill.Agrees B m m') (e : Chart.Agrees B g g')
include s e

theorem dark_same (f : c.Fits B) :
    (dark T ρ g c).Same (dark T ρ g' c) := by
  have d : ArrowEq ((m.pad r).cell c).d ((m'.pad r).cell c).d := by
    rw [e.ambient.cell f]; exact .rfl
  exact tar_same T ρ (congrArg (fun x => x.col) (s.cell f)) (padCol_same r s f) (e.col f)
    ((d.map H.toAF).seq (e.row f).down)

theorem gem_same (f : c.Fits B) :
    (gem T ρ g c).Same (gem T ρ g' c) := by
  obtain ⟨A, G⟩ := c
  unfold gem
  split
  · next h =>
      change G = ∅ at h
      cases h
      exact plain_same g e f
  · exact dark_same T ρ s e f

theorem enamel_same : Chart.Agrees B (enamel T ρ g) (enamel T ρ g') :=
  ⟨e.ambient, e.base, fun f => gem_same T ρ s e f⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Fabric
