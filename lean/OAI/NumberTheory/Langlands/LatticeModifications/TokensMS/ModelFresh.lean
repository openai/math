module

public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress
public import OAI.NumberTheory.Langlands.LatticeModifications.Fire.Fire
public import OAI.NumberTheory.Langlands.SemiRotor
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.TensorFunctorComposition

/-!
# Transport for rank-model freshness

Applies to any spigot (e.g., with a parameter encoding a whole row).
See TokensMS for interpreting freshness.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TokensMS

open CategoryTheory.Langlands

open scoped Ac

private theorem image
    {N C : Ac.{0}} [Tensor N] [Tensor C]
    (F : STFun N C) {r r'} (hr : ∀ X, r' (F X) = r X)
    {Y : N} {v : Spigot Y} (h : Fire.Open r v) :
    Fire.Open r' (v.map F) := by
  obtain ⟨V,w,f,⟨g,hg⟩,hw,rfl⟩ := h
  refine ⟨_,w.map F,F.map f,⟨F.map g,?_⟩,hw.map F hr,?_⟩
  · rw [← F.map_seq, hg, F.map_aid]
  · dsimp only [Spigot.post, Spigot.map]
    congr 1
    apply (F.mul Y w.carrier).hom_isIso.cancel_right.mp
    simp only [F.mul_nat_right, Mor.seq_assoc, IsoA.inv_hom_seq, IsoA.inv_hom, Mor.seq_aid,
      ← F.map_seq]

open Couture

variable {Ω : Store.{0}} {book : ChartBook Ω} {K : Ac.{0}} [Tensor K] {W : WireSys K}
  {M : PackOn book K} (d : RankDress W M)

theorem modelOpen
    {Y : d.armor.B.N} {v : Spigot Y} (h : Fire.Open d.armor.B.rank v) :
    Fire.Open (len _) (v.map d.m.wire.contract.toSTFun) :=
  image _ (fun _ => (d.console.rank_eq _).symm) h

theorem modelLinear : QLinear d.m.cat := by
  constructor
  intro X n hn
  apply d.console.faithful.of_map_isIso
  let F := d.console.w.F
  have e : F.map (n • aid X) = n • F.map (aid X) :=
    map_nsmul (F.mapHom _ _) _ _
  rw [e, F.map_aid]
  exact QLinear.isIso_nsmul_aid _ _ hn

theorem modelSpec :
    (ActionA.regular d.m.cat).semi.RotorSpec (len _) (len _) := by
  apply ActionA.RotorSpec.semi
  let l := len d.m.cat
  exact
    { rank := ⟨l.nonneg, fun e => l.iso e, l.bip, len_tObj⟩
      coherent := ActionA.regular_coherent _
      right_exact := fun Y => tRight_exact Y
      len := fun X Y => len_tObj X Y }

end OAI.NumberTheory.Langlands.LatticeModifications.TokensMS
