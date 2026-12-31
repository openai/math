module

public import OAI.NumberTheory.Langlands.LatticeModifications.Facing
public import OAI.NumberTheory.Langlands.LatticeModifications.Glaze
public import OAI.NumberTheory.Langlands.LatticeModifications.VendorVault
import OAI.NumberTheory.Langlands.LatticeModifications.Safe
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# The smaller signed wires agree even on the chosen embedding in ambient parameters
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Dust Supply Emission PIT
open scoped Ac

namespace Dust.Chart

variable {K N : Ac.{0}} [Tensor K] [Tensor N]
  {m : Mill K Badge} {G : TFun K N} {B : Badges}
  {u v : Chart m G}

/-- If the page splittings agree, so do the signed embeddings.
No comparison of the *signed* splittings needed. -/
lemma Hemmed.stow (h : Hemmed u v B)
    (hb : ∀ A ⊆ B, u.baseHem v A ≫ₐ (v.base A).up = (u.base A).up)
    {c : Cell Badge} (hc : c.Fits B) :
    u.hem v c ≫ₐ v.stow c = u.stow c := by
  have hm : u.termHem v c.A c.G ≫ₐ (v.term c.A c.G).up = (u.term c.A c.G).up := by
    change u.baseHem v c.A ▷ₐ _ ≫ₐ (v.base c.A).up ▷ₐ _ ≫ₐ (G.mul ..).hom = _
    erw [← Mor.seq_assoc, ← wr_seq, hb _ hc.sub]; rfl
  erw [Chart.stow, ← Mor.seq_assoc, h.inc hc, Mor.seq_assoc]
  have hg :
      bipro.map (fun _ : Bits c.G => u.termHem v c.A c.G) ≫ₐ (v.col c).up =
        (u.col c).up := by
    change _ ≫ₐ bipro.map _ ≫ₐ (G.biproIso _).inv = _
    erw [← Mor.seq_assoc, bipro.map_seq_map]
    exact congrArg (fun z => bipro.map (fun _ : Bits c.G => z) ≫ₐ
      (G.biproIso (fun _ => m.term c.A c.G)).inv) hm
  erw [hg]

end Dust.Chart

namespace Costume.Hemmed

private lemma comparable {C : Ac} {X Y Z : C} [Abel C]
    {p : Mor X Y} {q : Mor X Z} {a : Mor Y X} {b : Mor Z X}
    (sa : a ≫ₐ p = aid _) (sb : b ≫ₐ q = aid _)
    (t : q ≫ₐ b ≫ₐ p = p)
    (le : a.range ≤ b.range ∨ b.range ≤ a.range) :
    (a ≫ₐ q) ≫ₐ b = a := by
  rcases le with ab | ba
  · rw [Mor.seq_assoc]
    apply Mor.ext
    intro x
    obtain ⟨y,e⟩ := Mor.range_le_iff.mp ab x
    rw [Mor.seq_apply, ← e, ← Mor.seq_apply, ← Mor.seq_assoc, sb, Mor.aid_seq]
  · have bx : b ≫ₐ p ≫ₐ a = b := by
      apply Mor.ext
      intro x
      obtain ⟨y,e⟩ := Mor.range_le_iff.mp ba x
      rw [Mor.seq_apply, ← e, ← Mor.seq_apply, ← Mor.seq_assoc, sa, Mor.aid_seq]
    rw [← bx, ← Mor.seq_assoc, ← Mor.seq_assoc, Mor.seq_assoc a q, Mor.seq_assoc a,
      Mor.seq_assoc q, t, sa, Mor.aid_seq]

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {g : E.Glaze}
  {S T : Script} {x : Costume E S} {y : x.Facing T} {m : S.Record} {n : T.Plan}
  (h : x.Hemmed y m n)
  (hx : x.Shiny g) (hy : (x.faceWith y).Shiny g)
  (sm : m.Sound) (sn : (m.recite n).Sound)

include h hx hy sm sn

lemma up (A : Badges) (a : A ⊆ m.tray.badges) :
    (x.chart m).baseHem (y (m.recite n)) A ≫ₐ ((y (m.recite n)).base A).up =
      ((x.chart m).base A).up := by
  apply x.a.joint
  intro v
  erw [Chart.baseHem, AF.map_seq, AF.map_seq]
  refine comparable (p := (x.eye v).eval.map ((x.chart m).π A)) ?_ ?_ ?_ ?_
  · erw [← AF.map_seq, h.fst.quotient.split a, AF.map_aid]; rfl
  · erw [← AF.map_seq, h.snd.quotient.split a, AF.map_aid]
  · erw [← AF.map_seq, ← AF.map_seq, h.base₂ a]
  · obtain ⟨_, f, f1, f2⟩ := hx.positive m A sm a
    obtain ⟨_, t, t1, t2⟩ := hy.positive (m.recite n) A sn a
    erw [f2 v, t2 v]
    rcases (g.pages m.tray A).comparable f1 t1 with ⟨a,rfl⟩|⟨a,rfl⟩
    · left; erw [AF.map_seq, AF.map_seq]; exact Mor.range_seq_le ..
    · right; erw [AF.map_seq, AF.map_seq]; exact Mor.range_seq_le ..

variable [ChartKit]

lemma deposit (d : Grade) :
    (x.embroidery y m n).app d ≫ₐ (x.faceWith y).deposit (m.recite n) m.tray d =
      x.deposit m m.tray d := by
  have sx := hx.toReady.safe sm
  have sy := hy.toReady.safe sn
  by_cases hg : IsDeg m.tray.kit.tokens d
  · obtain ⟨A,a,rfl⟩ := hg
    refine (((h.entry sm.names a).seq (sy.deposit a)).trans ?_).eq
    erw [h.stow (h.up hx hy sm sn) (sm.names.fits a)]
    exact (sx.deposit a).symm
  · have z : IsZeroA ((x.gear m).v d) := by rw [sx.focused d hg]; exact .zero _
    exact (z.eq_from _).trans (z.eq_from _).symm

lemma lift {c d : Atom K Grade} (f : x.entry m c d) :
    (x.faceWith y).lift (m.recite n) m.tray c d ((x.embroidery y m n).ent f) =
      x.lift m m.tray c d f := by
  erw [Costume.lift, Filament.arr_car, Mor.seq_assoc, ← AF.map_seq, ← Mor.seq_assoc (_ ◁ₐ _),
    ← wl_seq, h.deposit hx hy sm sn]; rfl

end Costume.Hemmed
end OAI.NumberTheory.Langlands.LatticeModifications
