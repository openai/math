module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Drift
public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Path
import OAI.NumberTheory.Langlands.ULPlan.Eventually

/-!
# Pair motion is compatible with the watt path
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen
open PIT Sponge Filter Bench
open scoped Ac

variable {I : Type} {M : Machine I} {U : UFrame I} [Serre.Available.{0}]
  {p : Lamps M} {h : Hearth U p} (w : h.setting.Watts)
  {X Y Z X' Z' : Batch M.N}


abbrev fire (h : Hearth U p) (hx : Fits U p X) := h.setting.see (wick h hx)

def flicker (hx : Fits U p X) (hy : Fits U p Y) (hz : Fits U p Z) (q : Pattern M X Y Z) :
    Mor (w.stage (fire h hx) (wick h hy)) (dish U p Z) :=
  (w.zip _ _).hom ≫ₐ (plan U p).map _ (fire h hz) (q.hit p) ≫ₐ (peek h hz).inv

variable (hx : Fits U p X) (hy : Fits U p Y) (hz : Fits U p Z)
    (hx' : Fits U p X') (hz' : Fits U p Z')

theorem peek_naturality (h : Hearth U p)
    (f : ∀ i, Mor (glow p X i) (glow p X' i)) :
    (plan U p).totalMap _ _ f ≫ₐ (peek h hx').hom =
    (peek h hx).hom ≫ₐ (plan U p).map _ (fire h hx') f :=
  (plan U p).totalMap_hom _ _ hx hx' _

theorem flicker_square (q : Pattern M X Y Z) (q' : Pattern M X' Y Z')
    (f : ∀ i, Mor (glow p X i) (glow p X' i))
    (g : ∀ i, Mor (glow p Z i) (glow p Z' i))
    (sq : ∀ᶠ i in U.f, q.hit p i ≫ₐ g i = (p i).eye.active.wr (f i) _ ≫ₐ q'.hit p i) :
    (w.stage.right (wick h hy)).map ((plan U p).map _ _ f) ≫ₐ flicker w hx' hy hz' q' =
      flicker w hx hy hz q ≫ₐ (plan U p).totalMap _ _ g := by
  apply (peek h hz').hom_isIso.cancel_right.mp
  simp only [flicker, Mor.seq_assoc, peek_naturality hz hz', IsoA.inv_hom_seq,
    IsoA.inv_hom, Mor.seq_aid]
  have e : (w.stage.right (wick h hy)).map ((plan U p).map (fire h hx) (fire h hx') f) =
      (w.right (wick h hy)).map ((plan U p).map (fire h hx) (fire h hx') f) :=
    w.stage_aid _ _
  erw [e, w.right_map]
  unfold Setting.Watts.zip ULPlan.iso
  dsimp only
  repeat erw [← (plan U p).map_seq]
  apply (plan U p).map_congr_ae
  filter_upwards [sq] with i hi
  rw [hi, ← Mor.seq_assoc]
  rw [← Mor.seq_assoc]
  exact congrArg (· ≫ₐ q'.hit p i) ((w i).wr (X := M.value X i) (Y := M.value X' i)
    (f i) (M.value Y i))

lemma changes_flicker {q : Pattern M X Y Z} {q' : Pattern M X' Y Z'}
    {b} (d : ChangesX U p q q' b) :
    ∃ f : IsoA (fire h hx) (fire h hx'),
      (w.stage.right (wick h hy)).map f.hom ≫ₐ flicker w hx' hy hz' q' =
        flicker w hx hy hz q ≫ₐ b.hom := by
  induction d with
  | edge _ _ e =>
    obtain ⟨f,g,i,hg,sq⟩ := e
    have j : ((plan U p).map (fire h hx) (fire h hx') f).IsIso := by
      have a := (peek h hx).inv_isIso.seq (i.seq (peek h hx').hom_isIso)
      rwa [peek_naturality hx hx', IsoA.inv_hom_seq] at a
    exact ⟨j.iso,by rw [← hg]; exact flicker_square w hx hy hz hx' hz' _ _ f g sq⟩
  | symm d ih =>
    obtain ⟨f,e⟩ := ih hx' hz' hx hz
    refine ⟨f.symm,?_⟩
    rename_i b'
    apply b'.hom_isIso.cancel_right.mp
    rw [Mor.seq_assoc,← e, ← Mor.seq_assoc, ← AF.map_seq,IsoA.symm_hom, IsoA.inv_hom,
      AF.map_aid,Mor.aid_seq,Mor.seq_assoc,IsoA.symm_hom,IsoA.inv_hom,Mor.seq_aid]
  | trans d₁ d₂ i j =>
    obtain ⟨f,e⟩ := i hx hz d₁.ends.2.fit d₁.ends.2.fitZ
    obtain ⟨g,e'⟩ := j d₁.ends.2.fit d₁.ends.2.fitZ hx' hz'
    refine ⟨f.trans g,?_⟩
    rw [IsoA.trans_hom,AF.map_seq,Mor.seq_assoc,e',← Mor.seq_assoc,e,Mor.seq_assoc]; rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
