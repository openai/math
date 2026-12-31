module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Globe
public import OAI.NumberTheory.Langlands.AG.Stack
import OAI.NumberTheory.Langlands.AG.GD.Transform.EQCTransform

/-! # Writing invoices -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
open _root_.CategoryTheory AG Space Counter Battalion

universe u
variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  {C : City.{u} S σ T} {i j : C.Site}
open Dormant Site
variable {X : Space R.k}
  {m : Prop} {z : i.Q.Pixel} {L : ELine i.Q.gd}
  [Finite σ] [C.Wealthy]
  [CladAPI R.k] [DressAPI R.k] [EulerAPI R.k] [EngineAPI.{max 1 u} R.k]
  [ChartDimAPI R.k] [GD.FloorAPI R.k] [StampAPI] [AmpleAPI] [MistSprayAPI R.k]
  [WK.StackAPI R.k]

lemma from_refuge (h : z ≤ i.cap)
    {N : Node R.k} (u : (i.spot z).Map N) {M : ELine N.gd}
    (r : GD.Refuge u.map) (p : r.Polar M) (s : Seed m i L)
    (e : (L.pull z.map).sheaf ≅ (M.pull u.map).sheaf)
    (x : N.K) : Ask m z (u.kPull x) := by
  obtain ⟨P,a,⟨l⟩⟩ := p
  let g := r.map.trans r.r.forget
  let t := r.agrees.some
  have b : Set.univ ⊆ (i.spot z).cap := fun _ _ => h (z.mem _)
  obtain ⟨y,v⟩ := (WK.StackAPI.restrict _ r.r.cover (t:=Set.univ) (s:=Set.univ) rfl).2
    (WK.pullG r.r.map (Set.subset_univ _) x)
  change WK.pullG r.r.forget _ y = _ at v
  suffices k : WK.pullG g b y = u.kPull x from k ▸
    globe r.pqp a s h g
      (e ≪≫ (t.iso.app M.sheaf).symm ≪≫ (EQC.pull r.map).mapIso l.symm) y
  erw [WK.pullG_trans _ _ b (Set.subset_univ _),v]
  have m : ptMap (r.via ≫ r.r.tgt) ⁻¹' N.cap ⊆ (i.spot z).cap := fun _ _ => b trivial
  erw [← WK.pullG_trans _ _ _ _ m, WK.pullG_eq t _ u.sub]
  rfl

lemma Seed.cover (s : Seed m i L) (h : z ≤ i.cap)
    (x : (i.spot z).K) : Ask m z x := by
  obtain ⟨j,f,w,l⟩ := s.1.warm
  let t := f.pixel z
  have g : t ≤ j.cap := (Set.preimage_mono h).trans f.eye.sub
  obtain ⟨r,p⟩ := w.portal (z:=z) le_rfl (GD.refl _) t.reduced (fun y => g (t.mem _))
  exact Ask.after f
    (from_refuge g (f.focus le_rfl) r p (s.warm f l) (.refl _) x)

theorem Seed.ask (s : Seed m i L) (x : (i.spot z).K) : Ask m z x := by
  let w : Plot i := ⟨m,z,z ⊓ i.cap,inf_le_right⟩
  exact Ask.patch (w:=w) inf_le_left (Plot.dark_hit (w:=w) le_rfl s x)
    (s.cover w.sub _)

set_option backward.isDefEq.respectTransparency.types false in
theorem ask_free (z : i.Q.Pixel) (x : (i.spot z).K) : Ask False z x := by
  obtain ⟨L,b,v,h⟩ := Wealthy.lights i.2
  exact Seed.ask (L:=L) ⟨b,v,by simp [pocket],h⟩ _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
