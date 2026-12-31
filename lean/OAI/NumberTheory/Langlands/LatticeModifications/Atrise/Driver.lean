module

public import OAI.NumberTheory.Langlands.LatticeModifications.Atrise.ABI
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrise.Bundle
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrise.Meter
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrise.Score
import OAI.NumberTheory.Langlands.LatticeModifications.SlotMult
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Digest
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge

/-!
# Horizontal activation on Pearl slots

The receipt feeds the fused meter at Year; resonance clears.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Atrise
open Pair Illum Couture Stereo Supply PIT Cuisine Filter
open scoped Ac

private theorem fuseCell_map
    {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}
    [Serre.Available.{0}]
    (x y z : Slate f U m) (c : Tape (f.press m) (x.box.mul y.box) z.box)
    (i : I) :
    let M := f.press m
    ∀ (u : Mor (M.wire i ((x.box i).mul (y.box i))) (M.wire i (z.box i))),
      c.map (f.lamp m) i = (f.lamp m i).eval.map u →
      fuseCell x y z c i = f.W.F.map
        (realize f.t.contract (M.mult i (x.box i) (y.box i) ≫ₐ u)) := by
  intro M u e
  rw [fuseCell,e,realize,AF.map_seq, ← AF.map_seq (f.lamp m i).eval]
  rfl

private theorem subface {A B C : Face} (g : A.Graft B C) {x y z : Tokens}
    (a : x.Fits A) (b : y.Fits B) (c : CatWords x y z) :
    z.onSlots A.slots = x := by
  rw [← c.eq]
  ext t
  rw [Tokens.mem_onSlots,Finset.mem_union]
  exact ⟨fun ⟨h,l⟩ => h.resolve_right fun m => Finset.disjoint_left.mp g.slots l (b.1 t m),
    fun h => ⟨.inl h,a.1 t h⟩⟩

section
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
  {Ω : Store.{0}} {book : ChartBook Ω} {M : PackOn book B.N.op} {g : Foundry B S}
  {X : WireSys B.N} [Reamp.{0}]
variable (h : Hallway M g) (d : RankDress X.op M)

variable [QLinear B.N.op]
variable {I : Type} {U : UFrame I} {t : Twin} {m : (h.globe d).records I}
    {u : ((h.globe d).years I).Buttons} {s : ℕ → ℕ}
variable [Lander.PrintedKit] [Serre.Available.{0}]

private theorem raw
    (a : Tide.Ready U u s t m)
    (runs : (register h d U t m).Runs)
    (x : Pearl (h.globe d) U m t.fx) (y : Pearl (h.globe d) U m t.fy)
    (G : t.fx.Graft t.fy t.face)
    (w : Interlaced t.face x y)
    {l r : ℕ}
    (order : (l = t.x ∧ r = t.y) ∨ (l = t.y ∧ r = t.x)) :
    let K := register h d U t m
    let z := joint x y G w a.xy
    let b := bundle x y G w a.xy
    ∀ (k : K.Issue z.toSticker),
      (∀ᶠ i in U.f, Slot.Tatted ((K.note l r z.toSticker i).unload S X (k i))) →
      ∀ᶠ i in U.f, ∃ p, d.console.w.F.sub p =
        (fuseCell x.slate y.slate z.slate b i).pull ((K.radio z.toBuoy).play k i) ∧
        RectApprox p 0 := by
  intro K z b k unit
  have e : ∀ᶠ i in U.f, CatWords (x.bag i) (y.bag i) (z.bag i) := splice_text x y G
  filter_upwards [runs.keyed,runs.sound,x.valid.focal.allowed.fits,y.valid.focal.allowed.fits,
    z.valid.focal.allowed.valid,z.valid.focal.plain,a.onTokens,a.split,e,unit] with
    i key sound hx hy sub plain on split cat un
  have paid : Paid (m i) (x.bag i) (y.bag i) (z.bag i) (k i) ∨
      Paid (m i) (y.bag i) (x.bag i) (z.bag i) (k i) := by
    have L : (z.bag i).onSlots {t.x} = x.bag i :=
      a.good.left ▸ subface G hx hy cat
    have R : (z.bag i).onSlots {t.y} = y.bag i :=
      a.good.right ▸ subface G.symm hy hx cat.symm
    rw [← L,← R]
    rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl un
    · exact .inr un
  obtain ⟨v,iv,fv,cv⟩ := bundle_year x y G w a.xy i cat
  let T := (h.globe d).press m
  have mul : (T.mult i (x.slate.box i) (y.slate.box i)).IsIso :=
    T.mult_isIso i (Graded.soloSlot on split) G.slots
      (fun _ => Grade.stays_deg.mpr hx.slots) (fun _ => Grade.stays_deg.mpr hy.slots)
  rw [fuseCell_map x.slate y.slate z.slate b i v fv]
  exact price h d (U := x.aux i) (V := y.aux i)
    runs.ready key sound cat sub plain paid
    (T.mult i (x.slate.box i) (y.slate.box i) ≫ₐ v) (mul.seq iv) cv

end

theorem rector [Lander.PrintedKit] : RectorAPI where
  punch := by
    intro F _ _ B S Ω book M g X _ _ _ _ _ h d I U t m p s r hi fee μ k P
      ready good order backs bought trade x y high w v q eq
    have G : t.fx.Graft t.fy t.face := ⟨by simp [ready.good.left,ready.good.right,ready.good.ne],rfl⟩
    let K := register h d U t m
    let z := joint x y G w ready.xy
    let b := bundle x y G w ready.xy
    have wide : hi z.fare := high
    choose tickets reads cash using trade z.toSticker ⟨wide,z.valid.focal⟩
    have voice := bought.voices z.toBuoy wide z.valid tickets reads v
    obtain ⟨_,cal,-⟩ := ready.xy.calories
    let played := fun j => (K.radio z.toBuoy).play (tickets j)
    refine fused x.slate y.slate z.slate b (cal.holds w) played
      (fun j => raw h d ready bought.runs x y G w order _ (cash j))
      (v := v) (q := k.k z.toBuoy v) voice ?_
    erw [fusion,Mor.seq_pull]
    have ink : k.k z.toBuoy v = r.k (x.fare+y.fare) z.slate.box v :=
      backs z.toBuoy z.valid wide v
    rw [ink,bundle_buy x y G w ready.xy good high v]
    exact eq

end OAI.NumberTheory.Langlands.LatticeModifications.Atrise
