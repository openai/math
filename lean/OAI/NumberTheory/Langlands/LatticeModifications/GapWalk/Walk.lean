module

public import OAI.NumberTheory.Langlands.LatticeModifications.GapWalk.ABI
public import OAI.NumberTheory.Langlands.LatticeModifications.EyeYear.Twinkle
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareBase
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.GapTile
import OAI.NumberTheory.Langlands.LatticeModifications.Walker
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Walk
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Mates

/-!
# Gap through a walk

For deck inclusion, raw-receipt overlap moves the gap,
and Twinkle gives independence at fixed width.
Then use chamber movement as in YTravel (root gap)
with the XP oath to pay inclusions.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.GapWalk

open _root_.CategoryTheory DG Lab Probe
open Supply PIT Emission XP Oriel
open scoped Ac

set_option autoImplicit false

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {U : UFrame I} {x : Years K T}
  {p : x.Buttons} {s : ℕ → ℕ} {A : T.Patch} {t : Narrow x}
  {g F : Face} {a : ℚ} {β : TempoBand U} {c : Seal.Mode}
  {m n r : T.Records}

open EyeYear Travel Filter

local notation "E" => Preserves t p s g a c
local notation "G(" m "," w "," y ")" => gap x U p s c g m w (paint t g a y m)

variable {i : (x.venue U c g m).C ⟶ (x.venue U c g n).C}
  {j : (x.venue U c g n).C ⟶ (x.venue U c g r).C}

lemma Preserves.comp (h : E i) (k : E j)
    (b : t.Backed U g a n p s) : E (i ≫ j) := by
  intro w v u z e y hy χ hc
  obtain ⟨w',q,o⟩ := ordinary_seed b (g.pack (width w))
  have a' : g.supports (width w) := w.1.property.width.supports
  have d : width w = width w' := (q.trans a'.extend_pack).symm
  change G(m,w,y) ((i ≫ j).pull χ) = _
  rw [hc.pull_comp]
  exact (h u o d hy (hc.pull j)).trans (k o z (d.symm.trans e) hy hc)

lemma Preserves.symm [IsIso i] (h : E i) : E (inv i) := by
  intro w v u z e y hy χ hc
  refine (h z u e.symm hy (hc.pull (inv i))).symm.trans ?_
  change G(m,v,y) (i.pull _) = _
  rw [← hc.pull_comp,IsIso.hom_inv_id,hc.pull_id]

variable [WhAPI] [BureauAPI] [Atlas] [SnapLaw]

private lemma change_seed (b : t.Backed U g a m p s) (up : c.up)
    {w v : seat x U g m} (u : Ordinary w) (z : Ordinary v) (e : width w = width v)
    {y} (hy : 0 ≤ y) {χ} (hc : IsCharge (C := (x.venue U c g m).C.triCat) χ) :
    G(m,w,y) χ = G(m,v,y) χ := by
  obtain ⟨i,d⟩ := (Atlas.paid b).twinkle b.choose_spec.age up e
    ((rate_one u).trans (rate_one z).symm)
  obtain ⟨_,_,l⟩ := WhAPI.exists_record b up c w _ hy
  obtain ⟨_,_,r⟩ := WhAPI.exists_record b up c v _ hy
  obtain ⟨j,-⟩ := d l r
  exact ((l.carve b).gap_eq hc).trans
    ((congrArg₂ _ (hc.iso j) (hc.iso i)).trans ((r.carve b).gap_eq hc).symm)

private lemma keeps_id (b : t.Backed U g a m p s) (up : c.up) :
    Preserves t p s g a c (U := U) (m := m) (n := m) (𝟙 _) := by
  intro w v u z e y hy χ hc
  change G(m,w,y) (DMap.pull (𝟙 _) χ) = _
  rw [hc.pull_id]
  exact change_seed b up u z e hy hc

variable [TileAPI] [DayLaw] [BookLaw] [SealLaw]

private lemma keeps_incl (b : Boost U p s g a t m n 1) (up : c.up) :
    E ((bareDepot K c).incl U x g m n) := by
  intro w v u z e y hy χ hc
  have st := b.toIncl.admission c
  have pt := st.points
  rw [(x.stage U).cast_eq c st.includes] at pt
  let w' := (st.includes.seeds g.plainHead.eff).obj w
  have o : Ordinary w' := u
  have left : BackedPaint U p s g m (paint t g a y m) := ⟨_,_,_,hy,b.left,rfl⟩
  have right : BackedPaint U p s g n (paint t g a y n) := ⟨_,_,_,hy,b.right,rfl⟩
  have h := gap_tile b.aug st.admits up up st.includes pt left right
    ⟨_,.refl _,b.aligns.mono fun _ q A => q.heq y false A⟩ w hc 1
  rw [DMap.collect_one, inv_one, one_smul] at h
  exact h.trans (change_seed b.right up o z e hy hc)

variable [Theme.GrowLaw] [BareLaw]

theorem proven (h : x.Ground β p s A g F) (o : Oath β p s A g F a t) (up : c.up) :
    Rule t β p s A g F a c := by
  let D := bareDepot K c
  have inc {d e m n} (hd : Stand β p s A g F d m) (he : Stand β p s A g F e n)
      (sub : d ⊆ e) (agr : Theme.Agree d m n) (k : x.Incl U p s g m n 1) :
      E (D.incl U x g m n) :=
    keeps_incl ⟨k,o.backed hd,o.backed he,o.aligns hd he sub agr k⟩ up
  refine ⟨?_, inc⟩
  intro i j l r le
  have law := (bareLaw K c).toBasicLaw
  have tr := h.tracks law
  suffices t.Backed U g a i.data p s ∧ t.Backed U g a j.data p s ∧
      E (D.walk x A g F i j) by
    rcases this with ⟨_,_,k⟩
    exact @k
  refine Tram.Road.rec (motive := fun i j f _ =>
    t.Backed U g a i.data p s ∧ t.Backed U g a j.data p s ∧ E f)
    (edge := ?_) (refl := ?_) (symm := ?_) (trans := ?_)
    (tr.road l r le)
  · intro i j m k
    have v₁ := Oath.stand h k.src
    have v₂ := Oath.stand h k.tgt
    have v := Oath.stand h k.station
    refine ⟨o.backed v₁, o.backed v₂, ?_⟩
    have f := h.step law k
    have l₁ := @inc _ _ _ _ v₁ v k.inc₁.deck k.inc₁.agree f.left
    have l₂ := @inc _ _ _ _ v₂ v k.inc₂.deck k.inc₂.agree f.right
    have : IsIso (D.incl U x g j.data m) := f.iso
    have eq : D.walk x A g F i j ≫ D.incl U x g j.data m = D.incl U x g i.data m :=
      f.eq
    have walk : (bareDepot K c).walk x A g F i j =
        D.incl U x g i.data m ≫ inv (D.incl U x g j.data m) := by
      rw [← eq,Category.assoc,IsIso.hom_inv_id,Category.comp_id]
    rw [← tr.edge k, walk]
    intro _ _
    exact l₁.comp l₂.symm (o.backed v)
  · intro i vi
    have b := o.backed (Oath.stand h vi)
    exact ⟨b,b,keeps_id b up⟩
  · rintro i j f _ _ _ ⟨u,v,q⟩
    exact ⟨v,u,q.symm⟩
  · rintro i j k f g _ _ ⟨u,v,q⟩ ⟨_,w,b⟩
    exact ⟨u,w,q.comp b v⟩

end OAI.NumberTheory.Langlands.LatticeModifications.GapWalk
