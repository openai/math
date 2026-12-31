module
public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Wage.ABI
public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Season
import OAI.NumberTheory.Langlands.LatticeModifications.RiderProof

/-! # Especially loose readings (LL): warrants via gilt edges -/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Wage

open _root_.CategoryTheory DG Emission PIT Supply Filter FullTest Licence
section

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {P : Bonus.Port K T} {s : ℕ → ℕ} {π : (I → Tokens) → Prop}
  {c : Seal.Mode} {e : P.Extension} {z : P.Sibling c e} {Y : Mint P.heart}
  {R : P.Rider s π z}

private theorem pad (h : Chords P) (i : P.VL) :
    ∃ j : P.V, ∃ f : P.EdgeL i (P.inclL.obj j), Gilt P f := by
  obtain ⟨v,f,g,_⟩ := h.finite Unit Empty (fun _ => i) Empty.elim Empty.elim Empty.elim
  exact ⟨v (), f (), g ()⟩

private theorem ordinary {i j} (f : P.EdgeL i j) (g : Gilt P f) :
    UnitLimit P i ↔ UnitLimit P j := by
  apply tendsto_congr'
  apply g.foil.mono
  intro t h
  have H : weight P.M i.val.box t = weight P.M j.val.box t :=
    (h (P.v.mask t)).heft_eq
  simpa only [Grain.box, weight_word] using H

attribute [local irreducible] DMap.h
set_option backward.isDefEq.lazyProjDelta false -- control defeq costs on nested categories

/-! ### Strict seed, seen as loose -/

/-- Keep the same viewer. On strict seeds its frames compose with the
Rider alignment to give frames for the strict generators. -/
private abbrev restrict (R : P.Rider s π z) (w : watchLL R Y) : watchL P s Y π z :=
  ⟨w.view, w.display, (w.pre P.inclL).frame.ofIso
     (Graph.Rep.isoPost (Graph.Rep.isoPost R.link.symm _) _)⟩

private theorem twist {S : RollSheet P} {Q} {u}
    (F : room P c ⥤ Y.metal.C.Obj)
    {A B} (γ : A ≅ B) {X} (f : X ⟶ A) (fr) :
    Shows P Y S Q u (F.map f) fr ↔
      Shows P Y S Q u (F.map (f ≫ γ.hom)) (F.map γ.inv ≫ fr) := by
  unfold Shows
  rw [Category.assoc, ← Category.assoc (F.map (f ≫ _)), ← Functor.map_comp,
    Category.assoc, γ.hom_inv_id, Category.comp_id]

private theorem ample (p : PairLL P s π) (w : watchLL R Y)
    (i : P.VL) : (readerLL R w i).Ample :=
  fun x h => .of_loose (p.glint i x h)

private theorem strict (p : PairLL P s π) (d : Desk P s) (cash : Cashier P s)
    (R : P.Rider s π z) (a : (stock P π).Arsenal s) (cert : e.Certified)
    (j : P.V) {Y} (w : watchLL R Y) (y : Y.Good 1) :
    (readerLL R w (P.inclL.obj j)).Warranted (P.key j) (anchorLL R j) := by
  have v := (cash.loose (restrict R w) j y a cert).1
  have m := ample p w (P.inclL.obj j)
  refine ⟨⟨fun x h => d.ticket (m x h), v.viable, v.inside, v.issue, ?_⟩, m⟩
  intro x h u
  -- Same receipt: only box matters, the year label in the tag may change.
  obtain ⟨e,h₁,h₂,h₃,h₄⟩ := v.link x h ⟨u.ok, u.r, u.valid⟩
  refine ⟨e,h₁,h₂,h₃, ?_⟩
  intro A Q sq tk X f
  have k := h₄ A Q sq tk (f ≫ (anchorLL R j).hom)
  rw [Iso.refl_hom, Category.comp_id] at k
  refine Iff.trans ?_ k
  exact twist (u := u) (w.seen x) (anchorLL R j) f _

/-! ### Travel along gilt -/

/-- The positive frame gives compatibility for every arrow, and the
multiplier on the stamp is a Foil, so actual receipt wages for a paid fee
are identified. -/
private theorem follow (p : PairLL P s π) (d : Desk P s)
    (w : watchLL R Y) {i j} (f : P.EdgeL i j) (g : Gilt P f)
    {x : (stock P π).PacketL}
    (q : (readerLL R w i).qty x = (readerLL R w j).qty x)
    {h k u v Q} (pd : Paid P true ((readerLL R w i).qty x) Q)
    {X} (a : X ⟶ R.seeds.obj i) :
    (readerLL R w i).Reads x h u Q a ↔
      (readerLL R w j).Reads x k v Q (a ≫ R.seeds.map f) := by
  obtain ⟨b,c,l⟩ := d.foil (ample p w i x h) (ample p w j x k) q
    (p.acts f g x h k).1
  have square :
      (w.seen x).map (R.seeds.map f) ≫ (w.iso j x k).hom =
      (w.iso i x h).hom ≫ Y.up.map b.hom := by
    rw [← l]
    exact w.frame.naturality f x h k
  refine d.same c pd ?_ u v
  change Oriel.Same
    ((w.seen x).map a ≫ (w.iso i x h).hom ≫ Y.up.map b.hom)
    ((w.seen x).map (a ≫ R.seeds.map f) ≫ (w.iso j x k).hom)
  erw [← square, Functor.map_comp, Category.assoc]
  exact .refl _

private theorem transfer (p : PairLL P s π) (d : Desk P s) (wh : Weather P)
    (w : watchLL R Y) {i j} (f : P.EdgeL i j) (g : Gilt P f) [IsIso (R.seeds.map f)]
    {t} {δ : R.seeds.obj j ≅ gen P c t} (warrant : (readerLL R w j).Warranted t δ) :
    (readerLL R w i).Warranted t (asIso (R.seeds.map f) ≪≫ δ) := by
  have m := ample p w i
  have r := warrant.1
  refine ⟨⟨fun x h => d.ticket (m x h), ?_, inside p i, r.issue, ?_⟩, m⟩
  · intro y hy
    obtain ⟨x,widen,live,one⟩ := viable p i y hy
    exact ⟨Stock.wider x, widen, live, one⟩
  · intro x h u
    have k := p.forwards f g x h
    obtain ⟨v⟩ := r.ticket x k
    obtain ⟨e,h₁,h₂,h₃,h₄⟩ := r.link x k v
    have q : (readerLL R w i).qty x = (readerLL R w j).qty x :=
      (widthL i _).trans ((congrArg (· + _) g.width).trans (widthL j _).symm)
    refine ⟨e,h₁.trans q.symm,h₂,h₃, ?_⟩
    intro A Q sq tk X a
    have l := h₄ A Q (q ▸ sq) (q ▸ tk) (a ≫ R.seeds.map f)
    rw [Category.assoc] at l
    exact (follow p d w f g q (wh.loose tk) a).trans l

end

public theorem vendorLaw [CanvasLaw] [PaintLawLL] [DeskLaw] [WeatherLaw] [CashierLaw] :
    VendorLaw := by
  constructor
  intro I K _ T _ P _ s _ age
  obtain ⟨ch,ll⟩ := PaintLawLL.launch P age
  have d := DeskLaw.desk P age
  have wh := WeatherLaw.weather P ⟨_,_,_,age⟩
  have cash := CashierLaw.cashier P age
  refine ⟨pad ch, ordinary, ?_, fun R a h => strict (ll _ a) d cash R a h⟩
  intro π c e z R a h i j f g
  have p := ll _ a
  have := R.gilt_iso p f g
  exact ⟨asIso (R.seeds.map f) ≪≫ anchorLL R j, rfl, fun w y =>
    transfer p d wh w f g (strict p d cash R a h j w y)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Wage
