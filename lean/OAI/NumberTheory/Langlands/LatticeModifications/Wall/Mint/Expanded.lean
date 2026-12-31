module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Rivet.Tree
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Rive.Furnish

/-! # Vertical price intervals -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Rivet
open _root_.CategoryTheory AG Space Node.Rive Counter Battalion

universe u
variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  {C : City.{u} S σ T} {i j : C.Site}

lemma vent_exp (D : Desk) (n) (x) (d) :
    expPart n x - expPart n (x + -D.v d) ∈ D.vertical := by
  simp only [expPart,map_add,map_neg,← smul_sub]
  refine (D.vertical.restrictScalars ℚ).smul_mem _ ?_
  change D.deriv x ^ n - (D.deriv x + -D.deriv (D.v d)) ^ n ∈ D.vertical
  rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_pow,map_pow,map_add,map_neg]
  have : Ideal.Quotient.mk D.vertical (D.deriv (D.v d)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self _))
  rw [this,neg_zero,add_zero,sub_self]

/-- A fee d, specializing in support and EPicR. -/
def Green (i : C.Site) (s : EStamp i.Q.gd) :=
  ∃ d, i.Q.extent d = s.supp ∧ i.Q.H (-i.Q.v d) = EPicR.cls s.L

lemma Green.fits {s} (h : Green i s) : Fits (i := i) ⊤ s.L :=
  let ⟨_,_,e⟩ := h; ⟨_, Submodule.mem_top, e⟩

/-- Sum of twisted vertical-price Koszul classes. -/
inductive Acid (i : C.Site) : i.view.K → Prop
  | zero : Acid i 0
  | add {x y} : Acid i x → Acid i y → Acid i (x+y)
  | smul {x} : Acid i x → ∀ p : ℚ, Acid i (p • x)
  | atom {s} (h : Green i s) (u : s.supp ⊆ i.view.cap)
      {L} (a : Fits (i := i) ⊤ L) : Acid i (twist L (WK.koszE s u))

namespace Acid

variable {x y : i.view.K}

lemma twist_by {L} (h : Acid i x) (a : Fits (i := i) ⊤ L) :
    Acid i (twist L x) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | add _ _ g f => rw [map_add]; exact .add g f
  | smul _ _ g => rw [map_smul]; exact .smul g _
  | atom h u b => rw [← twist_twice]; exact .atom h u (a.mul b)

lemma sub (h : Acid i x) (g : Acid i y) : Acid i (x-y) := by
  simpa only [sub_eq_add_neg,neg_smul,one_smul] using h.add (g.smul (-1))

private lemma solo {k : Type} [Field k] {X : Node k} {D : Desk}
    {H : (D.ι → ℝ) →ₗ[ℝ] EPicR X.gd}
    {n} {p : D.ι → ℝ} {L} (d)
    {s : EStamp X.gd} (h : s.supp ⊆ X.cap)
    (r : H p = EPicR.cls L) (t : H (-D.v d) = EPicR.cls s.L) :
    ∃ b ∈ D.vertical, X.Match H n (twist L (WK.koszE s h)) b :=
  ⟨_,vent_exp _ n p d,.slice _ _ _ r.symm t.symm⟩

variable [Finite σ]

lemma get (h : Acid i x) (n) : ∃ p ∈ i.Q.desk.vertical, i.view.Match i.Q.H n x p := by
  induction h with
  | zero => exact ⟨_,i.Q.desk.vertical.zero_mem,.zero⟩
  | add _ _ k l =>
    obtain ⟨_,m,b⟩ := k
    obtain ⟨_,m',c⟩ := l
    exact ⟨_,i.Q.desk.vertical.add_mem m m',b.add c⟩
  | smul _ p k =>
    obtain ⟨_,m,b⟩ := k
    exact ⟨_, (i.Q.desk.vertical.restrictScalars ℚ).smul_mem _ m, b.smul p⟩
  | atom h u a =>
    obtain ⟨d,-,e⟩ := h
    obtain ⟨p,_,r⟩ := a.elim
    exact solo (D := i.Q.desk) (X := i.view) (H := i.Q.H) d u r e

end Acid
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Rivet

end

/-! # Paint a pixel with an exterior class -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Rive
open _root_.CategoryTheory AG Space

variable {k : Type} [Field k] {X Y Z : Node k}

variable (z : X.gd.Pixel)

/-- A larger carrier, still restricting into the cap on the pixel. -/
def coat : Set X.space.Pt := {x | z.set ⊆ X.cap ∨ x ∈ X.cap}

lemma coat_choices : coat z = X.cap ∨ coat z = Set.univ := by
  by_cases h : z.set ⊆ X.cap
  · exact .inr (Set.eq_univ_of_forall fun _ => Or.inl h)
  · exact .inl (by ext; simp [coat,h])

abbrev Paint := WK (coat z) X.gd.steps

lemma coat_cap : X.cap ⊆ coat z := fun _ h => .inr h

lemma coat_sub : z.set ∩ coat z ⊆ X.cap := fun _ h => Or.elim h.2 (fun f => f h.1) id

abbrev paint : Paint z →ₗ[ℚ] (lot z).K :=
  WK.pullG z.map (lot_pre (coat_sub z))

variable {z} {d : EStamp X.gd}

lemma coat_d (m : d.supp ⊆ z.set) : d.supp ∩ coat z ⊆ X.cap :=
  fun _ h => coat_sub z ⟨m h.1,h.2⟩

/-- Multiply by a Koszul class within the pixel, yielding a class in the cap. -/
abbrev fleck (m : d.supp ⊆ z.set) : Paint z →ₗ[ℚ] X.K :=
  WK.mul (coat_d m) (WK.koszE d .rfl)

abbrev layer (z : X.gd.Pixel) : X.K →ₗ[ℚ] Paint z :=
  WK.enlarge (coat_cap z)

lemma paint_layer (y : X.K) :
    paint z (layer z y) = (visit z).kPull y := by
  induction y using WK.inductionOn <;> simp [*]
  rw [Map.kPull,WK.pullG_of]
  rfl

lemma fleck_layer (m : d.supp ⊆ z.set) (y : X.K) :
    fleck m (layer z y) = y - twist d.L y := by
  have e : fleck m (layer z y) =
      WK.mul Set.inter_subset_right (WK.koszE d (Set.subset_univ _)) y := by
    induction y using WK.inductionOn with
    | of => rw [layer,WK.enlarge_of,fleck,WK.koszE,WK.koszE,WK.mul_of,WK.mul_of]
    | _ => simp [*]
  rw [e,WK.koszE_univ,map_sub,LinearMap.sub_apply,WK.one_mul]

lemma cap_full (h : Set.univ ⊆ (lot z).cap) : z.set ⊆ X.cap := by
  rintro x hx
  obtain ⟨p,rfl⟩ := z.range.symm.subset hx
  exact h (a := p) trivial

abbrev spray (h : Set.univ ⊆ (lot z).cap) :
    WK Set.univ X.gd.steps →ₗ[ℚ] Paint z :=
  WK.enlarge fun _ _ => .inl (cap_full h)

set_option backward.isDefEq.respectTransparency.types false in
lemma paint_spray (h : Set.univ ⊆ (lot z).cap) (L : ELine X.gd) :
    paint z (spray h (WK.LE L)) =
      WK.enlarge h (WK.LE (L.pull z.map)) := by
  rw [← WK.pull_LE]
  generalize WK.LE L = y
  induction y using WK.inductionOn <;> simp [*]

lemma fleck_spray (m : d.supp ⊆ z.set) (h : Set.univ ⊆ (lot z).cap) (L : ELine X.gd) :
    fleck m (spray h (WK.LE L)) =
      twist L (WK.koszE d (m.trans (cap_full h))) := by
  rw [twist,WK.mul_comm _ Set.inter_subset_left]
  generalize WK.LE L = y
  induction y using WK.inductionOn with
  | of => erw [spray,WK.enlarge_of,fleck,WK.koszE,WK.koszE,WK.mul_of,WK.mul_of]
  | _ => simp [*]

lemma over_color (m : d.supp ⊆ z.set) {l : Ink X} (a : z.set ⊆ l.lining.supp)
    {y : Paint z} (e : l.read a = paint z y) :
    l.read (t := plot d) (m.trans a) = WK.pullG (plot d).map (lot_pre (coat_d m)) y := by
  let u : Map (lot (plot d)) (lot z) :=
    via (visit (plot d)) (z.lift (plot d).reduced (fun p => m ((plot d).mem p))) rfl
  have b := congrArg u.kPull e
  rw [Ink.read,l.nat] at b
  exact b.trans (WK.pullG_trans u.map z.map u.sub (lot_pre (coat_sub z))
    (lot_pre (t := plot d) (coat_d m)) y).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Rive

end

/-! # Painting a chip -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Rivet
open _root_.CategoryTheory AG Space Node.Rive Counter Battalion

universe u
variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  {C : City.{u} S σ T} {i j : C.Site}

variable [Finite σ]

/-- Each chip expression yields an actual global coefficient, possibly
supported in a larger set (`coat`) than the cap. Within the pixel we may
multiply it by a Koszul class of vertical price; this returns to the cap
and is itself priced vertically in all degrees and twists.

For a line chip this is just pricing a single Koszul class (with twist).
For a slice chip it's pricing the difference of two such classes, via the
chip's vertical receipt. -/
lemma color {z : i.Q.Pixel} {y} (c : Chip (i := i) ⊤ z y) :
    ∃ p : Paint (X := i.view) z, paint (X := i.view) z p = y ∧
      ∀ d : EStamp i.view.gd, Green i d → ∀ m : d.supp ⊆ z.set, Acid i (fleck m p) := by
  induction c with
  | zero =>
    exact ⟨0,map_zero _,fun _ _ _ => by rw [map_zero]; exact .zero⟩
  | add _ _ a b =>
    obtain ⟨p,rfl,f⟩ := a
    obtain ⟨q,rfl,g⟩ := b
    exact ⟨p+q,map_add ..,fun _ v m => by rw [map_add]; exact .add (f _ v m) (g _ v m)⟩
  | smul _ u a =>
    obtain ⟨p,rfl,f⟩ := a
    exact ⟨u • p,map_smul ..,fun _ v m => by rw [map_smul]; exact .smul (f _ v m) u⟩
  | @line h L a =>
    exact ⟨_,paint_spray (X := i.view) (z := z) h L, fun d g m => by
      rw [fleck_spray]; exact .atom g _ a⟩
  | @slice s h b L a =>
    refine ⟨layer (X := i.view) z (twist L (WK.koszE s.stamp h)),?_, ?_⟩
    · rw [paint_layer]; exact Node.Map.kPull_slice (i.near z) h L
    · intro d g m
      rw [fleck_layer]
      have col : Green i s.stamp :=
        ⟨s.d,by rw [s.extent,EStamp.supp,QIdeal.good,compl_compl],s.wt⟩
      have x := Acid.atom col h a
      exact x.sub (x.twist_by g.fits)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Rivet

end
