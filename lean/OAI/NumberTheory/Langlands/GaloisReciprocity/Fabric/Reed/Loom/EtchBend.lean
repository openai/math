module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.EtchPair
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Bend
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Half

/-!
# Half-depth and replica estimates on motif cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  {c : Backdrop T} [c.Valid] {S : Static} {b : MountOp S B.R} [Braced b]
  (L : Loom c A b) (s : Side) {X Y : Shape c.sky} {i j : Alphabet}

open _root_.MeasureTheory TimeGroup

omit [Kit] [B.Valid] [House T] [c.Valid] in
private theorem descend (P Q R B₁ E Z U : Profile c.sky.G)
    (h : ∀ᵐ z ∂kappa T.K, let t := map c.q.proj z
      Crook (P t) (Q t) (R t) (U t) (B₁ t) (E t) (Z t)) :
    ∀ᵐ z ∂c.sky.κ, Crook (P z) (Q z) (R z) (U z) (B₁ z) (E z) (Z z) := by
  have k := kappa_preserving c.q.proj c.q.proj_surjective
  have transfer {f g : c.sky.Z → ℝ} (hf : Measurable f) (hg : Measurable g)
      (le : ∀ᵐ z ∂kappa T.K, f (map c.q.proj z) ≤ g (map c.q.proj z)) :
      ∀ᵐ z ∂c.sky.κ, f z ≤ g z := by
    have a := (ae_map_iff k.measurable.aemeasurable (measurableSet_le hf hg)).mpr le
    rwa [k.map_eq] at a
  have qr := Q.measurable.mul R.measurable
  have pu := P.measurable.mul U.measurable
  have u := P.measurable.mul ((B₁.measurable.const_mul 2).sub Q.measurable)
  have m := Z.measurable.add (R.measurable.sub E.measurable).norm
  filter_upwards [transfer qr pu (h.mono fun _ g => g.lower),
    transfer (pu.sub qr) u (h.mono fun _ g => g.upper),
    transfer U.measurable m (h.mono fun _ g => g.mark)] with _ a b e
  exact ⟨a,b,e⟩

def Bent (x : L.Cut X i) (y : L.Cut X j) : Prop :=
  ∀ {Y : Shape c.sky} (f : Y.Starts X), Y.thick ≤ X.thick →
    ∀ᵐ z ∂c.sky.κ,
      Crook (X.thick z) (L.base.occ x z) (L.base.occ y z)
        (L.base.occ (L.pairCut x y) z) (L.base.occ (x ⊓ L.base.half X) z)
        (Y.thick z) (L.base.occ (x ⊓ L.base.into f ⊤) z)

variable [Bend] {L} {D : Profile T.K}
  {x : L.Cut X i} {y : L.Cut X j} {m : Mot T b i} {n : Mot T b j}

theorem Etch.bent (h : L.Etch D x m) (k : L.Etch D y n) : L.Bent x y := by
  intro Y f le
  apply descend
  have half : X.half.thick ≤ X.thick := fun z => by
    rw [X.thick_half,one_div_mul_eq_div]
    exact half_le_self (X.thick.nonneg_apply z)
  filter_upwards [h.le,k.le,h.occ,k.occ,h.mix_occ k,h.early_occ f le,
    h.early_occ X.half_starts half] with z xle yle ox oy om ot oh
  dsimp only
  rw [ox,oy,om,Surface.half,oh,ot,X.thick_half,one_div_mul_eq_div]
  have law : Crook.Two (L.pen.diag z (D z)) (D z)
      (L.pen.sight z (D z) m) (L.pen.sight z (D z) n) := by
    rw [← L.pen.trial_encode_self, ← L.pen.trial_encode_self]
    exact Crook.law_trial (Bend.law L.pen z (D z))
      m.encode n.encode (fun p => p z)
  exact law (mass_spark ..) (mass_spark ..)
    ⟨X.thick.nonneg _,h.covers z⟩ xle yle
    ⟨Y.thick.nonneg _,(le _).trans (h.covers z)⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom
