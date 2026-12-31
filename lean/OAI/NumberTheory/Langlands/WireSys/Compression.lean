module

public import OAI.NumberTheory.Langlands.PropagationOfSplitting
public import OAI.NumberTheory.Langlands.TensorTransformations
import OAI.NumberTheory.Langlands.PP.IsoMore

/-!
# Compressing cocycles

Compression reduces cocycle continuation through a system of larger
categories to cocycle continuation on a generating family of wires.
We keep the connector as a witness of the reduction.
-/

public section
namespace OAI.NumberTheory.Langlands.WireSys
open scoped Ac
open Meter

universe u

variable {C D : Ac.{u}} [Tensor C] [Tensor D]
  {S : WireSys C} {T : WireSys D}
  {F : TFun C D} (f : S.EmbOver F T)
  {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]

section
variable {X X' Y Y' Z Z' : C}

lemma Triangle.iso {p q r} (h : S.Triangle X Y Z (G := G) p q r)
    (x : IsoA X X') (y : IsoA Y Y') (z : IsoA Z Z') :
    S.Triangle _ _ _ (p.iso (x.tensor y)) (q.iso (y.tensor z)) (r.iso (x.tensor z)) := by
  rw [Triangle, ← iso_tensor_cyl12 _ _ z, ← iso_tensor_lcyl x, ← iso_tensor_cyl13 _ y]
  exact HasMul.push h _

lemma Connects.iso {p q r} (h : S.Connects X Y (G := G) p q r)
    (x : IsoA X X') (y : IsoA Y Y') :
    S.Connects _ _ (p.iso (x.tensor x)) (q.iso (y.tensor y)) (r.iso (x.tensor y)) :=
  ⟨h.left.iso .., h.right.iso ..⟩

lemma Connects.over {p q r} (h : S.Connects X Y (G := G) p q r) :
    T.Connects _ _ (f.pairLabel p) (f.pairLabel q) (f.pairLabel r) :=
  ⟨h.left.over _,h.right.over _⟩
end

variable {X Y : C} {P : D}
variable [StandardBorelSpace G]

/-- Link a cocycle amplified onto a wire to a cocycle in the wire presentation. -/
lemma IsCocycle.compress [S.Complete]
    (surj : ∀ X, Function.Surjective (fun x : S.pred X => f x))
    {p : T.Label (P ⊗ₒ P) G} (hp : T.IsCocycle P p)
    {A : D} (ha : 0 < T.mass A) (e : IsoA (P ⊗ₒ A) (F X)) :
    ∃ q, S.IsCocycle X q ∧ ∃ r, T.Connects P (F X) p (f.pairLabel q) r := by
  have hpa : 0 < T.mass (P ⊗ₒ A) := by rw [mass_tensor]; exact mul_pos hp.pos ha
  let l := Ctx.Emb.inl (.leaf P) (.leaf A)
  have hc := (hp.place id l hpa).iso e
  have hr := (hp.connects_place id l).iso (.refl P) e
  have eid : p.iso ((IsoA.refl P).tensor (.refl P)) = p := by
    refine Meter.ext fun d _ => ?_
    change T.map (aid P ⊗ₐ aid P) _ = _
    rw [tMap_aid, T.map_aid]
  erw [eid] at hr
  obtain ⟨q, eq⟩ := f.surjective_pairLabel (X := X) (Y := X) (surj _)
    ((p.place (l.pair l) id).iso (e.tensor e))
  erw [← eq] at hc hr
  exact ⟨q, f.pairLabel_isCocycle.mp hc, _, hr⟩


variable {D' : Ac.{u}} [Tensor D'] {S' : WireSys C} {T' : WireSys D'}
  {K : TFun D D'} {H : TFun C D'}
  (i : S.Emb S') (j : T.EmbOver K T') (g : S'.EmbOver H T')
  (e : TI (F.seq K) H)
  (he : ∀ {Z} (x : S.pred Z), T'.map (e.app Z).hom (j (f x)) = g (i x))

include he

theorem square_pair (x : S.pred (X ⊗ₒ Y)) :
    T'.map ((e.app X).tensor (e.app Y)).hom (j.pair _ _ (f.pair X Y x)) =
      g.pair _ _ (i x) := by
  apply T'.map_hom_injective (H.mul X Y)
  rw [← T'.map_seq, g.map_pair]
  have h :
      ((K.mul _ _).hom ≫ₐ K.map (F.mul X Y).hom) ≫ₐ (e.app _).hom =
      ((e.app X).tensor (e.app Y)).hom ≫ₐ (H.mul _ _).hom :=
    e.mul X Y
  rw [← h, T'.map_seq, T'.map_seq, j.map_pair, ← j.app_map, f.map_pair]
  exact he _

omit [StandardBorelSpace G] [Group G] [MeasurableMul₂ G] in
theorem square_pairLabel (m : S.Label (X ⊗ₒ Y) G) :
    (j.pairLabel (f.pairLabel m)).iso ((e.app X).tensor (e.app Y)) =
      g.pairLabel (i.label m) :=
  Meter.ext fun _ _ ↦ square_pair f i j g e he _

theorem CanSplit.decompress [MeasurableInv G] [S'.Independent] [S'.Complete]
    [T'.Independent] [T'.Attained]
    {p : T.Label (P ⊗ₒ P) G} {q : S.Label (X ⊗ₒ X) G} {r}
    (h : T.Connects P (F X) p (f.pairLabel q) r)
    (hx : 0 < S.mass X) (hq : S'.CanSplit X (i.label q)) :
    T'.CanSplit (K P) (j.pairLabel p) := by
  refine (h.over j).canSplit ?_ (hx.trans_eq ((f.mass_eq _).trans (j.mass_eq _)))
  erw [← canSplit_iso (e.app X), square_pairLabel f i j g e he]
  obtain ⟨u,hu⟩ := hq
  exact ⟨_, g.splits.mpr hu⟩

end OAI.NumberTheory.Langlands.WireSys
