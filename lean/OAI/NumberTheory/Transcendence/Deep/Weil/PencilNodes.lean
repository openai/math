module

public import OAI.NumberTheory.Transcendence.Deep.Weil.NodeSpec
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Difference
import OAI.NumberTheory.Transcendence.Geo.Smooth.Morse
import OAI.NumberTheory.Transcendence.Deep.Weil.PencilSquare
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Rdim
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.Point.Limits
import OAI.NumberTheory.Transcendence.Geo.Point.ProdProperty

/-!
# Local model on the self-product

For an abstract pencil with the Lefschetz condition tested just at
residue-field points, get the local model needed for resolution. The
self-product is an equalizer, and at a pair of critical points the
points must coincide; then the difference equation is a split
quadratic at the diagonal.

This reduces `Geometry` to constructing the pencil itself.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Deep.Weil.Pencil

open SFT

variable {S : Scheme.{0}} {k : Type} [Field k]

/-- Abstract Lefschetz condition for a morphism to a curve. -/
structure Lefschetz {Y L : SFT S} (f : Y ⟶ L) (s : S.pt k) : Prop where
  localMorse (y : Y.pt s) (h : ¬ f.hom.SmoothAt y.val.support) :
    ∃ t : L.X.Raw,
      L.π.Chart (f.pt y).val.support (fun _ : Unit ↦ t (f.pt y).val.support) ∧
      Y.π.Morse y.val (f.hom.rawMap t)
  unique (y y' : Y.pt s) (h : ¬ f.hom.SmoothAt y.val.support)
    (h' : ¬ f.hom.SmoothAt y'.val.support) : f.pt y = f.pt y' → y = y'

/-- A fiber product is closed in the absolute product (over the common base). -/
lemma closed_pair {X Y Z L : SFT S}
    {p : Z ⟶ X} {q : Z ⟶ Y} {f : X ⟶ L} {g : Y ⟶ L}
    (h : IsPullback p q f g) :
    IsClosedImmersion (pair p q).hom := by
  let i := pair (𝟙 L) (𝟙 L)
  have : IsClosedImmersion i.hom :=
    isClosedImmersion_of_comp _ (fst _ _) (by simp [i]; infer_instance)
  apply MorphismProperty.of_isPullback (isPullback_hom
    (show IsPullback (p ≫ f) (pair p q) i (prodMap f g) from ?_)) this
  refine .mk' (prod_ext (by simp [i]) (by simp [i, h.w])) ?_ ?_
  · intro _ _ _ _ e
    exact h.hom_ext (by simpa using e =≫ fst X Y) (by simpa using e =≫ snd X Y)
  · intro _ a b e
    have e₁ : a = (b ≫ fst _ _) ≫ f := by simpa [i] using e =≫ fst L L
    have e₂ : a = (b ≫ snd _ _) ≫ g := by simpa [i] using e =≫ snd L L
    exact ⟨h.lift _ _ (e₁.symm.trans e₂), by rw [h.lift_fst_assoc, e₁],
      prod_ext (by simp) (by simp)⟩

open Scheme.Hom in
private lemma node_of_square
    {Y L W Z : Scheme.{0}} {f : Y ⟶ L} {l : L ⟶ S} {π : Y ⟶ S} {r : Z ⟶ S}
    {p q : Z ⟶ Y} {a b : W ⟶ Y} (i : Z ⟶ W) [IsClosedImmersion i]
    (hπ : f ≫ l = π) (hr : p ≫ π = r)
    (hsq : IsPullback p q f f) (hprod : IsPullback a b π π)
    (ha : i ≫ a = p) (hb : i ≫ b = q)
    (w : Z.pt k) (he : q.pt w = p.pt w) (t : L.Raw)
    (ht : l.Chart (f.pt (p.pt w)).support (fun _ : Unit ↦ t (f.pt (p.pt w)).support))
    (hm : π.Morse (p.pt w) (f.rawMap t)) (sm : π.SmoothAt (p.pt w).support)
    {d : ℕ} (hd : π.rdim (p.pt w).support = d) :
    IsNode d r w.support := by
  subst p q
  have split := hm.split (q := i.pt w) hprod (Scheme.pt.pt_comp ..).symm
    ((Scheme.pt.pt_comp ..).symm.trans he) sm hd
  rw [Scheme.pt.support_pt] at split
  obtain ⟨x,hx,hu,e⟩ := split
  refine ⟨Z,W,𝟙 _,i,a ≫ π,w.support,x,inferInstance,rfl,inferInstance,by simp [← hr],hx,hu,?_⟩
  rw [Scheme.pt.support_pt, Scheme.pt.support_pt, comp_apply, ← comp_apply a f] at ht
  rw [Chart.stalk_ker_equalizer (a := a ≫ f) (b := b ≫ f) _ _ _ _ (fun _ : Unit ↦ t) ht]
  · simpa only [Set.range_const, quad, comp_rawMap, RingHom.comp_apply] using
      congrArg (fun z => Ideal.span {z}) e
  · simp only [Category.assoc, hπ, hprod.w]
  · simpa using hsq.w
  · intro A _ _ c hc
    rw [Scheme.pt.pt_comp, Scheme.pt.pt_comp] at hc
    exact ⟨hsq.ptLift _ _ hc, hprod.pt_ext (by rw [← Scheme.pt.pt_comp]; simp)
      (by rw [← Scheme.pt.pt_comp]; simp)⟩

lemma Lefschetz.local_model
    {Y L Z : SFT S} [Smooth Y.π] [Smooth L.π]
    {f : Y ⟶ L} {p q : Z ⟶ Y} (hsq : IsPullback p q f f)
    {s : S.pt k} (h : Lefschetz f s)
    {d : ℕ} (dim : ∀ y : Y.X, Y.π.rdim y = d) (dimL : ∀ l : L.X, L.π.rdim l = 1)
    (w : Z.pt s) :
    (Z.π.SmoothAt w.val.support ∧ Z.π.rdim w.val.support = z d) ∨
    IsNode d Z.π w.val.support := by
  have case_sm {p q : Z ⟶ Y} (sq : IsPullback p q f f)
      (hp : f.hom.SmoothAt (p.hom w.val.support)) :
      Z.π.SmoothAt w.val.support ∧ Z.π.rdim w.val.support = z d := by
    generalize w.val.support = x at hp ⊢
    have hq := hp.baseChange (isPullback_hom sq)
    rw [← q.over]
    refine ⟨hq.comp (Y.π.smoothAt _), ?_⟩
    have hd := hp.rdim_comp (L.π.smoothAt _)
    rw [f.over, dim, dimL] at hd
    rw [hq.rdim_comp (Y.π.smoothAt _), dim, hp.rdim_baseChange (isPullback_hom sq), hd]
    unfold z; omega
  by_cases hp : f.hom.SmoothAt (p.pt w).val.support
  · exact .inl (case_sm hsq hp)
  by_cases hq : f.hom.SmoothAt (q.pt w).val.support
  · exact .inl (case_sm hsq.flip hq)
  have he := h.unique _ _ hq hp (by rw [← pt_comp, ← pt_comp, hsq.w])
  obtain ⟨t,ht,hm⟩ := h.localMorse _ hp
  have := closed_pair hsq
  exact .inr (node_of_square (pair p q).hom f.over p.over (isPullback_hom hsq)
    (prod_pb Y Y) (by rw [← comp_hom, pair_fst]) (by rw [← comp_hom, pair_snd])
    w.val (congrArg Subtype.val he) t ht hm (Y.π.smoothAt _) (dim _))

theorem exists_setup_of_lefschetz [NodeResolution]
    {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [IsAlgClosed k]
    (σ : R →+* k) (hs : Function.Surjective σ)
    {X Y : SchFT R} [IsProjective X.π] [Smooth Y.π]
    {i : Y ⟶ X.prod (Line R)} (cut : AffineCut i)
    (h : Lefschetz (i ≫ snd _ _) (Sp.pt σ))
    {d : ℕ} (dim : ∀ y : Y.X, Y.π.rdim y = d) :
    Nonempty (Setup X d) := by
  let f := i ≫ snd _ _
  have sq := IsPullback.of_hasPullback f f
  let Z := Limits.pullback f f
  let j : Z ⟶ Y.prod Y := pair (Limits.pullback.fst f f) (Limits.pullback.snd f f)
  have := projective_product X (Line R)
  have := cut.projective
  have := projective_product Y Y
  have : IsClosedImmersion j.hom := closed_pair sq
  have := IsProjective.of_isClosedImmersion j.hom
  have : IsProjective Z.π := by rw [← j.over]; infer_instance
  obtain ⟨g⟩ := NodeResolution.resolve σ hs Z d
    (h.local_model sq dim (fun _ ↦ by rw [PSpace.rdim_rel, Nat.card_fin]))
  exact exists_setup_of_pencil cut dim sq g

end OAI.NumberTheory.Transcendence.Deep.Weil.Pencil
