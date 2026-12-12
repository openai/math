module

public import OAI.NumberTheory.Transcendence.Deep.Weil.NodeQuadric
public import OAI.NumberTheory.Transcendence.Geo.Blowup.Proper
import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim

/-!
# Weil pencil: blow up the cone

We construct the blowup by an incidence condition (first in greater
generality). It is a line bundle over the projective quadric and in
particular smooth over the base. The exceptional square has that quadric
upstairs.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry Scheme.IdealSheafData
open scoped nonZeroDivisors

namespace OAI.NumberTheory.Transcendence.Deep.Weil.Pencil.Node

namespace Inc

variable {ι : Type} {X T : Scheme.{0}}

abbrev Pr (ι : Type) (X : Scheme.{0}) := 𝔸(ι; X) ↘ X

/-- Incidence subscheme of affine space over `X`. -/
structure IsTotal (f : X ⟶ PSpace ι) (p : T ⟶ 𝔸(ι; X)) : Prop where
  closed : IsClosedImmersion p
  stalk (x : 𝔸(ι; X)) : p.ker.stalk x = Ideal.span (Set.range fun ij : ι × ι =>
    AffineSpace.raw X ij.1 x * (Pr ι X ≫ f).rawMap (PSpace.X ij.2) x -
    AffineSpace.raw X ij.2 x * (Pr ι X ≫ f).rawMap (PSpace.X ij.1) x)

lemma exists_total (f : X ⟶ PSpace ι) : ∃ (T : Scheme.{0}) (p : T ⟶ _), IsTotal f p := by
  let s (ij : ι × ι) : 𝔸(ι; X).Raw :=
    AffineSpace.raw X ij.1 * (Pr ι X ≫ f).rawMap (PSpace.X ij.2) -
    AffineSpace.raw X ij.2 * (Pr ι X ≫ f).rawMap (PSpace.X ij.1)
  let L := (Pr ι X ≫ f).lineMap (PSpace.O1 ι)
  have hs (ij) : ((1 : 𝔸(ι; X).Line) * L).Reg (s ij) :=
    have ha (j : ι) : (1 : 𝔸(ι; X).Line).Reg (AffineSpace.raw X j) :=
      fun x => (AffineSpace.regAt_raw j x).line
    ((ha _).mul ((PSpace.reg_X _).pull _)).sub ((ha _).mul ((PSpace.reg_X _).pull _))
  choose I hI using fun ij => exists_ideal_line (hs ij)
  refine ⟨_, (⨆ ij, I ij).subschemeι, inferInstance, fun x => ?_⟩
  rw [ker_subschemeι, stalk_iSup, Ideal.span_range_eq_iSup]
  exact iSup_congr fun ij => hI ij x

namespace IsTotal

variable {f : X ⟶ PSpace ι} {p : T ⟶ 𝔸(ι; X)} (h : IsTotal f p)
include h

lemma lift_iff {Y : Scheme.{0}} (g : Y ⟶ 𝔸(ι; X)) :
    p.ker ≤ g.ker ↔ PSpace.Incidence (g ≫ Pr ι X ≫ f)
      (fun i => g.rawMap (AffineSpace.raw X i)) := by
  rw [← comap_eq_bot_iff, ← le_bot_iff, le_iff_stalk]
  simp only [stalk_comap, stalk_bot, h.stalk, Ideal.map_span, ← Set.range_comp, Ideal.span_le,
    Set.range_subset_iff, SetLike.mem_coe, Ideal.mem_bot, Function.comp_apply,
    map_sub, map_mul, sub_eq_zero, Prod.forall]
  rw [PSpace.Incidence]
  simp only [Scheme.Hom.comp_rawMap, RingHom.comp_apply]
  exact ⟨fun hh i j => funext fun x => hh x i j, fun hh x i j => congrFun (hh i j) x⟩

lemma incidence :
    PSpace.Incidence ((p ≫ Pr ι X) ≫ f) (fun i => p.rawMap (AffineSpace.raw X i)) := by
  rw [Category.assoc]
  exact (h.lift_iff p).mp le_rfl

variable {A : Type} [CommRing A] [IsLocalRing A]

lemma pt_exists (x : 𝔸(ι; X).pt A) (t : A)
    (e : ∀ i, x.eval (AffineSpace.raw X i) =
      t * ((Pr ι X).pt x).eval (f.rawMap (PSpace.X i))) :
    ∃ y, p.pt y = x := by
  have := h.closed
  rw [← eval_ker_eq_bot_iff, eval_eq, h.stalk, Ideal.map_span, ← Set.range_comp,
    ← le_bot_iff, Ideal.span_le, Set.range_subset_iff]
  rintro ⟨i,j⟩
  simp only [SetLike.mem_coe, Ideal.mem_bot, Function.comp_apply, map_sub, map_mul,
    sub_eq_zero, ← x.eval_def]
  rw [e, e]
  simp only [Scheme.pt.eval_pt, Scheme.Hom.comp_rawMap, RingHom.comp_apply]
  ac_rfl

lemma scale_chart [Finite ι] [IsLocallyNoetherian X]
    (a : T.Raw) (ha : ∀ i,
      a * ((p ≫ Pr ι X) ≫ f).rawMap (PSpace.X i) = p.rawMap (AffineSpace.raw X i))
    (x : T) : (p ≫ Pr ι X).Chart x (fun _ : Unit => a x) := by
  have := h.closed
  refine ofParam (fun _ => a) _ Set.univ Set.univ (by simp) ?_ trivial
  intro R _ _ y _ w
  obtain ⟨b, rfl, eb⟩ := AffineSpace.exists_pt_raw y
    (fun i => w () * y.eval (f.rawMap (PSpace.X i)))
  obtain ⟨t, rfl⟩ := h.pt_exists b (w ()) eb
  have et (q : T.pt R) (i : ι) :
      (p.pt q).eval (AffineSpace.raw X i) =
      q.eval a * ((Pr ι X).pt (p.pt q)).eval (f.rawMap (PSpace.X i)) := by
    rw [Scheme.pt.eval_pt, ← ha, map_mul, ← Scheme.pt.pt_comp, Scheme.pt.eval_pt,
      Scheme.Hom.comp_rawMap, RingHom.comp_apply]
  obtain ⟨i, hi⟩ := ((PSpace.hasCoords_pull_X f).rep ((Pr ι X).pt (p.pt t))).unimod.exists_isUnit
  refine ⟨t, ⟨trivial, rfl, fun _ => hi.mul_left_inj.mp ((et t i).symm.trans (eb i))⟩, ?_⟩
  rintro q ⟨-, e, ew⟩
  rw [Scheme.pt.pt_comp] at e
  exact p.pt_injective (AffineSpace.pt_ext_raw e fun j => by rw [et, eb, e, ew ()])

lemma smooth_cartier [Finite ι] [IsLocallyNoetherian X] :
    (∀ x, (p ≫ Pr ι X).SmoothAt x ∧ (p ≫ Pr ι X).rdim x = 1) ∧
    ((AffineSpace.originIdeal X _).comap p).IsCartier := by
  obtain ⟨a, ha⟩ := h.incidence.exists_scale
  have c := h.scale_chart a ha
  have := h.closed
  have := LocallyOfFiniteType.isLocallyNoetherian (p ≫ Pr ι X)
  refine ⟨fun x => ⟨(c x).smoothAt, by rw [(c x).rdim]; simp⟩, fg _, fun x =>
    ⟨a x, (c x).coord.mem_nonZeroDivisors (), ?_⟩⟩
  simp_rw [stalk_comap_span (AffineSpace.stalk_originIdeal X _), ← ha]
  exact (PSpace.generates_pull_X _).span_mul a x

end IsTotal

end Inc

variable {R : Type} [CommRing R] {d : ℕ} {T X : Scheme.{0}}

/-- A cone point. -/
abbrev Here (R : Type) [CommRing R] (d : ℕ) (T : Scheme.{0}) :=
  T ⟶ cone (Sp R) d

def coord (g : Here R d T) (i : Coord d) :=
  (g ≫ emb _ _).rawMap (AffineSpace.raw _ i)

structure Compatible (g : Here R d T) (q : T ⟶ (Q R d).X) : Prop where
  over : g ≫ proj _ _ = q ≫ (Q R d).π
  incidence : PSpace.Incidence (q ≫ direction _ _) (coord g)

lemma Compatible.comp {g : Here R d T} {q : T ⟶ (Q R d).X} (h : Compatible g q)
    (f : X ⟶ T) : Compatible (f ≫ g) (f ≫ q) := by
  refine ⟨by rw [Category.assoc, Category.assoc, h.over], ?_⟩
  unfold coord
  simp only [Category.assoc, Scheme.Hom.comp_rawMap f, RingHom.comp_apply]
  exact h.incidence.comp f

lemma compatible_vertex (q : T ⟶ (Q R d).X) :
    Compatible (q ≫ (Q R d).π ≫ vertex _ _) q := by
  refine ⟨by simp, fun i j => ?_⟩
  simp [coord, raw_origin]

/-- A representing object of compatible pairs. -/
structure RepresentsPairs (g : Here R d T) (q : T ⟶ (Q R d).X)
    : Prop extends Compatible g q where
  univ {X : Scheme.{0}} {a : Here R d X} {b : X ⟶ (Q R d).X}
     (h : Compatible a b) : ∃! f, f ≫ g = a ∧ f ≫ q = b

namespace RepresentsPairs

variable {g : Here R d T} {q : T ⟶ (Q R d).X}

lemma unique (h : RepresentsPairs g q) {a b : X ⟶ T}
    (e : a ≫ g = b ≫ g) (e' : a ≫ q = b ≫ q) : a = b :=
  (h.univ (h.toCompatible.comp b)).unique ⟨e, e'⟩ ⟨rfl, rfl⟩

lemma pb (h : RepresentsPairs g q) :
    ∃ f, IsPullback f (Q R d).π g (vertex _ _) := by
  obtain ⟨f, e, e'⟩ := (h.univ (compatible_vertex (𝟙 _))).exists
  rw [Category.id_comp] at e
  refine ⟨f, .mk' e ?_ ?_⟩
  · intro _ a b w _
    simpa [e'] using w =≫ q
  · intro Y a b w
    have wb : (a ≫ q) ≫ (Q R d).π = b := by
      rw [Category.assoc, ← h.over, ← Category.assoc, w, Category.assoc, vertex_proj,
        Category.comp_id]
    exact ⟨a ≫ q, h.unique (by rw [Category.assoc, e, ← Category.assoc, wb, w])
      (by rw [Category.assoc, e', Category.comp_id]), wb⟩

lemma cartier_pair (a : Here R d X) (hc : ((vertex _ _).ker.comap a).IsCartier) :
    ∃! b, Compatible a b := by
  have span (x : X) : ((vertex _ _).ker.comap a).stalk x =
      Ideal.span (Set.range fun i => coord a i x) := by
    rw [ker_vertex, ← comap_comp, stalk_comap_span (AffineSpace.stalk_originIdeal _ _)]
    rfl
  have hr (i) : (1 : X.Line).Reg (coord a i) :=
    fun x => ((AffineSpace.regAt_raw _ _).map _ x).line
  obtain ⟨f, hf, hu⟩ := PSpace.exists_incidence hc hr span
  obtain ⟨t, et⟩ := hf.exists_scale
  have tn (x : X) : t x ∈ (X.Os x)⁰ := by
    apply (hc.principal x).of_le_span
    simp_rw [span, ← et]
    exact ((PSpace.generates_pull_X f).span_mul t x).le
  have hv : quad (fun i => f.rawMap (PSpace.X i)) = 0 := by
    have : t ^ 2 * quad (fun i => f.rawMap (PSpace.X i)) = 0 := by
      rw [← quad_mul, funext et]
      exact (emb_le_ker _).mp (Scheme.Hom.le_ker_comp _ _)
    funext x
    exact (mul_cancel_left_mem_nonZeroDivisors (pow_mem (tn x) 2)).mp
      ((congrFun this x).trans (mul_zero _).symm)
  obtain ⟨b, e, rfl⟩ := lift_direction (a ≫ proj _ _) f hv
  exact ⟨b, ⟨e.symm, hf⟩, fun _ hb =>
    ext_direction (hb.over.symm.trans e.symm) (hu _ hb.incidence)⟩

lemma blowup (h : RepresentsPairs g q) (hc : ((vertex _ _).ker.comap g).IsCartier) :
    (vertex _ _).ker.IsBlowup g :=
  ⟨hc, fun a ha => by
    obtain ⟨b, hb, hu⟩ := cartier_pair a ha
    obtain ⟨f, rfl, rfl⟩ := (h.univ hb).exists
    exact ⟨f, rfl, fun f' e => h.unique e (hu _ (e ▸ h.toCompatible.comp f'))⟩⟩

end RepresentsPairs

namespace Inc.IsTotal

variable {p : T ⟶ 𝔸(Coord d; (Q R d).X)}

private lemma pair (h : IsTotal (direction R d) p) :
    ∃ g, Compatible g (p ≫ Pr _ _) ∧
      g ≫ emb _ _ = p ≫ AffineSpace.map _ (Q R d).π := by
  let q := p ≫ Pr _ _
  obtain ⟨a, ea⟩ := h.incidence.exists_scale
  have hz : quad (fun i => (q ≫ direction R d).rawMap (PSpace.X i)) = 0 := by
    simp only [Scheme.Hom.comp_rawMap, RingHom.comp_apply]
    rw [← map_quad, quad_direction, map_zero]
  have hk : (emb _ _).ker ≤ (p ≫ AffineSpace.map _ (Q R d).π).ker := by
    rw [emb_le_ker]
    simp only [Scheme.Hom.comp_rawMap, RingHom.comp_apply, AffineSpace.rawMap_map]
    rw [← funext ea, quad_mul, hz, mul_zero]
  let g := IsClosedImmersion.lift _ _ hk
  have e : g ≫ emb _ _ = _ := IsClosedImmersion.lift_fac _ _ hk
  refine ⟨g, ⟨?_, ?_⟩, e⟩
  · rw [proj, ← Category.assoc, e, Category.assoc, AffineSpace.map_over, Category.assoc]
  · unfold coord
    rw [e]
    simp only [Scheme.Hom.comp_rawMap p, RingHom.comp_apply, AffineSpace.rawMap_map]
    exact h.incidence

private lemma represents (h : IsTotal (direction R d) p) :
    ∃ g, RepresentsPairs g (p ≫ Pr _ _) ∧
      g ≫ emb _ _ = p ≫ AffineSpace.map _ (Q R d).π := by
  obtain ⟨g, hg, e⟩ := h.pair
  have := h.closed
  refine ⟨g, ⟨hg, ?_⟩, e⟩
  intro X a b hab
  have sq := AffineSpace.isPullback_map (n := Coord d) (Q R d).π
  obtain ⟨t, et, rfl⟩ := sq.exists_lift (a ≫ emb _ _) b (by rw [Category.assoc]; exact hab.over)
  have le : p.ker ≤ t.ker := by
    have hh := hab.incidence
    unfold coord at hh
    rw [← et] at hh
    simp only [Scheme.Hom.comp_rawMap, RingHom.comp_apply, AffineSpace.rawMap_map] at hh
    rw [h.lift_iff, ← Category.assoc]
    exact hh
  let f := IsClosedImmersion.lift _ _ le
  have ef : f ≫ p = t := IsClosedImmersion.lift_fac ..
  refine ⟨f, ⟨(cancel_mono (emb _ _)).mp ?_, by rw [← Category.assoc, ef]⟩, ?_⟩
  · rw [Category.assoc, e, ← Category.assoc, ef, et]
  · rintro f' ⟨e₁, e₂⟩
    rw [← cancel_mono p, ef]
    exact sq.hom_ext (by rw [Category.assoc, et, ← e, ← Category.assoc, e₁])
      (by rw [Category.assoc]; exact e₂)

end Inc.IsTotal

def Good {S : Scheme.{0}} (d : ℕ) (p : T ⟶ S) (t : T) : Prop :=
  p.SmoothAt t ∧ p.rdim t = z d

lemma model (R : Type) [CommRing R] [IsNoetherianRing R] (d : ℕ) :
    ∃ (T : Scheme.{0}) (g : T ⟶ cone (Sp R) d),
      (vertex _ _).ker.IsBlowup g ∧
      (∀ t, Good d (g ≫ proj _ _) t) ∧
      (∃ f, IsPullback f (Q R d).π g (vertex _ _)) := by
  obtain ⟨T, p, h⟩ := Inc.exists_total (direction R d)
  obtain ⟨g, hg, e⟩ := h.represents
  obtain ⟨hs, hc⟩ := h.smooth_cartier
  refine ⟨_, g, hg.blowup ?_, ?_, hg.pb⟩
  · rw [ker_vertex, ← comap_comp, e, comap_comp]
    unfold AffineSpace.originIdeal
    rw [AffineSpace.comap_map_coordSpan]
    exact hc
  · rw [hg.over]
    intro t
    obtain ⟨hs, hd⟩ := hs t
    obtain ⟨hq, hdq⟩ := quad_smooth ((p ≫ Inc.Pr _ _) t)
    exact ⟨hs.comp hq, by rw [hs.rdim_comp hq, hd, add_comm]; exact hdq⟩

/-! ### Transport along local charts -/

variable {Z W S : Scheme.{0}}

lemma Good.comp {p : X ⟶ S} (j : T ⟶ X) [Etale j] {t : T} (h : Good d p (j t)) :
    Good d (j ≫ p) t := by
  obtain ⟨hs, hd⟩ := h
  exact ⟨(j.smoothAt t).comp hs, by rw [(j.smoothAt t).rdim_comp hs,
    j.rdim_of_etale, hd, zero_add]⟩

lemma good_open (p : X ⟶ S) (j : T ⟶ X) [IsOpenImmersion j] (t : T) :
    Good d (j ≫ p) t ↔ Good d p (j t) := by
  refine ⟨fun ⟨hs, hd⟩ => ⟨hs.of_open, ?_⟩, fun h => h.comp j⟩
  rwa [(j.smoothAt t).rdim_comp hs.of_open, j.rdim_of_etale, zero_add] at hd

lemma good_off (p : Z ⟶ S) {r : W ⟶ Z} {n : X ⟶ Z} [IsClosedImmersion n]
    (hr : n.ker.IsBlowup r) {w : W} (hw : r w ∉ Set.range n) :
    Good d (r ≫ p) w ↔ Good d p (r w) := by
  let U := n.ker.support.compl
  let a : (r ⁻¹ᵁ U : Scheme) := ⟨w, (memRange n _).not.mp hw⟩
  have := hr.isIso_restrict U (fun _ h => h)
  rw [show w = (r ⁻¹ᵁ U).ι a from rfl, ← good_open,
    ← Scheme.Hom.comp_apply, ← Category.assoc, ← morphismRestrict_ι]
  exact good_open ..

lemma good_cone [IsNoetherianRing R] (a : cone (Sp R) d)
    (ha : a ∉ Set.range (vertex _ _)) : Good d (proj _ _) a := by
  obtain ⟨T, r, hr, hg, -⟩ := model R d
  let U := (vertex (Sp R) d).ker.support.compl
  have := hr.isIso_restrict U (fun _ h => h)
  obtain ⟨w, hw⟩ := (r ∣_ U).surjective ⟨a, (memRange _ _).not.mp ha⟩
  have e : r ((r ⁻¹ᵁ U).ι w) = a := by
    rw [← Scheme.Hom.comp_apply, ← morphismRestrict_ι, Scheme.Hom.comp_apply, hw]; rfl
  rw [← e] at ha ⊢
  exact (good_off _ hr ha).mp (hg _)

lemma pbFiber {B C : Scheme.{0}}
    {r : W ⟶ T} {r' : B ⟶ C} {m : W ⟶ B} {g : T ⟶ C}
    (sq : IsPullback m r r' g) (l : S ⟶ T)
    {e : X ⟶ B} {f : X ⟶ S} (h : IsPullback e f r' (l ≫ g)) :
    ∃ a, IsPullback a f r l := by
  obtain ⟨a, rfl, ha⟩ := sq.exists_lift e (f ≫ l) (by rw [Category.assoc, h.w])
  exact ⟨a, h.of_right ha sq⟩

lemma blow_excision {n : X ⟶ Z} [IsClosedImmersion n] {r : W ⟶ Z}
    (hr : n.ker.IsBlowup r) : ExcisionOnPoints n r := by
  intro K _ x hx
  have he : n.ker.eval x = ⊤ :=
    (Ideal.eq_bot_or_top _).resolve_left (fun h => hx ((eval_ker_eq_bot_iff n x).mp h))
  have hc : (n.ker.comap x.hom).IsCartier := by
    rw [← ideal_eval, he, Sp.ideal_top]
    exact isCartier_top
  obtain ⟨f, ef, hu⟩ := hr.universal _ hc
  exact ⟨⟨f⟩, Scheme.pt.ext ef, fun y hy =>
    Scheme.pt.ext (hu _ (congrArg Scheme.pt.hom hy))⟩

variable [IsNoetherianRing R] {p : Z ⟶ Sp R}

lemma SplitChart.good_near {s : Sp R ⟶ Z} (h : SplitChart p d s) :
    ∃ V : Z.Opens, Set.range s ⊆ V ∧ ∀ x ∈ V, x ∉ Set.range s → Good d p x := by
  obtain ⟨T, j, g, l, hj, -, rfl, hg, e, sq⟩ := h
  refine ⟨j.opensRange, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨l x, rfl⟩
  · rintro _ ⟨t, rfl⟩ ht
    rw [← good_open, e]
    refine Good.comp _ (good_cone _ ?_)
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl, -⟩ := Scheme.exists_preimage_of_isPullback sq t y hy.symm
    exact ht ⟨x, rfl⟩

lemma SplitChart.resolves {r : W ⟶ Z}
    {n : X ⟶ Z} [IsClosedImmersion n] (hr : n.ker.IsBlowup r)
    {c : Sp R ⟶ X} [IsOpenImmersion c] (h : SplitChart p d (c ≫ n)) :
    (∀ w : W, r w ∈ Set.range (c ≫ n) → Good d (r ≫ p) w) ∧
      ∃ e, IsPullback e (Q R d).π r (c ≫ n) := by
  obtain ⟨V, hV, eq⟩ :=
    n.isClosedEmbedding.isInducing.isOpen_iff.mp c.isOpenEmbedding.isOpen_range
  obtain ⟨T, j, g, l, hj, hjV, ej, hg, e, sq⟩ := h.shrink ⟨V, hV⟩ (by
    rintro _ ⟨x, rfl⟩
    change c x ∈ n ⁻¹' V
    rw [eq]; exact ⟨x, rfl⟩)
  have hv : n ⁻¹' Set.range j = Set.range c := by
    refine Set.Subset.antisymm ((Set.preimage_mono hjV).trans eq.le) ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨l x, by rw [← Scheme.Hom.comp_apply, ej]; rfl⟩
  have sq' : IsPullback l c j n := by
    obtain ⟨l', sq'⟩ := pbOpen c n j hv
    rw [(cancel_mono j).mp (ej.trans sq'.w)]
    exact sq'.flip

  -- Compare blowups with the local model over this chart.
  obtain ⟨B, r', hr', hg', q, hq⟩ := model R d
  have pb := IsPullback.of_hasPullback r j
  have b := hr.baseChangeFlat pb
  rw [← kerPull sq', kerPull sq] at b
  obtain ⟨m, em⟩ := (hr'.universal (pullback.snd r j ≫ g) (by
    rw [comap_comp]; exact b.isCartier)).exists
  have pb' := hr'.isPullback b em
  have : Etale m := MorphismProperty.of_isPullback pb'.flip hg
  rw [← ej]
  constructor
  · rintro w ⟨x, hx⟩
    obtain ⟨a, rfl, -⟩ := Scheme.exists_preimage_of_isPullback pb w (l x) hx.symm
    rw [← good_open, pb.w_assoc, e, ← pb'.w_assoc]
    exact Good.comp m (hg' _)
  · obtain ⟨a, sqa⟩ := pbFiber pb' l (e := q)
       (f := (Q R d).π) (by rw [sq.w, Category.id_comp]; exact hq)
    exact ⟨_, sqa.paste_horiz pb⟩

end OAI.NumberTheory.Transcendence.Deep.Weil.Pencil.Node
