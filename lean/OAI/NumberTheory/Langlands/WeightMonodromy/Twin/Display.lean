module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Record.Cross
public import OAI.NumberTheory.Langlands.Panel.EvalAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Echo
import OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Record.Shift
import OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Record.Padding
import OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Season
import OAI.NumberTheory.Langlands.RankLimit.ScorePassLift
import OAI.NumberTheory.Langlands.RankLimit.ScoreRepClosed
import OAI.NumberTheory.Langlands.RankLimit.ScoreRepOps
import OAI.NumberTheory.Langlands.Reading.CosetPage
import OAI.NumberTheory.Langlands.CAT0Sector

/-! Reading the echo. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Twin

open ArithmeticGeometry.Langlands

variable {X : Type*} [MetricSpace X] [Zero X] [CAT0Cone X]
    {Ω : Type} (B : Book Ω X)

lemma EqualBump.add {z x y} (h : EqualBump z x y) :
    coneAdd (B x) (B z) = coneAdd (B y) (B z) := by
  obtain ⟨_,_,p,q,u,v,rfl,hu,rfl,rfl,e⟩ := h
  rw [coneAdd_comm, ← B.map_point_add, e, hu, B.map_point_add, coneAdd_comm]

lemma page_plain {α : Type} [Fintype α] (p : Page Ω α) :
    Plain (Set.range fun x => B (p.point x)) where
  zero_mem := ⟨0, by simp⟩
  add_mem := by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩; exact ⟨_, B.map_point_add p x y⟩
  dilate_mem := by
    rintro t _ ⟨x,rfl⟩
    rw [← dilate_clamp]
    exact ⟨_, B.map_point_smul p x (le_max_right ..)⟩
  pair_add := by
    rintro _ _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ ⟨z,rfl⟩
    rw [← B.map_point_add, B.pairing_point', B.pairing_point', B.pairing_point',
      p.dot_add_left, mul_add]

open Word
variable {K ι : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [Fintype ι]

private lemma ink_page (n : ℕ) {f g : ℝ → Submodule K (ι → K)}
    (hf : Antitone f) (hg : Antitone g) :
    ∃ (α : Type) (_ : Fintype α) (q : Page (ι → Word K n) α),
      ∀ z ∈ Set.range f ∪ Set.range g, ∃ s, ink n z = q.part s := by
  let r := fun z : Submodule K (ι → K) => (wordAnn n z).toAddSubgroup
  have hr : Antitone r := fun _ _ h => wordAnn_anti h
  obtain ⟨_,_,q,s,_,_,_,hs⟩ := Reading.exists_coset_page _ _
    (hr.comp hf).isChain_range (hr.comp hg).isChain_range
  refine ⟨_,inferInstance,q, fun z hz => ⟨s (r z), ?_⟩⟩
  rw [hs]
  · ext; rw [same_ink, Reading.coset_same]; rfl
  · rcases hz with ⟨x,rfl⟩|⟨x,rfl⟩
    · exact .inl ⟨x,rfl⟩
    · exact .inr ⟨x,rfl⟩

variable [Finite Ω] {n : ℕ} (P : Palette Ω K ι n) (c : Chunks n)

lemma Palette.plain {f g : ℝ → Submodule K (ι → K)}
    (hf : Antitone f) (hg : Antitone g) :
    ∃ s : Set X, Plain s ∧ B (P.stairs c) ∈ s ∧
      (∀ t, B (P.read c (f t)).point ∈ s) ∧
      (∀ t, B (P.read c (g t)).point ∈ s) := by
  obtain ⟨_,_,q,h⟩ := ink_page c.b hf hg
  refine ⟨_, page_plain B (P.page c q), ?_, fun t => ?_, fun t => ?_⟩
  · rw [P.stairs_eq c q]; exact ⟨_,rfl⟩
  · obtain ⟨_,hs⟩ := h _ (.inl ⟨t,rfl⟩)
    rw [P.read_eq c _ _ _ hs]; exact ⟨_,rfl⟩
  · obtain ⟨_,hs⟩ := h _ (.inr ⟨t,rfl⟩)
    rw [P.read_eq c _ _ _ hs]; exact ⟨_,rfl⟩

omit [CAT0Cone X] in
lemma Palette.pair (W V : Submodule K (ι → K)) :
    pairing (B (P.read c W).point) (B (P.read c V).point) =
      B.rate * (c.k * margin c.b W V) := by
  obtain ⟨_,_,q,h⟩ := ink_page c.b (f := fun _ => W) (g := fun _ => V)
    antitone_const antitone_const
  obtain ⟨_,hs⟩ := h W (.inl ⟨0,rfl⟩)
  obtain ⟨_,ht⟩ := h V (.inr ⟨0,rfl⟩)
  rw [P.read_eq _ _ _ _ hs, P.read_eq _ _ _ _ ht, B.pairing_point', P.dot_repeat,
    margin_eq_dot _ _ _ _ _ hs ht]
end OAI.NumberTheory.Langlands.WeightMonodromy.Twin

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Record
open _root_.Filter _root_.NumberField Panel
open scoped Model

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] {A : ArrayPair F E} (R : Record A)

abbrev cone (i) := Score2 (R.S.cuts.L i)

def bass : Bass U.ultra R.cone R.S.Flag where
  rep := R.S.cuts.lim.Rep
  exists_rep := R.S.cuts.lim.lift_rep R.S.cuts.lim_surjective
  dist_rep ha hb := by simpa using ha.tendsto_dist hb
  zero := R.S.cuts.lim.rep_zero
  add ha hb := by simp_rw [Score2.coneAdd_eq]; exact ha.add hb
  smul ha t := by simp_rw [Score2.dilate_eq]; exact ha.scale tendsto_const_nhds

lemma rep : R.bass.rep = R.S.cuts.lim.Rep := rfl

variable (h : A.Fits) (q : Bool) (c : (n : ℕ) → Chunks ((A.s q).prec n))

abbrev logbook (i) : Book (A.Ω (R.n i)) (R.cone i) := (R.S.P i).book (R.S.X i)

def read (W : (A.s q).L) (i) : Reading (A.Ω (R.n i)) :=
  (A.pal h q _).read (c _) ((A.s q).R.splay W)

def score (W : (A.s q).L) : R.S.Flag :=
  R.S.book fun i => (R.read h q c W i).point

def shade (W : (A.s q).L) (i) : R.cone i :=
  R.logbook i (R.read h q c W i).point

def stairs (i) : R.cone i := R.logbook i ((A.pal h q _).stairs (c _))

variable [Session.API] [BookAPI]

lemma display (hc : Tendsto (fun n => (c n).b) atTop atTop) :
    Display R.bass (R.stairs h q c) (R.score h q c) (R.shade h q c) where
  finite := Model.finite
  rep W := by
    rw [R.rep]
    exact R.S.spec.rep_book (R.mild (x := R.read h q c W))
  pair W V := by
    let e := (A.s q).R.splay
    have hp := (margin_limit c hc (e W) (e V)).comp R.large
    rw [← e.map_inf, ← Model.rk_eq, (A.s q).R.rk_splay] at hp
    refine hp.congr fun i => ?_
    rw [shade, shade, read, read, Palette.pair, logbook, book_rate,
      (R.scene i).length, one_mul, R.rate]
    rfl
  joint f g := by
    have hh (z : cube (A.s q).L) : Antitone (fun t => (A.s q).R.splay (z.1.ge t)) :=
      (A.s q).R.splay.monotone.comp_antitone z.1.ge_antitone
    exact Eventually.of_forall fun i =>
      (A.pal h q _).plain (R.logbook i) (c _) (hh f) (hh g)

lemma solid_maps : MapsCube (R.solid h q) :=
  (R.display h q (fun _ => Chunks.whole _) (A.s q).prec_top).maps

omit [Session.API] [BookAPI] in
lemma mix_bump [EvalAPI] {Ω : Type} [Finite Ω] [Nonempty Ω]
    {C D : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
    [Abel D] [Measured D] [LengthComplete D]
    (P : Panel Ω C D) {X : C} {J : Type} [Fintype J] (L : Split X J)
    {x : J → BookPoint Ω} {y z : BookPoint Ω}
    (hb : ∀ j, EqualBump z y (x j)) :
    coneAdd (P.eval L.layout x) (P.book X z) =
      coneAdd (P.book X y) (P.book X z) := by
  rw [← P.evalSpec.split_const L, ← P.evalSpec.split_const L, P.evalSpec.split,
    P.evalSpec.split, P.evalSpec.split, ← dist_eq_zero, ← sq_eq_zero_iff,
    P.evalSpec.mix_dist_add]
  apply Finset.sum_eq_zero
  intro j _
  rw [(hb j).add, dist_self]
  norm_num

variable [EvalAPI] {ψ : AbsGal F}

def bump := R.bass.bump (R.stairs h q c)

omit [BookAPI] in
lemma bump_paint (b : R.Band ψ) (W : ∀ i, b.J i → (A.s q).L) (V : (A.s q).L)
    (hink : ∀ i j, ink (c (R.n i)).b ((A.s q).R.splay (W i j)) =
      ink (c (R.n i)).b ((A.s q).R.splay V)) :
    R.bump h q c (b.paint h q W) = R.bump h q c (R.score h q c V) := by
  let x i j := A.solid h q (R.n i) (W i j)
  let y := R.read h q c V
  have ha := R.S.spec.rep_eval b.clean (R.calm (x := x))
  have hb := R.S.spec.rep_book (R.mild (x := y))
  rw [← R.rep] at ha hb
  refine R.bass.bump_eq _ ha hb (.of_forall fun i => ?_)
  let z := (A.pal h q _).stairs (c (R.n i))
  refine mix_bump (R.S.P i) (b.split i) (x := fun j => (x i j).point)
    (y := (y i).point) (z := z) fun j => ?_
  exact (A.pal h q _).carry (c (R.n i)) _ _ (hink i j)

variable [Session.Moves]

def readout (v : FinPlace F) (p : Polynomial (𝓞 E)) :=
  colorCube (R.solid h q) ((A.s q).center v p)

lemma centers (v : FinPlace F) (p : Polynomial (𝓞 E))
    (b : ∀ g : AbsGal F, R.Band (g * v.aFrob * g⁻¹)) :
    Centers (fun g => interp (R.home h q) ((b g).shear h p (R.home h q)) (1/2))
      (R.readout h q v p) := by
  let u (_ : AbsGal F) := (A.s q).rear
  let w g := (A.s q).ray (g * v.aFrob * g⁻¹) p
  let c := (A.s q).chunks
  have hc : Centers (fun g => beat (u g) (w g)) ((A.s q).center v p) :=
    geoCenter_centers (beat_bound u w)
  refine echo (u := u) (v := w) (l := fun _ => R.home h q)
    (g := fun g => (b g).shear h p (R.home h q))
    (R.display h q c chunk_top) (R.solid_maps h q) hc ?_ ?_ ?_
  · intro g
    obtain ⟨f,hf,h0,hs,hl,hr⟩ := (b g).correction h q p
    exact ⟨f,hf,h0, fun t => hs _ fun a => Model.invariant _ _ _ a t,hl,hr⟩
  · intro g
    rw [home, ← (b g).paint_const]
    exact R.bump_paint h q c (b g) _ _ fun _ _ => rfl
  · intro g
    rw [(b g).shear_home]
    exact R.bump_paint h q c (b g) _ _ fun i j => A.ink_ray q ((b g).approx i j) p

variable {R h}

lemma Lens.slider_readout (l : R.Lens h) (v : FinPlace F) (p : Polynomial (𝓞 E))
    (hv : ∀ g : AbsGal F, l.Sees (g * v.aFrob * g⁻¹)) :
    ∃ x : R.S.Flag, ∀ q, Slider l.C (l.L q) x (R.readout h q v p) := by
  choose b hb using hv
  let z g := interp l.x ((b g).shear h p l.x) (1/2)
  refine ⟨geoCenter (Set.range z), fun q =>
    centers_slider (x := z) ?_ (R.centers h q v p b)⟩
  intro g
  exact (l.slider q).interp (l.sheared (hb g) q p) (by norm_num) (by norm_num)

public theorem Lens.multi (l : R.Lens h) (v u : FinPlace F) (p r : Polynomial (𝓞 E))
    (hv : ∀ g : AbsGal F, l.Sees (g * v.aFrob * g⁻¹))
    (hu : ∀ g : AbsGal F, l.Sees (g * u.aFrob * g⁻¹)) :
    dist ((A.s false).center v p) ((A.s false).center u r) =
      dist ((A.s true).center v p) ((A.s true).center u r) := by
  obtain ⟨x,hx⟩ := l.slider_readout v p hv
  obtain ⟨y,hy⟩ := l.slider_readout u r hu
  have hd (q) : dist ((A.s q).center v p) ((A.s q).center u r) = dist x y := by
    rw [← (R.solid_maps h q).isometry.dist_eq]
    exact (hx q).dist (hy q)
  rw [hd, hd]

omit [EvalAPI] in
public theorem Lens.single (l : R.Lens h) (v : FinPlace F) (p : Polynomial (𝓞 E))
    (hv : l.Sees v.aFrob) :
    (A.s false).rank v p = (A.s true).rank v p := by
  obtain ⟨b,hb⟩ := hv
  have hd (q) : dist l.x (b.shear h p l.x) ^ 2 = 2 * (A.s q).rank v p := by
    rw [← (l.slider q).dist (l.sheared hb q p)]
    obtain ⟨f,hf,_,_,hl,hr⟩ := b.correction h q p
    rw [← hr]
    conv_lhs => lhs; lhs; rw [← hl]
    have hs := R.solid_maps h q
    rw [hf.dist_eq, home, ← hs.color_tag, ← hs.color_tag ((A.s q).ray _ _),
      hs.isometry.dist_eq]
    exact Model.dist_ray (A.s q).R.rep v.aFrob ((A.s q).play p)
  exact_mod_cast mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) ((hd false).symm.trans (hd true))

end OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Record

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Twin
open Vertical Panel Record

public theorem goal [BookAPI] [EvalAPI] [Session.API] [Session.Moves]
    [Session.FrameAPI] [Record.TileAPI]
    (vtx : Vertical.API) (pad : SparsePadding.{0}) : Goal := by
  constructor
  · intro F E _ _ _ _ s t v S u h hs p
    revert s t
    refine @pair_cases F E _ _ _ _ _ (fun _ _ e h => (e h.symm).symm) ?_
    intro A h
    obtain ⟨R,hT,good⟩ := sparse_record vtx pad h hs
    have hv : v ∈ R.T := by simp [hT]
    have hm : R.Height u := by simpa using good 0 le_rfl
    have live : R.Live := ⟨v, u, hv, hm⟩
    obtain ⟨l,hl⟩ := sees_single live.fits hv (.refl _) hm
      (good _ (Real.log_nonneg (by exact_mod_cast v.one_lt_q.le)))
    exact l.single v p hl
  · intro F E _ _ _ _ s t v w h p q
    revert s t
    refine @pair_cases F E _ _ _ _ _ (fun _ _ e h => (e h.symm).symm) ?_
    intro A h
    obtain ⟨R,hT,good⟩ := long_record vtx pad h
    have hv : v ∈ R.T := by simp [hT]
    have hw : w ∈ R.T := by simp [hT]
    have hm : R.Height (fun i => early (R.n i)) := by simpa using good 1 le_rfl 0 le_rfl
    have live : R.Live := ⟨v, _, hv, hm⟩
    let l := live.lens live.fits
    have hl x (hx : x ∈ R.T) g : l.Sees (g * x.aFrob * g⁻¹) := by
      refine sees_multi _ live hx (isConj_iff.mpr ⟨g,rfl⟩) hm ?_ ?_
      · simpa using good 1 le_rfl (Real.log x.q)
          (Real.log_nonneg (by exact_mod_cast x.one_lt_q.le))
      · simpa using good 10 (by norm_num) 0 le_rfl
    exact l.multi v w p q (hl v hv) (hl w hw)

end OAI.NumberTheory.Langlands.WeightMonodromy.Twin
