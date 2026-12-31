module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.StableWire
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.AccessAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.CrossMap

/-!
# Stable vectors on wires

Compatibility under changing wire is proved using conjugation: two arbitrary
words with isomorphic carriers can be moved apart and juxtaposed; the symmetry
(combined with those isomorphisms) then interchanges the two actions.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame

open scoped Ac
open Shadow Forms CategoryTheory

variable {k : Type} [Field k] {G : Ground} {A : Arena G}
  {W : Wires A k} {P : Pool W.Live} {d : Model k P}
  {F : W.Frame d} {s : Scores A d.R}

variable {R S T : CommAlgCat.{0} k}

private abbrev merge (u v : P.Word) : P.Word :=
  (u.move P.fork.l).pair (v.move P.fork.r) (by
    rw [u.rows_move, v.rows_move, Finset.disjoint_left]
    intro i hi hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨j,_,h⟩ := Finset.mem_map.mp hj
    exact P.fork.apart i j h.symm)

section Sound

variable [W.Laws] (h : F.Sound)

private lemma place_left (u v : P.Word) (x : W.End u.obj) :
    h.place (merge u v) (KEnd.left _ u.obj v.obj x) =
      d.move P.fork.l (h.place u x) := by
  rw [h.place_apply, KEnd.hom_left, h.place_apply, h.move]
  exact (h.pair _ _ _ _ _).trans (by rw [h.aid, mul_one])

private lemma place_right (u v : P.Word) (x : W.End v.obj) :
    h.place (merge u v) (KEnd.right _ u.obj v.obj x) =
      d.move P.fork.r (h.place v x) := by
  rw [h.place_apply, KEnd.hom_right, h.place_apply, h.move]
  exact (h.pair _ _ _ _ _).trans (by rw [h.aid, one_mul])

end Sound

variable [W.Laws]

/-- Left and right actions on isomorphic carriers are conjugate. -/
private lemma flip (X Y : W.C) (e : IsoA X Y) (he : W.score.rat e.hom) :
    ∃ c d : W.End (X ⊗ₒ Y), W.score.rat (KEnd.hom c) ∧ c*d = 1 ∧ d*c = 1 ∧
      ∀ x y, KEnd.hom x ≫ₐ e.hom = e.hom ≫ₐ KEnd.hom y →
        KEnd.right _ X Y y = c * KEnd.left _ X Y x * d := by
  let t := (tBraid X Y).trans (e.symm.tensor e)
  refine ⟨KEnd.hom.symm t.hom, KEnd.hom.symm t.inv, ?_, ?_, ?_, ?_⟩
  · exact W.seq.rat (W.clear_tBraid X Y).rat (W.tensorFacts ((W.inverse e).rat he) he).rat
  · exact t.inv_hom
  · exact t.hom_inv
  intro x y hxy
  apply KEnd.ext
  rw [KEnd.hom_right, KEnd.hom_mul, KEnd.hom_mul, KEnd.hom_left,
    RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  have hc : (KEnd.hom x ▷ₐ Y) ≫ₐ t.hom = t.hom ≫ₐ (X ◁ₐ KEnd.hom y) := by
    simp only [t, IsoA.trans, IsoA.tensor]
    rw [← Mor.seq_assoc, tBraid_nat, Mor.seq_assoc, Mor.seq_assoc, tMap_seq_tMap,
      tMap_seq_tMap, hxy, Mor.aid_seq, Mor.seq_aid]
  rw [hc]
  simp

variable [Points k] [Points.HeightAPI k]
  [s.Play d] [(s.meter k).Regular] [(s.meter k).Carries (s.meter k).height]

private lemma compare (h : F.Good s)
    (u v : P.Word) (e : IsoA u.obj v.obj) (he : W.score.rat e.hom)
    {ρ : R →ₐ[k] W.End u.obj} {σ : R →ₐ[k] W.End v.obj}
    (hr : (W.meter _).Rational ρ) (hs : (W.meter _).Rational σ)
    (hf : ∀ x, KEnd.hom (ρ x) ≫ₐ e.hom = e.hom ≫ₐ KEnd.hom (σ x))
    (p : Phi R) :
    (s.meter k).v d ((h.toSound.place u).comp ρ) p =
      (s.meter k).v d ((h.toSound.place v).comp σ) p := by
  have := s.hasSt
  obtain ⟨c,d',hc,hcd,hdc,hflip⟩ := flip _ _ e he
  let f := h.toSound.place (merge u v)
  have hcd' : f c * f d' = 1 := by rw [← map_mul, hcd, map_one]
  have hdc' : f d' * f c = 1 := by rw [← map_mul, hdc, map_one]
  have h₁ := h.place_rat _ hr
  have h₂ := h.place_rat _ hs
  rw [← h₁.v_move d P.fork.l, ← h₂.v_move d P.fork.r]
  symm
  have hc' : s.rat (f c) := (h.pres _).rat_iff.mpr hc
  apply s.v_conj (s.meter_compatible.rat_move h₁ _) hc' hcd' hdc'
  intro x
  simp only [AlgHom.comp_apply, ← place_right h.toSound u v, ← place_left h.toSound u v]
  rw [hflip _ _ (hf x), map_mul, map_mul]

omit [W.Laws] [Points k] [Points.HeightAPI k] in
private lemma here (X : W.Live) (P : Pool W.Live) : ∃ i, P.wire i = X :=
  by simpa using P.fresh_finset ∅ X

private abbrev hereWord (P : Pool W.Live) {X : W.C} (hX : 0 < W.size X) : P.Word :=
  P.single _ _ (here ⟨X, hX⟩ P).choose_spec

omit [Points.HeightAPI k] [s.Play d] [(s.meter k).Regular] [(s.meter k).Carries (s.meter k).height] in
private lemma wire (h : F.Good s) {X : W.C} (hX : 0 < W.size X) (ρ : R →ₐ[k] W.End X) :
    F.vWire (s.meter k) X ρ =
      (s.meter k).v d ((h.toSound.place (hereWord P hX)).comp ρ) := by
  rw [vWire, dite_eq_left h.toSound, dite_eq_left hX, dite_eq_left (here _ P)]

private lemma place (h : F.Good s) (w : P.Word)
    {ρ : R →ₐ[k] W.End w.obj} (hr : (W.meter _).Rational ρ)
    (p : Phi R) :
    (s.meter k).v d ((h.toSound.place w).comp ρ) p =
      F.vWire (s.meter k) w.obj ρ p := by
  rw [wire h (word_pos w)]
  exact compare h w (hereWord P (word_pos w)) (.refl _) (W.clear_aid _).rat hr hr (by simp) p

omit [Points.HeightAPI k] [s.Play d] [(s.meter k).Regular] [(s.meter k).Carries (s.meter k).height]
    [Points k] in
private lemma through (h : F.Good s) (w : P.Word) :
    (W.meter w.obj).Through (s.meter k) 1 (h.toSound.place w) where
  nonneg := zero_le_one
  one := map_one _
  mul _ _ := map_mul _ _ _
  rat := fun hx => (h.pres w).rat_iff.mpr hx
  bound := by
    refine ⟨0, fun x hx => ?_⟩
    change |s.height (F.put w (KEnd.hom x)) - _| ≤ 0
    have hx' : W.score.rat (KEnd.hom x) := hx
    rw [(h.pres w).height hx', meter_height]
    simp [div_eq_mul_inv]

omit [Points k] [Points.HeightAPI k] in
public lemma Sound.lift_word (h : F.Sound) (w : P.Word)
    {R : Type} [CommRing R] [Algebra k R] (ρ : R →ₐ[k] d.R)
    (hr : ∀ x, ρ x ∈ d.onWord w.rows) :
    ∃ σ : R →ₐ[k] W.End w.obj, (h.place w).comp σ = ρ := by
  let e := AlgEquiv.ofInjective (h.place w) (fun _ _ he => KEnd.ext (h.inj w he))
  have hmem x : ρ x ∈ (h.place w).range := by
    obtain ⟨f,hf⟩ := h.exists_put w (hr x)
    exact ⟨KEnd.hom.symm f, hf⟩
  refine ⟨e.symm.toAlgHom.comp (ρ.codRestrict _ hmem), AlgHom.ext fun x => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply ⟨ρ x,hmem x⟩)

variable [Points.AccessAPI k]

omit [Points.HeightAPI k] in
public lemma Sound.phi_word (h : F.Sound) (ρ : R →ₐ[k] d.R) (p : Phi R) :
    ∃ (w : P.Word) (S : CommAlgCat.{0} k) (f : S ⟶ R) (σ : S →ₐ[k] W.End w.obj) (q : Phi S),
      (h.place w).comp σ = ρ.comp f.hom ∧ Phi.map f q = p := by
  obtain ⟨t,ht,hp⟩ := p.finite_supp
  obtain ⟨s,hw⟩ : ∃ s, ∀ x ∈ t, ρ x ∈ d.onWord s := by
    clear hp
    induction t,ht using Set.Finite.induction_on with
    | empty => exact ⟨∅, by simp⟩
    | @insert x t _ _ ih =>
      classical
      obtain ⟨u,hu⟩ := d.cover (ρ x)
      obtain ⟨v,hv⟩ := ih
      refine ⟨u ∪ v, fun y hy => ?_⟩
      rcases hy with rfl|hy
      · exact d.mono Finset.subset_union_left hu
      · exact d.mono Finset.subset_union_right (hv y hy)
  obtain ⟨w,rfl⟩ := P.exists_word s
  let A := (d.onWord w.rows).comap ρ
  let f : CommAlgCat.of k A ⟶ R := CommAlgCat.ofHom A.val
  obtain ⟨σ,hσ⟩ := h.lift_word w (ρ.comp f.hom) (fun x => x.2)
  obtain ⟨q,hq⟩ := hp f Subtype.val_injective (fun x hx => ⟨⟨x,hw x hx⟩,rfl⟩)
  exact ⟨w,_,f,σ,q,hσ,hq⟩

omit [Points.AccessAPI k] in
private lemma added (h : F.Good s) (w : P.Word)
    {ρ : R →ₐ[k] d.R} {σ : R →ₐ[k] W.End w.obj}
    (hr : (s.meter k).Rational ρ)
    (a : P.Move) (hs : ∀ x, h.toSound.place w (σ x) = d.move a (ρ x)) (p : Phi R) :
    F.vWire (s.meter k) w.obj σ p = (s.meter k).v d ρ p := by
  have := s.hasSt
  have hr' : (s.meter k).Rational ((d.move a).comp ρ) :=
    s.meter_compatible.rat_move hr _
  have he : (h.toSound.place w).comp σ = (d.move a).comp ρ := AlgHom.ext hs
  rw [← he] at hr'
  have hs' : (W.meter w.obj).Rational σ := fun x => (h.pres _).rat_iff.mp (hr' x)
  rw [← place h w hs', he, hr.v_move]

public lemma Good.wireStable (h : F.Good s)
    (reg : ∀ X, 0 < W.size X → (W.meter X).Regular)
    (carries : ∀ X, 0 < W.size X → (W.meter X).Carries (W.meter X).height) :
    F.WireStable (s.meter k) := by
  have := s.hasSt
  constructor
  · apply ((s.meter k).dense_v d).mono
    rintro _ ⟨R,ρ,hr,p,rfl⟩
    obtain ⟨w,S,f,σ,q,he,rfl⟩ := h.toSound.phi_word ρ p
    have hr' := hr.comp f
    rw [← he] at hr'
    have hs : (W.meter w.obj).Rational σ := fun x => (h.pres w).rat_iff.mp (hr' x)
    refine ⟨w.obj, word_pos w, S, σ, hs, q, ?_⟩
    rw [← place h w hs, he, hr.v_comp]
  · intro _ w R ρ hr
    exact place h _ hr
  · intro X hX R S ρ hr f p
    rw [wire h hX, wire h hX]
    exact (h.place_rat (hereWord P hX) hr).v_comp d f p
  · intro X hX R ρ hr p
    rw [wire h hX]
    exact (h.place_rat (hereWord P hX) hr).v_i d p
  · intro X hX R ρ hr p
    let u := hereWord P hX
    have := reg u.obj hX
    have := carries u.obj hX
    rw [wire h hX]
    apply ((h.place_rat u hr).v_le d p).trans
    rw [(through h u).q hr (fun _ => rfl), one_mul]
  · intro X Y hX hY R ρ hr p
    rw [wire h hX]
    exact added h (merge (hereWord P hX) (hereWord P hY))
      (h.place_rat _ hr) _ (fun x => place_left h.toSound _ _ _) p
  · intro X Y hX hY S σ hs p
    rw [wire h hY]
    exact added h (merge (hereWord P hX) (hereWord P hY))
      (h.place_rat _ hs) _ (fun x => place_right h.toSound _ _ _) p
  · intro X Y hX e he R ρ hr p
    have hY : 0 < W.size Y := by rw [← W.size_iso e]; exact hX
    rw [wire h hX, wire h hY]
    symm
    apply compare h _ _ e he hr
    · intro x
      exact W.seq.rat ((W.inverse e).rat he) (W.seq.rat (hr x) he)
    · intro x
      exact (e.hom_inv_seq _).symm
  · intro X Y hX hY R S T ρ σ τ hr hs ht f g hf hg p p'
    rw [wire h hX, wire h hY]
    let u := hereWord P hX
    let v := hereWord P hY
    let w := merge u v
    have := reg w.obj (word_pos w)
    have := carries w.obj (word_pos w)
    rw [(h.place_rat u hr).v_inner d (h.place_rat v hs) (h.place_rat w ht)
      f g _ _ P.fork.apart]
    · rw [(through h w).bil ht (fun _ => rfl), one_mul]
    · intro x
      rw [AlgHom.comp_apply, hf]
      exact place_left h.toSound ..
    · intro x
      rw [AlgHom.comp_apply, hg]
      exact place_right h.toSound ..
