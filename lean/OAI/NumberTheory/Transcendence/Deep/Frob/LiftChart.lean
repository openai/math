module

public import OAI.NumberTheory.Transcendence.Deep.Frob.LiftSquare
public import OAI.NumberTheory.Transcendence.Deep.Frob.Free
public import OAI.NumberTheory.Transcendence.Deep.Frob.Localized

/-!
# Recognizing log lift coordinates

* Strict base change with the target a localization of the tensor product.
* Strict maps with no coordinates (étale).
* Passing from ring coordinates to log coordinates when the base log structure
  is trivial and a free chart is given on the target.
-/

@[expose] public section
noncomputable section

universe w

namespace RingHom

variable {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*}

/-- Full chart testing against elementwise nil thickenings. -/
structure NilCoord (f : A →+* B) (z : ι → B) : Prop where
  lift {T S : Type w} [CommRing T] [CommRing S] {g : T →+* S}
      (hs : Function.Surjective g) (hn : ∀ a, g a = 0 → IsNilpotent a)
      {a : A →+* T} {b : B →+* S} (he : g.comp a = b.comp f)
      (t : ι → T) (ht : ∀ i, g (t i) = b (z i)) :
      ∃ c : B →+* T, g.comp c = b ∧ c.comp f = a ∧ ∀ i, c (z i) = t i
  ext {T S : Type w} [CommRing T] [CommRing S] {g : T →+* S}
      (hs : Function.Surjective g) (hn : ∀ a, g a = 0 → IsNilpotent a)
      {a b : B →+* T} (he : g.comp a = g.comp b)
      (h : a.comp f = b.comp f) (hz : ∀ i, a (z i) = b (z i)) :
      a = b

def NilEt (f : A →+* B) : Prop := NilCoord.{w} f (ι := Empty) Empty.elim

end RingHom

namespace OAI.NumberTheory.Transcendence

open PLRing

/-- Tuple of log elements and ring elements. -/
def PLRing.logTerms (P : PLRing) {ι κ : Type*} (x : ι → P.M) (y : κ → P.A) :
    ι ⊕ κ → P.Term :=
  Sum.elim (Sum.inr ∘ x) (Sum.inl ∘ y)

namespace PLRing.Hom

variable {P Q P' Q' : PLRing} {f : P.Hom Q}
variable {ι κ : Type*} {z : ι → Q.Term}

/-- Strict base change of coordinates. -/
lemma IsCoord.baseChange (h : IsCoord.{w} f z)
    {f' : P'.Hom Q'} {i : P.Hom P'} {j : Q.Hom Q'}
    (e : j.comp f = f'.comp i)
    (bc : RingHom.LocalizedPushout f.ring i.ring j.ring f'.ring)
    (hi : i.log.IsStrict) (hj : j.log.IsStrict) :
    IsCoord.{w} f' (j.term ∘ z) := by
  intro T S g hg
  constructor
  · intro a b he t ht
    obtain ⟨c, hc, hc', hc''⟩ := (h hg).lift
      (show g.comp (a.comp i) = (b.comp j).comp f by
        rw [← comp_assoc, he, comp_assoc, comp_assoc, e]) t (by simpa using ht)
    have : IsLocalHom g.ring := ⟨hg.unit⟩
    obtain ⟨r, hr, rj, rf⟩ := bc.lift g.ring c.ring a.ring (congrArg ring hc') b.ring
      (congrArg ring hc) (congrArg ring he)
    obtain ⟨d, rfl, dj⟩ := strict_desc hj hg.tlog c r rj
    refine ⟨d, strict_ext hj hg.slog (by rw [comp_assoc, dj, hc]) hr,
      strict_ext hi hg.tlog ?_ rf, ?_⟩
    · rw [comp_assoc, ← e, ← comp_assoc, dj, hc']
    · simpa [← dj] using hc''
  · intro a b he hf hz
    have hj' : a.comp j = b.comp j := (h hg).uniq
      (by rw [← comp_assoc, he, comp_assoc])
      (by rw [comp_assoc, comp_assoc, e, ← comp_assoc, hf, comp_assoc]) (by simpa using hz)
    exact strict_ext hj hg.tlog hj' (bc.hom_ext (congrArg ring hj') (congrArg ring hf))

lemma HasCoord.baseChange (h : HasCoord.{w} f)
    {f' : P'.Hom Q'} {i : P.Hom P'} {j : Q.Hom Q'}
    (e : j.comp f = f'.comp i)
    (bc : RingHom.LocalizedPushout f.ring i.ring j.ring f'.ring)
    (hi : i.log.IsStrict) (hj : j.log.IsStrict) :
    HasCoord.{w} f' := by
  obtain ⟨_, _, _, hz⟩ := h
  exact (hz.baseChange e bc hi hj).hasCoord

private lemma term_eq_inl {g : P.Hom Q} {t : P.Term} {a : Q.A}
    (e : g.term t = .inl a) : ∃ u, t = .inl u ∧ g.ring u = a := by
  cases t <;> simp at e
  exact ⟨_, rfl, e⟩

private lemma term_eq_inr {g : P.Hom Q} {t : P.Term} {m : Q.M}
    (e : g.term t = .inr m) : ∃ u, t = .inr u ∧ g.map u = m := by
  cases t <;> simp at e
  exact ⟨_, rfl, e⟩

lemma IsCoord.of_strict (hf : f.log.IsStrict)
    {y : ι → Q.A} (h : RingHom.NilCoord.{w} f.ring y) :
    IsCoord.{w} f (Sum.inl ∘ y) := by
  intro T S g hg
  constructor
  · intro a b he t ht
    choose u hu hu' using fun i => term_eq_inl (ht i)
    obtain ⟨r, hr, rf, ry⟩ := h.lift hg.surj hg.nil (congrArg ring he) u hu'
    obtain ⟨c, rfl, cf⟩ := strict_desc hf hg.tlog a r rf
    exact ⟨c, strict_ext hf hg.slog (by rw [comp_assoc, cf, he]) hr, cf,
      by simp [hu, ry]⟩
  · intro a b he h' hy
    exact strict_ext hf hg.tlog h'
      (h.ext hg.surj hg.nil (congrArg ring he) (congrArg ring h') (by simpa using hy))

lemma IsEt.of_strict (hf : f.log.IsStrict) (h : RingHom.NilEt.{w} f.ring) :
    IsEt.{w} f := by
  unfold IsEt
  convert IsCoord.of_strict hf h using 1

lemma IsEt.localization (hf : f.log.IsStrict) (M : Submonoid P.A)
    (hl : letI := f.ring.toAlgebra; IsLocalization M Q.A) :
    IsEt.{w} f := by
  let := f.ring.toAlgebra
  have : IsLocalization M Q.A := hl
  intro T S g hg
  constructor
  · intro a b he _ _
    have u (m : M) : IsUnit (a.ring m) := by
      apply hg.unit
      rw [← RingHom.comp_apply, show g.ring.comp a.ring = b.ring.comp f.ring from congrArg ring he]
      exact (IsLocalization.map_units Q.A m).map b.ring
    obtain ⟨c, -, cf⟩ :=
      strict_desc hf hg.tlog a (IsLocalization.lift u) (IsLocalization.lift_comp u)
    have e : (g.comp c).comp f = b.comp f := by rw [comp_assoc, cf, he]
    exact ⟨c, strict_ext hf hg.slog e (IsLocalization.ringHom_ext M (congrArg ring e)),
      cf, fun i => i.elim⟩
  · intro a b _ h _
    exact strict_ext hf hg.tlog h (IsLocalization.ringHom_ext M (congrArg ring h))

lemma IsEt.of_bijective (hf : f.log.IsStrict) (hb : Function.Bijective f.ring) :
    IsEt.{w} f := by
  let := f.ring.toAlgebra
  apply localization hf ⊥
  exact IsLocalization.of_le_isUnit_of_bijective (by simp [Algebra.algebraMapSubmonoid]) hb

lemma trivial_ext (hp : ∀ m, IsUnit (P.α m)) (hq : Q.log.IsLog)
    {f g : P.Hom Q} (e : f.ring = g.ring) : f = g := by
  refine ext e (MonoidHom.ext fun m => hq.inj ?_ ?_)
  · rw [f.log.comm]
    exact (hp m).map _
  · rw [f.log.comm, g.log.comm, e]

lemma free_ext {x : ι → P.M} (hx : P.log.IsFreeChart x) (hq : Q.log.IsLog)
    {f g : P.Hom Q} (e : f.ring = g.ring) (h : ∀ i, f.map (x i) = g.map (x i)) :
    f = g :=
  ext e (congrArg Prelog.Hom.map (hx.ext hq (φ := f.log.ofEq e) (ψ := g.log) h))
/-- Convert an ordinary chart to a log chart over trivial base,
declaring a subset of the coordinates logarithmic. -/
lemma IsCoord.of_free {x : ι → Q.M} {y : κ → Q.A}
    (hp : ∀ m, IsUnit (P.α m))
    (hx : Q.log.IsFreeChart x)
    (h : RingHom.NilCoord.{w} f.ring (Sum.elim (Q.α ∘ x) y)) :
    IsCoord.{w} f (Q.logTerms x y) := by
  intro T S g hg
  constructor
  · intro a b he t ht
    choose u hu hu' using fun i => term_eq_inr (ht (.inl i))
    choose v hv hv' using fun k => term_eq_inl (ht (.inr k))
    obtain ⟨r, hr, rf, ry⟩ := h.lift hg.surj hg.nil (congrArg ring he)
      (Sum.elim (T.α ∘ u) v) (by
        rintro (i|k)
        · show g.ring (T.α (u i)) = b.ring (Q.α (x i))
          rw [← g.comm, hu', b.comm]
        · exact hv' k)
    let c : Q.Hom T := ⟨r, hx.desc hg.tlog u fun i => (ry (.inl i)).symm⟩
    have cx (i) : c.map (x i) = u i := hx.desc_gen ..
    refine ⟨c, free_ext hx hg.slog hr ?_, trivial_ext hp hg.tlog rf, ?_⟩
    · intro i
      change g.map (c.map (x i)) = _
      rw [cx, hu']
    · rintro (i|k)
      · rw [hu]
        exact congrArg Sum.inr (cx i)
      · rw [hv]
        exact congrArg Sum.inl (ry (.inr k))
  · intro a b he h' hy
    have hm (i) : a.map (x i) = b.map (x i) := Sum.inr.inj (hy (.inl i))
    refine free_ext hx hg.tlog
      (h.ext hg.surj hg.nil (congrArg ring he) (congrArg ring h') ?_) hm
    rintro (i|k)
    · show a.ring (Q.α (x i)) = b.ring (Q.α (x i))
      rw [← a.comm, hm, b.comm]
    · exact Sum.inl.inj (hy (.inr k))

end PLRing.Hom
end OAI.NumberTheory.Transcendence
