module

public import OAI.NumberTheory.Langlands.LatticeModifications.Native

/-!
# Integer changes of auxiliary frame

Transporting the native scalar test.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Tags

variable {n : ℕ} {E : Type}

abbrev Decor (P : Profile n E) := (i : P.Aux) → Gauge (P.dim i+1) Unit ℤ

variable {P : Profile n E} (b : Decor P)

private theorem cast {A R : Type} [CommRing A] [CommRing R]
    (f : A →+* R) (x : Gauge n E ℤ) :
    Gauge.map f (Gauge.map (Int.castRingHom A) x) = Gauge.map (Int.castRingHom R) x := by
  rw [← Gauge.map_comp_apply, Subsingleton.elim (f.comp _) (Int.castRingHom R)]

variable {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
  {B S : Type} [CommRing B] [CommRing S] [Algebra B S]
  {D : Tags P A R} {D' : Tags P B S}

namespace String
variable (x : D.String)

def adorn : D.String where
  lat := x.lat
  aux i := Gauge.map (Int.castRingHom R) (b i) • x.aux i
  start := x.start
  leg := x.leg
  auxMod i := by
    obtain ⟨z,h⟩ := (Step.modifies_mk ..).mp (x.auxMod i)
    refine (Step.modifies_mk ..).mpr ⟨Gauge.map (Int.castRingHom A) (b i) * z,?_⟩
    rw [← h,map_mul,cast,one_mul,one_mul,Coset.smul_mk,mul_assoc]

lemma adorn_one : adorn 1 x = x := by
  refine String.ext rfl (funext fun i => ?_)
  simp only [adorn,Pi.one_apply,map_one,one_smul]

lemma adorn_mul (c : Decor P) : adorn (b*c) x = adorn b (adorn c x) := by
  refine String.ext rfl (funext fun i => ?_)
  simp only [adorn,Pi.mul_apply,map_mul,mul_smul]

lemma adorn_inv : adorn b (adorn b⁻¹ x) = x := by
  rw [← adorn_mul, mul_inv_cancel, adorn_one]

lemma inv_adorn : adorn b⁻¹ (adorn b x) = x := by
  rw [← adorn_mul, inv_mul_cancel, adorn_one]

lemma map_adorn (f : Hom D D') : map f (adorn b x) = adorn b (map f x) := by
  refine String.ext rfl (funext fun i => ?_)
  simp only [adorn,map_aux,Hom.coset,Coset.map_smul,cast]

end String

namespace Framed

def adornData (x : D.Framed) : P.VertexData A where
  fst
    | .inl i => x.data.before (.inl i)
    | .inr i => Gauge.map (Int.castRingHom A) (b i) * x.data.before (.inr i)
  snd := x.data.last

lemma exists_adorn (x : D.Framed) :
    ∃ y : D.Framed, y.data = adornData b x ∧ y.close = x.close ∧ y.latFrame = x.latFrame :=
  exists_framed _ _ _ x.latFrame_zero x.latFrame_succ x.close_eq

def adorn (x : D.Framed) := (exists_adorn b x).choose

variable (x : D.Framed)

lemma adorn_data : (adorn b x).data = adornData b x := (exists_adorn b x).choose_spec.1

lemma adorn_close : (adorn b x).close = x.close := (exists_adorn b x).choose_spec.2.1

lemma adorn_latFrame : (adorn b x).latFrame = x.latFrame := (exists_adorn b x).choose_spec.2.2

lemma adorn_string : (adorn b x).string = x.string.adorn b := by
  refine String.ext (funext fun j => ?_) (funext fun i => ?_)
  · simp only [String.adorn, string_lat, adorn_latFrame]
  · simp only [String.adorn, string_aux, auxFrame_eq, adorn_data, adornData, Profile.VertexData.before, map_mul, cast,
      Coset.smul_mk, mul_assoc]

lemma map_adorn (f : Hom D D') : map f (adorn b x) = adorn b (map f x) := by
  refine Framed.ext ?_ (by rw [map_close, adorn_close, adorn_close, map_close])
  rw [map_data, adorn_data, adorn_data]
  refine Profile.VertexData.ext ?_ rfl
  rintro (i|i)
  · rfl
  · rw [Profile.VertexData.before_map]
    simp only [adornData, map_data, Profile.VertexData.before, map_mul,cast]
    rfl

end Framed
end Tags

namespace Wall.Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  {C : Scene S F} {Q : Osc F} (b : (i : R.I) → Tags.Decor (S.profile i))

namespace MerTune

def adorn (x : C.MerTune Q) : C.MerTune Q := fun i => (x i).adorn (b i)

lemma map_adorn (x : C.MerTune Q) {Q' : Osc F} (f : Osc.Hom Q Q') :
    (x.adorn b).map f = (x.map f).adorn b :=
  funext fun _ => Tags.Framed.map_adorn ..

lemma close_adorn (x : C.MerTune Q) :
    (x.adorn b).close = x.close :=
  funext fun _ => Tags.Framed.adorn_close ..

private def paint (i : R.I) : (j : (S.profile i).Panel) →
    Gauge ((S.profile i).size j) ((S.profile i).Factors j) ℤ
  | .inl _ => 1
  | .inr j => b i j

private lemma tail_adorn (x : C.MerTune Q) (ij : S.Panel) :
    (x.adorn b).tail ij = Gauge.map (Int.castRingHom _) (paint b ij.1 ij.2) * x.tail ij := by
  rcases ij with ⟨i, j|j⟩ <;>
    simp only [tail, adorn, paint, Tags.Framed.prev, Tags.Framed.adorn_latFrame,
      Tags.Framed.adorn_data, Tags.Framed.adornData, Profile.VertexData.before, map_one, one_mul,
      map_mul, Tags.cast]

private lemma zero_pole {n : ℕ} {E : Type} {A : Type} [NormedCommRing A]
    [NormOneClass A] [IsUltrametricDist A] (x : Gauge n E ℤ) :
    (Gauge.map (Int.castRingHom A) x).Pole 0 := by
  have h (y : Gauge n E ℤ) : (Gauge.matrix (Gauge.map (Int.castRingHom A) y)).Pole 0 := by
    intro e i j
    rw [Real.exp_zero]
    exact IsUltrametricDist.norm_intCast_le_one A (Gauge.matrix y e i j)
  exact ⟨h x,by rw [← map_inv]; exact h _⟩

variable {x : C.MerTune Q} {r : ℝ}

lemma Harbor.adorn {n} (hx : x.Harbor r n) : (x.adorn b).Harbor r n where
  nonneg := hx.nonneg
  balanced i := by rw [tail_adorn]; exact (zero_pole _).zero_balanced.mul (hx.balanced i)
  pole i := by rw [tail_adorn]; exact ((zero_pole _).mul (hx.pole i)).mono (zero_add _).le
  dock i := by simpa only [Attached,close_adorn] using hx.dock i

lemma Size.adorn (hx : x.Size r) : (x.adorn b).Size r where
  nonneg := hx.nonneg
  close i := by rw [close_adorn]; exact hx.close i
  tail i := by rw [tail_adorn]; exact ((zero_pole _).mul (hx.tail i)).mono (zero_add _).le
  data := {
    last i := by
      rw [MerTune.data, MerTune.adorn, Tags.Framed.adorn_data]
      exact hx.data.last i
    before i j := by
      rw [MerTune.data, MerTune.adorn, Tags.Framed.adorn_data]
      rcases j with j|j
      · exact hx.data.before i _
      · exact ((zero_pole _).mul (hx.data.before i _)).mono (zero_add _).le }

end MerTune

namespace Path

open AlgebraicGeometry.Langlands

variable {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]

def adorn (x : C.Path A) : C.Path A where
  strings z i := (x.strings z i).adorn (b i)
  tune := x.tune.adorn b
  match_strings z i := by
    rw [MerTune.map_adorn, MerTune.adorn, Tags.Framed.adorn_string,
      ← x.match_strings]
    exact Tags.String.map_adorn ..

lemma strings_adorn (x : C.Path A) (z) (i) :
    (x.adorn b).strings z i = (x.strings z i).adorn (b i) := rfl

lemma tune_adorn (x : C.Path A) :
    (x.adorn b).tune = x.tune.adorn b := rfl

lemma evalTune_adorn (x : C.Path A) (z) :
    (x.adorn b).evalTune z = (x.evalTune z).adorn b :=
  MerTune.map_adorn ..

end Path
end Wall.Scene
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type}

namespace FieldSetup.Scope.Rig

open Tags.String Tori

variable {a : l.Rig} (b : Stave S.aux ℤ) {z : S.Timbre p}

lemma adorn_shift (x : a.String z) (j : l.J) :
    ((a.cue z).shift j x).adorn b = (a.cue z).shift j (x.adorn b) :=
  Tags.String.ext rfl rfl

lemma adorn_synch {x y : a.String z} {t} (h : Synch t x y) :
    Synch t (x.adorn b) (y.adorn b) :=
  ⟨h.lat,fun i => (h.aux i).smul (Gauge.Congr.refl ..)⟩

private lemma cast_product {n : ℕ} {E A R : Type} [CommRing A] [CommRing R] [Algebra A R]
    (b c : Gauge n E ℤ) (g : Gauge n E R) :
    Gauge.map (Int.castRingHom R) b • Coset.mk A
        (Gauge.map (algebraMap A R) (Gauge.map (Int.castRingHom A) c) * g) =
      Coset.mk A (Gauge.map (algebraMap A R) (Gauge.map (Int.castRingHom A) (b*c)) * g) := by
  rw [Coset.smul_mk,Tags.cast,Tags.cast,map_mul,mul_assoc]

lemma adorn_cm (c : Stave S.aux ℤ) :
    (a.cm c z).adorn b = a.cm (b*c) z := by
  refine Tags.String.ext rfl (funext fun i => ?_)
  exact cast_product (b i) (c i) _

lemma tested_adorn {u : a.U z} {k C} (h : Tested u k C) :
    Tested (a := a) (fun d x => u d (x.adorn b)) k C := by
  obtain ⟨r,p,h⟩ := h
  change Tests .. at h
  refine ⟨r,p,⟨?_,?_,?_⟩⟩
  · intro d hd
    obtain ⟨t,e⟩ := h.lower d hd
    exact ⟨t,fun _ hx => e _ hx⟩
  · intro d x j
    rw [adorn_shift, h.shift]
  · intro d hd X g s hs har size hx t ht
    let w : (i : (l.roster Unit).I) → Tags.Decor
        ((a.shape.one a.side a.neutral).profile i) := fun _ => b
    have step := h.arc d hd X (g.adorn w) s hs
    simp only [Wall.Scene.Path.strings_adorn, Wall.Scene.Path.Harbor,
      Wall.Scene.Path.tune_adorn] at step
    refine step ?_ ?_ ?_ t ?_
    · apply Wall.Scene.MerTune.Harbor.adorn
      exact har
    · exact size.adorn w
    · intro x
      exact hx x
    · rw [Wall.Scene.Path.evalTune_adorn]; exact ht.adorn w

def adorn_aux (x : a.String z) : a.String z := x.adorn b

lemma lowPaint {E C price t h P list} (st : Stencil a.native E C price t h P list)
    (hz : P z) (k : ℕ) {u : a.U z} (hu : Tested u (E k) C)
    (d) (hd : d ∈ levels S k) (x : a.String z) (hx : x.Bounded k) :
    ∃ c ∈ list, ∃ e ∈ levels S (E k), ∀ D ≥ t, ∀ y : a.String z,
      Synch t (adorn_aux b (c.y z)) y → ∃ x', Synch D y x' ∧ u e x' ≤ u d x + price * D := by
  have inv (x : a.String z) : adorn_aux b⁻¹ (adorn_aux b x) = x := inv_adorn _ x
  have can (x : a.String z) : adorn_aux b (adorn_aux b⁻¹ x) = x := adorn_inv _ x
  obtain ⟨c,hc,e,re,w⟩ := st.low hz k (fun d v => u d (adorn_aux b v)) (tested_adorn b hu)
    d hd (adorn_aux b⁻¹ x) hx
  refine ⟨c,hc,e,re.tier,?_⟩
  intro D hD y near
  obtain ⟨x',hx',bid⟩ := w D hD (adorn_aux b⁻¹ y) (by rw [← inv (c.y z)]; exact adorn_synch b⁻¹ near)
  refine ⟨adorn_aux b x', ?_, bid.trans ?_⟩
  · rw [← can y]; exact adorn_synch b hx'
  · exact add_le_add_left (re.bass_le.trans_eq (congrArg (u d) (can x))) _

end FieldSetup.Scope.Rig
end OAI.NumberTheory.Langlands.LatticeModifications
