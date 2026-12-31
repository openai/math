module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Fill
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Blank.FlatSample
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Snap.SnapNet

/-! Survey Law via Awning Law. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion Spindle Marker
open Matrix
open scoped Ac Space

set_option autoImplicit false

variable {n Λ : Type} [Fintype n] {T : Shifts Λ n}


namespace Survey.Valid

open Awning
variable [Phases] [Division] [TorsionData]
variable [Fintype Λ] {C : Ac.{0}} [Abel C] [Space C] [Measured C] {X : Λ → C}
variable {A : ∀ l, Curves n (X l)} {v : ∀ l, Slider n (X l)}
variable (h : Survey.Valid T A v) {p : n → ℤ} {d : ℤ}

include h

lemma bill p (d : ℤ) :
    ∑ l, ((d + deg (T l) p : ℤ) : ℝ) * len C (X l) =
      d * ∑ l, len C (X l) := by
  simp [add_mul,Finset.sum_add_distrib,Finset.mul_sum,h.mean]

lemma full (hp : p ≠ 0) (hd : Up T p d) (u) :
    Survey.Full (fun l => A l p d u) (fun l => d+deg (T l) p) where
  valid l := (h.optic l).valid p d u
  pos := hd.2
  cap e := by rw [h.bill]; exact h.cap _ hd.1 u e
  fill e m hi := by
    rw [h.bill]
    exact h.fill hp hd _ (fun l => by rw [Fintype.card_fin]; exact Int.toNat_of_nonneg (hd.2 l).le) e m hi

variable {L : Rows₂ n} {B : W₂} {S : ∀ l, Snap Square (X l)}

lemma along_forces (hs : Suitable T L B) (hh : High A L B S)
    (i : Fin 2) :
    let r : Fin 2 → ℤ := Pi.single i 1
    ∃ (I : Type) (_ : Fintype I) (e : I → P), ∀ l b t,
      (S l).Forces (fun j => along r b (e j)) (along r b t) := by
  intro r
  have hr : r ≠ 0 := by simp [r]
  have hl : L *ᵥ r ≠ 0 := by simp [r]; exact hs.cols i
  obtain ⟨I,_,e,he⟩ := exists_fat (fun l => deg B r + deg (T l) (L *ᵥ r))
  refine ⟨I,inferInstance,e, fun l b => Snap.forces (hh.valid l) ?_ (hh.line l r hr b)⟩
  exact ((h.full hl (up_surface hs hr) (twist B 0 r b)).chart he l).read

lemma net (hs : Suitable T L B) (hh : High A L B S) :
    ∃ (K : Type) (_ : Fintype K) (c : K → Square), ∀ l, (S l).Chart c := by
  obtain ⟨I,_,a,ha⟩ := h.along_forces hs hh 0
  obtain ⟨J,_,b,hb⟩ := h.along_forces hs hh 1
  let m (x y : P) : Square := ![x,y]
  refine ⟨I × J,inferInstance,_, Snap.net hh.valid (@hh.growth) (m:=m) (a:=a) (b:=b) ?_ ?_ ?_⟩
  · intro z; exact ⟨z 0,z 1,funext (by intro i; fin_cases i <;> rfl)⟩
  · intro l x y
    have he t : along (Pi.single 0 1) (m 0 y) t = m t y := by
      funext i; fin_cases i <;> simp [along,m]
    rw [←he x, ← funext (fun i => he (a i))]; apply ha
  · intro l x y
    have he t : along (Pi.single 1 1) (m x 0) t = m x t := by
      funext i; fin_cases i <;> simp [along,m]
    rw [←he y, ← funext (fun j => he (b j))]; apply hb

lemma sky (hs : Suitable T L B) :
    ∃ U : ∀ l, Tape Square (X l),
      (B.det : ℝ) * (∑ l, len C (X l)) ≤ (∑ l, (U l).mass) ∧
      ∀ l, ∀ f ∈ U l, ∀ p ≠ 0, ∀ a,
        (A l (L *ᵥ p) (deg B p) (twist B 0 p a)).good (fun s => f (along p a s)) := by
  obtain ⟨S,hh⟩ := h.high hs
  obtain ⟨K,_,c,hc⟩ := h.net hs hh
  choose U hm hU using fun l => (hc l).patch (hh.valid l)
  refine ⟨U, ?_, fun l _ hf p hp a _ _ e => hh.line l p hp a ((hU l _).mp hf _)⟩
  obtain ⟨I,_,b,hb⟩ := hh.peak
  refine le_trans (hb.trans (hh.growth (f:=Sum.elim b c) ?_))
    (Finset.sum_le_sum fun l _ => ?_)
  · rintro _ ⟨i,rfl⟩; exact ⟨.inl i,rfl⟩
  · rw [hm]; exact ((hc l).read _).rk_le (hh.valid l)
      (by rintro _ ⟨i,rfl⟩; exact ⟨.inr i,rfl⟩)


variable [UnaryLaws]

lemma blank (hd : 0 < d) (u l f) :
    f ∈ Blank.sheet (X l) d u ↔ (A l 0 d u).good f := by
  have good l := Blank.good (fun _ => (h.optic l).flat (d:=d) (u:=u))
  obtain ⟨b,hb⟩ := distinct (Fin (d.toNat + 1))
  have hr l : (Blank.sheet (X l) d u).Reads b :=
    Blank.reads hb (by rw [Fintype.card_fin]; omega)
  have tight {J : Type} [Fintype J] {e : J → P} (he : Set.range b ⊆ Set.range e) (l) :
      rk ((A l 0 d u).cut e) = (Blank.sheet (X l) d u).mass := by
    refine (Snap.spend (f:=fun l => (Blank.sheet (X l) d u).mass)
      (g:=fun l => rk ((A l 0 d u).cut e)) (fun l => ?_) ?_ l).symm
    · rw [← ((hr l).more he).rk (Col.copies _ _)]
      exact rk_mono (Snap.patch_sample (good l) e)
    simp_rw [Blank.mass _ hd]
    rw [← Finset.mul_sum]
    exact h.cap _ hd _ _
  have hc : (A l 0 d u).Chart b :=
    ⟨fun e r he => Snap.read_of (good l) (hr l) (tight (he ▸ Set.range_comp_subset_range ..) l).le r he,
     fun _ he => by rw [tight he,tight (Set.Subset.refl _)]⟩
  obtain ⟨U,hm,hU⟩ := hc.patch ((h.optic l).valid 0 d u)
  have le : Blank.sheet (X l) d u ≤ U := fun _ hf => (hU _).mpr (good l _ hf)
  exact ⟨good l f, fun hf =>
    Tape.le_of_mass le (by rw [hm,tight (Set.Subset.refl _)]) ((hU _).mpr hf)⟩

lemma resolve [AwningLaw] (l) :
    ∃ b, Survey.Shows T l (A l) (v l) b := by
  have ex l p d u : ∃ U : Tape P (X l), Up T p d →
      (∀ f, f ∈ U ↔ (A l p d u).good f) ∧ (p ≠ 0 →
      Perfect U (d + deg (T l) p) ∧
      ∀ {J : Type} [Fintype J] (e : J → P), Fat (fun l => d+deg (T l) p) e →
        U.sample (Col.copies J (X l)) e = (A l p d u).cut e) := by
    by_cases hd : Up T p d
    · by_cases hp : p = 0
      · subst p; exact ⟨_,fun _ => ⟨h.blank hd.1 u l,fun k => (k rfl).elim⟩⟩
      obtain ⟨U,he,hU⟩ := (h.full hp hd u).patch l
      exact ⟨U,fun _ => ⟨he,fun _ => hU⟩⟩
    exact ⟨Blank.sheet _ d u, fun k => (hd k).elim⟩
  choose U hU using ex
  have mem l {p d u} (hd : Up T p d) {f} :
      f ∈ U l p d u ↔ (A l p d u).good f := (hU _ _ _ _ hd).1 f
  have ha : Awning.Valid T U v := {
    panel l := {
      fits := (h.optic l).fits
      deck hd hf := (h.optic l).deck ((mem l hd).mp hf)
      shift hd hf a := (mem l hd).mpr ((h.optic l).shift ((mem l hd).mp hf) a)
      period hd hf _ hk := (mem l hd).mpr ((h.optic l).period ((mem l hd).mp hf) hk)
      neg hd hf := (mem l hd.neg).mpr ((h.optic l).neg ((mem l hd).mp hf))
      mul hd hf a := (mem l (hd.mono (by omega))).mpr ((h.optic l).mul ((mem l hd).mp hf) a)
      slide hd hf a b := (mem l hd).mpr ((h.optic l).slide ((mem l hd).mp hf) a b)
      blank hd hf := Blank.linear ((h.blank hd ..).mpr ((mem l (.zero hd)).mp hf))
      perfect hp hd := ((hU _ _ _ _ hd).2 hp).1
    }
    symm := h.symm
    moment := h.moment
    sky hs := by
      obtain ⟨S,hm,hS⟩ := h.sky hs
      exact ⟨S,hm,fun l _ hf p hp a =>
        (mem l (up_surface hs hp)).mpr (hS _ _ hf _ hp a)⟩
  }
  obtain ⟨b,hb⟩ := AwningLaw.resolve ha l
  exact ⟨b,{
    bundle := hb.bundle
    rate := hb.rate
    gauge := hb.gauge
    zero := hb.zero
    recover hp hd y := by simp_rw [hb.recover hp hd y, mem l hd]
    scan q hq hall := by
      have hd := up_query hq hall
      exact (hb.scan _ hq.ne hd).trans
        (((hU _ _ _ _ hd).2 hq.ne).2 _ (fat hq.inj (fun l => (hall l).lt.le)))
  }⟩

end Survey.Valid

theorem surveyLaw [Phases] [Division] [TorsionData] [UnaryLaws] [AwningLaw] :
    SurveyLaw where
  resolve h := h.resolve

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
