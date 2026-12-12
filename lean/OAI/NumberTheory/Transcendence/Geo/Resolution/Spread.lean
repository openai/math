module

public import OAI.NumberTheory.Transcendence.Geo.Resolution.Scene
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Derivative
import OAI.NumberTheory.Transcendence.Geo.Smooth.Difference

/-!
# Spreading ideal families

Ideal families occurring in coherent problems are locally generated
by finite systems of functions. We prove preservation by jets,
and openness of cleanness and of meeting a border.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData Filter Topology

variable {X Y : Scene k} {x : X.X}

abbrev Terms (X : Scene k) := ∀ x, (X.place x).A
abbrev Ideals (X : Scene k) := ∀ x, Ideal (X.place x).A

def Spread (x : X.X) (I : Ideals X) : Prop := FGAt x I

namespace Spread

variable {I J H : Ideals X} {t : Terms X}
  {ι κ : Type} {c : ℕ}

lemma fgAt (h : Spread x I) : FGAt x I := h

lemma congr (h : Spread x I) (e : ∀ᶠ y in 𝓝 x, I y = J y) : Spread x J :=
  h.fgAt.congr e

lemma eventually_eq (h : Spread x I) (h' : Spread x J) (e : I x = J x) :
    ∀ᶠ y in 𝓝 x, I y = J y :=
  h.fgAt.eventually_eq h' e

lemma eventually_le (h : Spread x I) (h' : Spread x J) (e : I x ≤ J x) :
    ∀ᶠ y in 𝓝 x, I y ≤ J y :=
  h.fgAt.eventually_le h'.fgAt.qcAt e

lemma eventually_mem (h : Spread x I) (ht : X.X.RegAt x t) (hm : t x ∈ I x) :
    ∀ᶠ y in 𝓝 x, t y ∈ I y :=
  h.fgAt.qcAt.eventually_mem ht hm

lemma top : Spread x (fun _ => ⊤) := fgAt_top x

lemma bot : Spread x (fun _ => ⊥) := fgAt_bot x

lemma one : Spread x (fun _ => 1) := by simp only [Ideal.one_eq_top]; exact top

lemma stalk (K : X.X.IdealSheafData) : Spread x K.stalk :=
  K.fg.fgAt x

lemma sup (h : Spread x I) (h' : Spread x J) : Spread x (fun y => I y ⊔ J y) :=
  h.fgAt.sup h'

lemma mul (h : Spread x I) (h' : Spread x J) : Spread x (fun y => I y * J y) :=
  h.fgAt.mul h'

lemma pow (h : Spread x I) (n : ℕ) : Spread x (fun y => I y ^ n) :=
  h.fgAt.pow n

lemma quot (h : Spread x I) (h' : Spread x J) : Spread x (fun y => (I y).quotBy (J y)) :=
  h.fgAt.quotBy h'

lemma pull (s : Step X Y) (y : Y.X) (h : Spread (s.f y) I) :
    Spread y (fun z => (I (s.f z)).map (s.move z).φ) :=
  h.fgAt.comap s.f y

lemma span [Finite ι] (z : ι → Terms X) (hz : ∀ i, X.X.RegAt x (z i)) :
    Spread x (fun y => gen (fun i => z i y)) :=
  fgAt_span hz

lemma principal (ht : X.X.RegAt x t) : Spread x (fun y => van (t y)) :=
  fgAt_span_singleton ht

lemma prod (s : Finset ι) (L : ι → Ideals X) (h : ∀ i, Spread x (L i)) :
    Spread x (fun y => ∏ i ∈ s, L i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact one
  | insert i s hi ih => simp only [Finset.prod_insert hi]; exact (h i).mul ih

lemma finite_sup (s : Finset ι) (L : ι → Ideals X) (h : ∀ i, Spread x (L i)) :
    Spread x (fun y => s.sup (fun i => L i y)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sup_empty]; exact bot
  | insert i s _ ih => simp only [Finset.sup_insert]; exact (h i).sup ih

lemma wall (i : ℕ) : Spread x (fun y => (X.border y).wall i) :=
  stalk (X.wall i)

lemma zone (T : Finset ℕ) : Spread x (fun y => (X.border y).zone T) :=
  finite_sup T _ wall

lemma extend_term (a : (X.place x).A) :
    ∃ t : Terms X, X.X.RegAt x t ∧ t x = a :=
  X.X.exists_regAt a

lemma extend_terms (z : ι → (X.place x).A) :
    ∃ u : ι → Terms X, (∀ i, X.X.RegAt x (u i)) ∧ (fun i => u i x) = z := by
  choose u hu e using fun i => extend_term (z i)
  exact ⟨u,hu,funext e⟩

lemma clean (h : Spread x H) (hc : Clean (H x) c) :
    ∀ᶠ y in 𝓝 x, Clean (H y) c := by
  by_cases ne : H x = ⊤
  · filter_upwards [h.eventually_eq top ne] with y e
    rw [e]; exact clean_top
  obtain ⟨z,hz,eq⟩ := hc ne
  obtain ⟨u,hu,rfl⟩ := extend_terms z
  have hz' : ∀ᶠ y in 𝓝 x, (X.place y).Coord (fun i => u i y) :=
    Hom.Coord.eventually u hz hu
  filter_upwards [hz', h.eventually_eq (span u hu) eq.symm] with y hy e
  rw [e]; exact hy.clean_fin

lemma meets {F : Finset ℕ} (h : Spread x H) (hm : Meets (X.border x) F (H x) c) :
    ∀ᶠ y in 𝓝 x, Meets (X.border y) F (H y) c := by
  have he (T : X.labels.powerset) :
      ∀ᶠ y in 𝓝 x, Disjoint F T.val →
        Clean (H y ⊔ (X.border y).zone T) (c + T.val.card) := by
    by_cases hd : Disjoint F T.val
    · exact ((h.sup (zone T)).clean (hm T hd)).mono fun _ hc _ => hc
    · exact Eventually.of_forall fun _ hd' => (hd hd').elim
  filter_upwards [eventually_all.mpr he] with y hy
  exact meets_iff.mpr fun T ht =>
    hy ⟨T,Finset.mem_powerset.mpr (ht.trans (X.border y).active_subset)⟩

/-! ## Jets -/

section

-- In a chart adapted to H, the derivative ideal is generated using
-- just the coordinate differentials tangent to H.

variable {P : Place k} {σ : Type} [Fintype ι] [Fintype κ]

private lemma chart_deriv {z : ι ⊕ κ → P.A} (hz : P.Chart z) (g : σ → P.A)
    (le : gen (z ∘ Sum.inl) ≤ gen g) :
    D (gen (z ∘ Sum.inl)) (gen g) =
      gen g ⊔ gen (fun i : κ × σ => P.scalar.partDeriv z (.inr i.1) (g i.2)) := by
  classical
  have hf := Place.chart_iff.mp hz
  apply le_antisymm
  · refine D_le le_sup_left fun δ hl a ha => diff_gen le_sup_left (fun j => ?_) ha
    rw [hf.tangent_eq_sum δ]
    refine Ideal.sum_mem _ ?_
    rintro (i|i) _
    · exact Ideal.mul_mem_right _ _ (Submodule.mem_sup_left
        (le (hl (mem_gen (z ∘ Sum.inl) i))))
    · exact Ideal.mul_mem_left _ _ (Submodule.mem_sup_right (mem_gen _ (i,j)))
  · refine sup_le le_D (gen_le.mpr ?_)
    rintro ⟨i,j⟩
    have hl : Logs (P.scalar.partDeriv z (.inr i)) (gen (z ∘ Sum.inl)) := by
      apply logs_gen
      intro t
      simp [hf.partDeriv_coord]
    exact hl.mem_D (mem_gen g j)

end

private lemma deriv_raw (z : ι → Terms X)
    (hz : (X.place x).Chart (fun j => z j x)) (i : ι) (t : Terms X) :
    (X.place x).scalar.partDeriv (fun j => z j x) i (t x) = X.π.derivRaw z i t x := by
  erw [Hom.derivRaw_apply]
  exact ((Place.chart_iff.mp hz).partDeriv_map
    ((Sp k).ptOs (X.π x)).toRingHom (RingHom.id (X.place x).A)
    (g := X.π.mapOs x) (X.place x).scalar_eq (Hom.Chart.formal hz) i (t x)).symm

private lemma deriv_spread [Fintype ι] [Fintype κ]
    (h : Spread x H) (hi : Spread x I) (le : H x ≤ I x)
    {v : ι ⊕ κ → (X.place x).A} (hv : (X.place x).Chart v)
    (e : H x = gen (v ∘ Sum.inl)) :
    Spread x (fun y => D (H y) (I y)) := by
  obtain ⟨z,hz,rfl⟩ := extend_terms v
  have hc : ∀ᶠ y in 𝓝 x, (X.place y).Chart (fun i => z i y) :=
    Hom.Chart.eventually z hv hz
  have eh := h.eventually_eq (span (z ∘ Sum.inl) (fun i => hz (.inl i))) e
  obtain ⟨n,g,hg,eg⟩ := hi.fgAt.exists_span
  change Fin n → Terms X at g
  change ∀ᶠ y in 𝓝 x, I y = gen (fun i => g i y) at eg
  let t (i : κ × Fin n) : Terms X := X.π.derivRaw z (.inr i.1) (g i.2)
  have ht (i) : X.X.RegAt x (t i) :=
    Hom.Chart.regAt_derivRaw z hv hz (hg i.2) _
  refine (hi.sup (span t ht)).congr ?_
  filter_upwards [hc, eh, eg, h.eventually_le hi le] with y hy eh' eg' le'
  change H y = gen ((fun i => z i y) ∘ Sum.inl) at eh'
  rw [eh', eg'] at le' ⊢
  rw [chart_deriv hy _ le']
  exact congrArg (_ ⊔ ·) (congrArg gen (funext fun i => (deriv_raw z hy _ (g i.2)).symm))

lemma derivs (h : Spread x H) (hn : Neat (H x)) (hi : Spread x I) (le : H x ≤ I x) :
    Spread x (fun y => D (H y) (I y)) := by
  by_cases ne : H x = ⊤
  · apply top.congr
    filter_upwards [hi.eventually_eq top (top_unique (ne.ge.trans le))] with y e
    exact (top_unique (e.ge.trans le_D)).symm
  obtain ⟨_,hn⟩ := hn
  obtain ⟨z,hz,e⟩ := hn ne
  obtain ⟨t,ht⟩ := hz.exists_chart
  exact deriv_spread h hi le ht e.symm

lemma jet (h : Spread x H) (hn : Neat (H x)) (hi : Spread x I)
    (le : H x ≤ I x) (n : ℕ) :
    Spread x (fun y => jets (H y) n (I y)) := by
  induction n with
  | zero => exact hi
  | succ n ih =>
    simp only [jets_succ]
    exact h.derivs hn ih (le.trans le_jets)

end Spread

end OAI.NumberTheory.Transcendence.Resolution
