module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Coords
public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.MoveTo
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Stroke

/-!
# Lang alignment and propagation of agreement
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig

open Tori Escape Bands Tags.String

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} (a : l.Rig)

open Gauge (Congr)

variable {a} {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
    {D D' : Tags a.profile A R} {d d' : a.Dress A}
    {I : ℝ → Ideal R} {q s : ℝ}

local notation "ι" => algebraMap A R

namespace Dress

variable (ok : D.DepthOK I q)
include ok

lemma solve (hs : 0 < s) {i} {b : S.MG R}
    (h : Congr (I s) b (D.F b * d.load D i)) :
    ∃ B, d.Solves D B ∧ Congr (I s) (B i) b := by
  obtain ⟨c, hc, _⟩ := ok.solve hs _ _ h
  obtain ⟨B, hB, e⟩ := solves_of_lang hc.2.symm
  exact ⟨B, hB, e.symm ▸ hc.1⟩

lemma Solves.eq {B B'} (h : d.Solves D B) (h' : d.Solves D B')
    (hs : 0 < s) {i} (hi : Congr (I s) (B i) (B' i)) : B = B' := by
  have ex := ok.solve hs (d.load D i) (B i) (by rw [← h.lang])
  exact h.unique h' (ex.unique ⟨.refl .., (h.lang _).symm⟩ ⟨hi.symm, (h'.lang _).symm⟩)

lemma Solves.tighten {B} (h : d.Solves D B) {i} {b}
    (near : ∃ t > 0, Congr (I t) (B i) b)
    (hb : Congr (I s) b (D.F b * d.load D i)) : Congr (I s) (B i) b := by
  obtain ⟨t, ht, c⟩ := near
  rcases le_total s t with le|le
  · exact c.mono (ok.anti le)
  obtain ⟨B', h', c'⟩ := solve ok (ht.trans_le le) hb
  have := h.eq ok h' ht (c.trans (c'.symm.mono (ok.anti le)))
  rwa [this]

end Dress

/-- Native depths constant on each zone. -/
structure Rhythm (q : ℝ) (t : a.Zone → ℝ) : Prop where
  pos (j) : 0 < t j
  lt : t (.inl false) ≤ t (.inl true)
  wrap : t (.inl true) ≤ q * t (.inl false)

lemma Rhythm.const (a : l.Rig) (hq : 1 ≤ q) (hs : 0 < s) :
    Rhythm q (fun _ : a.Zone => s) :=
  ⟨fun _ => hs, le_rfl, le_mul_of_one_le_left hs.le hq⟩

/-- Agreement of tags (not requiring `Rhythm`). -/
structure Tagged (I : ℝ → Ideal R) (t : a.Zone → ℝ) (D D' : Tags a.profile A R) : Prop where
  F : D'.F = D.F
  tag (j) : D.tag j - D'.tag j ∈ (I (t (a.panelZone j))).comap ι

variable {t : a.Zone → ℝ}

lemma Tagged.refl : Tagged I t D D :=
  ⟨rfl, fun _ => by rw [sub_self]; exact Ideal.zero_mem _⟩

lemma Tagged.z (h : Tagged I t D D') (j) {k} (e : a.panelZone j = k) :
    Units.map (Ideal.Quotient.mk (I (t k))).toMonoidHom (D.z j) =
      Units.map (Ideal.Quotient.mk (I (t k))).toMonoidHom (D'.z j) := by
  subst k
  apply Units.ext
  simp only [Units.coe_map,RingHom.toMonoidHom_eq_coe,MonoidHom.coe_coe,Tags.z_val]
  exact Ideal.Quotient.eq.mpr (by rw [← map_sub]; exact h.tag j)

lemma Tagged.pr (h : Tagged I t D D') (i v) :
    Congr (I (t (.inl i))) (a.pr D.z i v) (a.pr D'.z i v) := by
  rw [Gauge.Congr,map_pr,map_pr,Rig.pr,Rig.pr,partVec,partVec]
  apply congrArg
  apply Finset.prod_congr rfl
  intro r hr
  rw [Function.comp_apply,Function.comp_apply,
    h.z (.inl r) (k := .inl i) (congrArg _ ((a.mem_slice ..).mp hr).1)]

lemma Rhythm.hop (rt : Rhythm q t) (ok : D.DepthOK I q) (same : D'.F = D.F)
    (i : Bool) {x y} (h : Congr (I (t (.inl (!i)))) x y) :
    Congr (I (t (.inl i))) (a.hopF D i x) (a.hopF D' i y) := by
  cases i
  · exact h.mono (ok.anti rt.lt)
  change Congr _ (D.F _) (D'.F _)
  rw [same]
  exact (ok.F_congr (rt.pos _) h).mono (ok.anti rt.wrap)

/-- Agreement of normal presentations at zone depths. -/
structure Align (I : ℝ → Ideal R) (t : a.Zone → ℝ)
    (d : a.Dress A) (D : Tags a.profile A R)
    (d' : a.Dress A) (D' : Tags a.profile A R) : Prop extends Tagged I t D D' where
  P (i) : Congr (I (t (.inl i))) (Gauge.map ι (d.P i)) (Gauge.map ι (d'.P i))
  Q (i) : Congr (I (t (.inl i))) (Gauge.map ι (d.Q i)) (Gauge.map ι (d'.Q i))
  aux (j) : Congr (I (t (.inr j))) (Gauge.map ι (d.aux j)) (Gauge.map ι (d'.aux j))

lemma Tagged.align_run (h : Tagged I t D D') (N) {w w' : a.Key → A}
    (hw : ∀ k, w k - w' k ∈ (I (t (a.keyZone k))).comap ι) :
    Align I t (a.run N w) D (a.run N w') D' where
  toTagged := h
  P i := by
    rw [Gauge.congr_map,run_P,run_P,Strip.congr_u]
    exact fun r e => hw (.inl ⟨i,r,e⟩)
  Q i := by rw [run_Q,run_Q]
  aux j := by
    rw [Gauge.congr_map,run_aux,run_aux]
    exact (Congr.refl ..).mul ((a.astep j).congr_upper _ fun r => hw (.inr ⟨j,r⟩))

namespace Align

variable (h : Align I t d D d' D')
include h

lemma stride (i) : Congr (I (t (.inl i))) (d.stride D i) (d'.stride D' i) :=
  ((h.P i).mul (h.toTagged.pr i _)).mul (h.Q i)

lemma extra (j) : Congr (I (t (.inr j))) (d.extra D j) (d'.extra D' j) := by
  apply (h.aux j).mul
  rw [Gauge.Congr, Step.map_diag, Step.map_diag, h.toTagged.z _ (k := .inr j) rfl]

variable (ok : D.DepthOK I q) (rt : Rhythm q t)
include ok rt

lemma load (i) : Congr (I (t (.inl i))) (d.load D i) (d'.load D' i) :=
  (rt.hop ok h.toTagged.F i (h.stride _)).mul (h.stride i)

variable {B B' : Bool → S.MG R}

lemma lang (h' : d'.Solves D' B') (i) :
    Congr (I (t (.inl i))) (B' i) (D.F (B' i) * d.load D i) := by
  conv_lhs => rw [h'.lang i,h.toTagged.F]
  exact (Congr.refl ..).mul (h.load ok rt i).symm

lemma propagate (h₁ : d.Solves D B) (h₂ : d'.Solves D' B') {i}
    (near : ∃ s > 0, Congr (I s) (B i) (B' i)) (j) :
    Congr (I (t (.inl j))) (B j) (B' j) := by
  have c := h₁.tighten ok near (h.lang ok rt h₂ i)
  by_cases ij : j = i
  · rwa [ij]
  have : (!j) = i := by cases i <;> cases j <;> simp_all
  subst i
  rw [h₁.step j,h₂.step j]
  exact (rt.hop ok h.toTagged.F j c).mul (h.stride j)

lemma solve (h' : d'.Solves D' B') :
    ∃ B, d.Solves D B ∧ ∀ i, Congr (I (t (.inl i))) (B i) (B' i) := by
  obtain ⟨B, hb, near⟩ := Dress.solve ok (rt.pos _) (h.lang ok rt h' false)
  exact ⟨B,hb,h.propagate ok rt hb h' ⟨_,rt.pos _,near⟩⟩

lemma line (c : ∀ i, Congr (I (t (.inl i))) (B i) (B' i)) (i v) :
    Congr (I (t (.inl i))) (d.line D B i v) (d'.line D' B' i v) :=
  ((rt.hop ok h.toTagged.F i (c _)).mul (h.P i)).mul (h.toTagged.pr i v)
