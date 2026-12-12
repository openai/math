module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Detector.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# High and low bench tests for kits

Including basic API on changing anchor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Detector

open Polynomial Matrix Path.Homotopic.Quotient Filter
open scoped Topology

variable {A : Base} {L : Line A} {T y : Type}
  [DecidableEq T] [Fintype T] [DecidableEq y] [Fintype y]
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

/-- Kit for a test space. -/
structure Kit.Fits (d : Kit L T y) (P : Pack n) (t : ℂˣ) (J : Matrix T n A.B)
    (b : A.Pt) : Prop where
  easy : d.Easy
  high : HighAt (d.For P t J) b
  low : HasLow (d.For P t J) J

def Benched (P : Pack n) {A : Base} (b : A.Pt) : Prop :=
  ∃ (L : Line A) (T y : Type)
    (_ : DecidableEq T) (_ : Fintype T) (_ : DecidableEq y) (_ : Fintype y)
    (d : Kit L T y) (t : ℂˣ) (J : Matrix T n A.B), d.Fits P t J b

def Wide (P : Pack n) : Prop :=
  ∃ A : Base, ∀ b : A.Pt, Benched P b

abbrev Base.Valid.pt (h : A.Valid) (σ : qbar →+* ℂ) : A.Pt :=
  A.pt σ 1 (h.ordinary σ)

/-- Passes high and low tests for any chosen high conjugation.
The kit itself can depend on the high conjugation. -/
def Sniffs (P : Pack n) : Prop :=
  ∀ σ, ∃ (A : Base) (h : A.Valid), Benched P (h.pt σ)

-- from OAI.NumberTheory.Transcendence.Geo.An.SNCConnected
open Set Metric in
private lemma punctured (c : ℂ) {r : ℝ} (h : 0 < r) :
    IsPathConnected (ball c r ∩ {0}ᶜ) := by
  let e : OpenPartialHomeomorph ℂ ℂ := .univBall c r
  have hs : e.source = univ := OpenPartialHomeomorph.univBall_source ..
  have h' : range e = ball c r := by
    rw [← image_univ, ← hs, e.image_source_eq_target]
    exact OpenPartialHomeomorph.univBall_target _ h
  rw [← h', inter_comm, ← image_preimage_eq_inter_range, preimage_compl]
  have inj : Function.Injective e := injOn_univ.mp (hs ▸ e.injOn)
  exact ((countable_singleton _).preimage inj |>.isPathConnected_compl_of_one_lt_rank
    (by simp)).image (OpenPartialHomeomorph.continuous_univBall _ _)

namespace Line

variable {b : A.Pt}

lemma U_ne_zero (z : L.U b) : (z:ℂ) ≠ 0 :=
  fun h => L.zero_notMem_U b (h ▸ z.property)

lemma Clear.max {r s : ℝ} (hr : L.Clear b r) (hs : L.Clear b s) :
    L.Clear b (max r s) := by
  rcases max_choice r s with h | h <;> rw [h] <;> assumption

lemma Clear.path {r : ℝ} (hr : L.Clear b r) (z w : L.U b)
    (hz : ‖(z:ℂ)‖ < r) (hw : ‖(w:ℂ)‖ < r) :
    ∃ p : Path z w, ∀ t, ‖(p t : ℂ)‖ < r := by
  have h := punctured 0 ((norm_nonneg _).trans_lt hz)
  obtain ⟨p, hp⟩ := h.joinedIn z ⟨by simpa using hz, U_ne_zero z⟩
    w ⟨by simpa using hw, U_ne_zero w⟩
  have hh t : ‖p t‖ < r := by simpa using (hp t).1
  refine ⟨⟨⟨fun t => ⟨p t, hr _ (hp t).2 (hh t)⟩,
    p.continuous.subtype_mk _⟩, Subtype.ext p.source, Subtype.ext p.target⟩, hh⟩

lemma Anchor.z_small (o : L.Anchor) : ‖(o.z:ℂ)‖ < 4 * o.a := by
  simp [abs_of_pos o.apos]; linarith [o.apos]

lemma exists_clear (L : Line A) (b : A.Pt) : ∃ r > 0, L.Clear b r := by
  obtain ⟨r,hr,h⟩ := L.uniform_clear {b} (fun x => ⟨‖b x‖, by simp⟩)
  exact ⟨r,hr,h b rfl⟩

lemma exists_anchor (L : Line A) (b : A.Pt) :
    ∃ o : L.Anchor, o.b = b ∧ L.Clear o.b (5 * o.a) := by
  obtain ⟨r,hr,h⟩ := L.exists_clear b
  obtain ⟨a,ha,h'⟩ := exists_rat_btwn (show 0 < r/5 by positivity)
  exact ⟨⟨b,a,by exact_mod_cast ha, h.mono (by linarith)⟩,
    rfl, h.mono (show 5 * (a:ℝ) ≤ _ by linarith)⟩

lemma finite_compl_U (L : Line A) (b : A.Pt) : (L.U b)ᶜ.Finite := by
  classical
  refine (L.Δ.map b).roots.toFinset.finite_toSet.subset (fun z hz => ?_)
  rw [U] at hz
  have h : L.Δ.map b ≠ 0 := L.sep.map.ne_zero
  simpa [h, IsRoot.def, eval_map] using hz

lemma pathConnected (L : Line A) (b : A.Pt) : PathConnectedSpace (L.U b) := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  rw [← compl_compl (L.U b)]
  exact (L.finite_compl_U b).countable.isPathConnected_compl_of_one_lt_rank (by simp)

end Line

lemma Near.trans {b : A.Pt} {x y z : L.U b}
    {p : Path x y} {q : Path y z}
    (hp : Near p) (hq : Near q) : Near (p.trans q) := by
  obtain ⟨r,hr,hp⟩ := hp
  obtain ⟨s,hs,hq⟩ := hq
  refine ⟨_,hr.max hs, ?_⟩
  intro t; rw [Path.trans_apply]; split
  · exact (hp _).trans_le (le_max_left ..)
  · exact (hq _).trans_le (le_max_right ..)

/-- At given anchor, with a view. -/
structure Photo (o : L.Anchor) (T y : Type)
    [DecidableEq T] [Fintype T] [DecidableEq y] [Fintype y] where
  f : Frames o (T ⊕ y)
  F : GL T ℂ
  block11 ⦃z⦄ (p : o.Way z) : (f p).val.toBlocks₁₁ = F.val
  block21 ⦃z⦄ (p : o.Way z) : (f p).val.toBlocks₂₁ = 0
  /-- Betti probe in the anchor frame. -/
  eta : T ⊕ y → ℤ
  sheet (q : ℕ) [NeZero q] : Frames o (Label T y q)
  change ⦃z⦄ (p p' : o.Way z) :
    ∃ g : GL (T ⊕ y) ℤ,
      (f p').val = (f p).val * g.val.map (algebraMap ℤ ℂ) ∧
      ∀ (q : ℕ) [NeZero q] (r h : Label T y q),
        (sheet q p').val r h =
          (sheet q p).val r (g.val.map (algebraMap ℤ (ZMod q)) *ᵥ h)

abbrev Photo.v {o : L.Anchor} (p : Photo o T y) : View L T y :=
  { p with o }

lemma View.exists_photo {o : L.Anchor} (v : View L T y) (h : v.o = o) :
    ∃ p : Photo o T y, p.v = v := by
  subst o
  exact ⟨{ v with },rfl⟩

/-! ## Moving the anchor -/

theorem Frames.Trips.loop {o : L.Anchor} {f : Frames o n} (h : f.Trips)
    {z} (q : o.Way o.z) (p : o.Way z) :
    f (q.trans p) = (f p * (f (.refl _))⁻¹) * f q := by
  have e := h (.refl _) q p
  rw [refl_trans] at e
  rw [mul_assoc, ← e, mul_inv_cancel_left]

namespace Photo

variable {o : L.Anchor}
variable (p : Photo o T y)
variable {a : ℚ} {ha : 0 < a} {hc : L.Clear o.b (4*a)}

local notation "o'" => (Line.Anchor.mk o.b a ha hc)

/-- Reanchor along r. -/
abbrev ride (r : o.Way (o').z) : Photo o' T y where
  f _ q := p.f (r.trans q)
  F := p.F
  block11 _ _ := p.block11 _
  block21 _ _ := p.block21 _
  eta := p.eta
  sheet m _ _ q := p.sheet m (r.trans q)
  change _ _ _ := p.change _ _

lemma spans_ride (r : o.Way (o').z) (ht : Frames.Trips p.f)
    (hs : p.v.Spans) : (p.ride r).v.Spans := by
  let g := p.f r * (p.f (.refl _))⁻¹
  have range : Submodule.map g.val.mulVecLin ⊤ = ⊤ :=
    (Submodule.map_top _).trans (LinearMap.range_eq_top.mpr
      (Matrix.mulVec_surjective_iff_isUnit.mpr g.isUnit))
  unfold View.Spans at *
  apply top_unique
  rw [← range, ← hs, Submodule.map_span]
  apply Submodule.span_mono
  rintro _ ⟨_,⟨q,rfl⟩,rfl⟩
  refine ⟨r.symm.trans (q.trans r), ?_⟩
  change (p.f (r.trans (r.symm.trans (q.trans r)))).val *ᵥ _ =
    g.val *ᵥ ((p.f q).val *ᵥ _)
  rw [← trans_assoc, trans_symm, refl_trans, ht.loop, Units.val_mul, mulVec_mulVec]

lemma works_ride {d : Kit L T y}
    (h : d.Works p.v) {r : Path o.z (o').z} (hr : Near r) :
    d.Works (p.ride (a:=a) (ha:=ha) (hc:=hc) (.mk r)).v := by
  refine ⟨⟨?_,?_,?_⟩, fun q _ => ⟨?_,?_,?_⟩⟩
  · intro z q _ pos sub
    obtain ⟨f,hf,he⟩ := h.core.along ((Path.Homotopic.Quotient.mk r).trans q) pos sub
    refine ⟨f,hf,fun _ l hl => ?_⟩
    rw [he l hl, trans_assoc]
  · intro z q q' _ l
    have e := h.core.trips ((Path.Homotopic.Quotient.mk r).trans q) ((Path.Homotopic.Quotient.mk r).trans q') l
    rw [trans_assoc, trans_assoc] at e
    exact e
  · intro z q hq
    have e := h.core.cusp _ (hr.trans hq)
    rw [mk_trans] at e
    exact e
  · intro z a _ pos sub
    obtain ⟨f,hf,he⟩ := (h.cog q).holo ((Path.Homotopic.Quotient.mk r).trans a) pos sub
    refine ⟨f,hf,fun _ l hl => ?_⟩
    rw [he l hl, trans_assoc]
  · intro l z a
    exact (h.cog q).moments l ((Path.Homotopic.Quotient.mk r).trans a)
  · intro i z a ha
    have e := (h.cog q).ray i _ (hr.trans ha)
    rw [mk_trans] at e
    exact e

end Photo

lemma HighAt.photo {d : Kit L T y} {P : Pack n} {t : ℂˣ} {J : Matrix T n A.B}
    (o : L.Anchor) (h : HighAt (d.For P t J) o.b) :
    ∃ p : Photo o T y, d.For P t J p.v ∧ p.v.Spans := by
  obtain ⟨b,a,ha,hc⟩ := o
  obtain ⟨v,hv,hb,hs⟩ := h
  change v.o.b = b at hb; subst b
  generalize ho : v.o = o at *
  obtain ⟨p,rfl⟩ := v.exists_photo ho
  let o' := Line.Anchor.mk o.b a ha hc
  have clear := o.clear.max hc
  obtain ⟨r,hr⟩ := clear.path o.z o'.z
    (o.z_small.trans_le (le_max_left ..)) (o'.z_small.trans_le (le_max_right ..))
  refine ⟨p.ride (.mk r), ⟨p.works_ride hv.1 ⟨_,clear,hr⟩, hv.2⟩, ?_⟩
  exact p.spans_ride _ hv.1.core.trips hs

omit [DecidableEq n] [Fintype n] in
lemma HasLow.nonempty {good : View L T y → Prop} {J : Matrix T n A.B}
    (h : HasLow good J) (b : A.Pt) : ∃ v, good v ∧ v.o.b = b := by
  obtain ⟨o,rfl,hc⟩ := L.exists_anchor b
  obtain ⟨_,h⟩ := h
  obtain ⟨_,_,_,_,hm,_,h⟩ := h o hc
  obtain ⟨v,hv,rfl,-⟩ := h o rfl (fun _ _ => rfl) hm
  exact ⟨v,hv,rfl⟩

omit [DecidableEq n] [Fintype n] in
lemma HasLow.weaken {good good' : View L T y → Prop} {J : Matrix T n A.B}
    (h : HasLow good J) (w : ∀ v, good v → good' v) : HasLow good' J := by
  obtain ⟨E,h⟩ := h
  refine ⟨E, fun o ho => ?_⟩
  obtain ⟨C,M,U,hU,hm,hM,h⟩ := h o ho
  exact ⟨C,M,U,hU,hm,hM,fun o' a b c => (h o' a b c).imp fun v hv => ⟨w v hv.1,hv.2⟩⟩

namespace Base

lemma map_eq_of_agree {σ τ : qbar →+* ℂ} (p : qbar[X])
    (h : Set.EqOn σ τ p.coeffs) : p.map σ = p.map τ := by
  ext i
  rw [coeff_map, coeff_map]
  by_cases hz : p.coeff i = 0
  · simp [hz]
  exact h (coeff_mem_coeffs hz)

lemma continuous_values (x : A.B) :
    ∃ E : Finset qbar, ∀ σ : qbar →+* ℂ, ∃ f : ℂ → ℂ,
      ContinuousOn f {z | A.ordinary σ z} ∧
      ∀ b : A.Pt, Set.EqOn b.emb σ E → f b.coord = b x := by
  classical
  obtain ⟨j,p,h⟩ := IsLocalization.Away.surj A.D x
  refine ⟨p.coeffs ∪ A.D.coeffs, fun σ => ⟨fun z =>
    (p.map σ).eval z / (A.D.map σ).eval z ^ j, ?_, fun b he => ?_⟩⟩
  · refine (p.map σ).continuous.continuousOn.div
      (((A.D.map σ).continuous.pow j).continuousOn) (fun z hz => ?_)
    rw [eval_map]
    exact pow_ne_zero _ hz
  · dsimp only; rw [← map_eq_of_agree (σ:=b.emb) p (fun _ hx => he (Finset.mem_union_left _ hx)),
      ← map_eq_of_agree (σ:=b.emb) A.D (fun _ hx => he (Finset.mem_union_right _ hx)),
      eval_map, eval_map,
      div_eq_iff (pow_ne_zero _ b.ordinary), ← b.on_poly, ← b.on_poly,
      ← map_pow, ← map_mul, h]

lemma matrix_values {r c : Type} [Fintype r] [Fintype c] (X : Matrix r c A.B) :
    ∃ E : Finset qbar, ∀ σ : qbar →+* ℂ, ∃ f : ℂ → Matrix r c ℂ,
      ContinuousOn f {z | A.ordinary σ z} ∧
      ∀ b : A.Pt, Set.EqOn b.emb σ E → f b.coord = X.map b := by
  classical
  choose E h using fun i j => continuous_values (X i j)
  refine ⟨Finset.univ.biUnion (fun t : r × c => E t.1 t.2), fun σ => ?_⟩
  choose f hf he using fun i j => h i j σ
  refine ⟨fun z => of fun i j => f i j z, ?_, fun b hb => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_matrix fun i j => (hf i j).domRestrict
  · ext i j
    exact he i j b (fun x hx => hb (Finset.mem_biUnion.mpr ⟨(i,j),Finset.mem_univ _,hx⟩))

end Base

omit [DecidableEq n] [DecidableEq m] [Fintype m] in
lemma View.rows_mul (v : View L T y) (J : Matrix T n A.B) (F : Matrix n m A.B) :
    v.rows (J * F) = v.rows J * F.map v.o.b := by
  rw [rows, rows, Matrix.map_mul, Matrix.mul_assoc]

omit [DecidableEq n] [DecidableEq m] in
lemma HasLow.mul {good : View L T y → Prop} {J : Matrix T n A.B}
    (h : HasLow good J) (F : Matrix n m A.B) : HasLow good (J * F) := by
  classical
  obtain ⟨S,hS⟩ := Base.matrix_values F
  obtain ⟨E,h⟩ := h
  refine ⟨E ∪ S, fun o ho => ?_⟩
  obtain ⟨C,M,U,hU,hm,hM,h⟩ := h o ho
  obtain ⟨f,hf,hE⟩ := hS o.b.emb
  refine ⟨C,(fun x => M x * f x),_,hU.inter (A.open_ordinary o.b.emb),
    ⟨hm,o.b.ordinary⟩, ?_, fun o' a b c => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (hM.mono Set.inter_subset_left).domRestrict.matrix_mul
      (hf.mono Set.inter_subset_right).domRestrict
  · obtain ⟨v,hv,rfl,e,s⟩ := h o' a (fun _ hx => b (Finset.mem_union_left _ hx)) c.1
    refine ⟨v,hv,rfl,?_,s⟩
    rw [v.rows_mul,e, ← hE v.o.b (fun _ hx => b (Finset.mem_union_right _ hx))]

/-- Map of test spaces, from P onto Q. -/
def Onto (P : Pack n) (Q : Pack m) (F : Matrix m n A.B) : Prop :=
  ∀ b : A.Pt, ∃ (R : Matrix m n ℚ) (S : Matrix n m ℚ), R * S = 1 ∧
    F.map b * (P b.emb b.coord).val =
      (Q b.emb b.coord).val * R.map (algebraMap ℚ ℂ)

lemma View.Reads.onto {P : Pack n} {Q : Pack m} {F : Matrix m n A.B}
    {t : ℂˣ} {J : Matrix T n A.B} {v : View L T y}
    (h : v.Reads P t J) (hq : Onto P Q F) : v.Reads Q t (J * Fᵀ) := by
  obtain ⟨R₀,S₀,r,s⟩ := h
  obtain ⟨R,S,i,e⟩ := hq v.o.b
  refine ⟨R₀ * Rᵀ, Sᵀ * S₀, ?_, ?_⟩
  · rw [rows_mul,r,Matrix.map_mul,
      Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_smul ((Rᵀ).map _)]
    congr 2
    rw [transpose_map, transpose_map, ← transpose_mul, ← transpose_mul, e]
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc Sᵀ, s, Matrix.mul_one,
      ← transpose_mul, i, transpose_one]

lemma Benched.onto {P : Pack n} {Q : Pack m} {F : Matrix m n A.B} {b : A.Pt}
    (h : Benched P b) (hq : Onto P Q F) : Benched Q b := by
  obtain ⟨L,T,y,_,_,_,_,d,t,J,he,hh,hl⟩ := h
  refine ⟨L,T,y,inferInstance,inferInstance,inferInstance,inferInstance,d,t,J * Fᵀ,
    he,?_,?_⟩
  · obtain ⟨v,hv,e,s⟩ := hh
    exact ⟨v,⟨hv.1,hv.2.onto hq⟩,e,s⟩
  · exact (hl.mul Fᵀ).weaken fun _ hv => ⟨hv.1,hv.2.onto hq⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Detector
