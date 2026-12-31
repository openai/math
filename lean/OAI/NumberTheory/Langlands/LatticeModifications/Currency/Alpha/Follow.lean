module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Alpha.Chains
public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Ray
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Perspective
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Track
import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Alpha.Peers
import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Alpha.Poly
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone
import OAI.NumberTheory.Langlands.Price.CompareBasic

/-!
# Sparse tests: gallery continuation

Work with two open era scopes with static presentations. Assume perspective
and routing for X, deal validity and a directly complete booth on Y
(which can also be obtained using perspective and routing). Consider
the discrepancy on X observers given by evaluating a Y charge on their
offered targets, minus an Euler functional.

* Equal-label eyes have equal discrepancy, since their viewing functors
  are isomorphic (`Peers`).
* Lay a ready plate across the progression of any positive lab step
  starting at any eye. Use its repadding by one on the left: this way
  there's always room for a full Koszul test starting at the left edge.
* Booth identities (`Chains`) give vanishing differences on every such
  progression; therefore the discrepancy is a polynomial.

Thus testing this gallery identity only needs polynomial anchors.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency.Alpha
open Emission Supply PIT Pair Illum DG Lab MvPolynomial
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} [Serre.Available.{0}] {U : UFrame I} {f : Starlight}
  {F : Face} {m : f.records I} {O : Objective (f.years I) U F m}
  {d : ℕ} (r : Routes O d) {σ : O.Scope} (op : σ.Open)

private abbrev tag (i : σ.Eye) := O.label i.p

private theorem tube {x a w b} (t : Track O d x a w b) {h : ℚ} (pos : 0 < h)
    (hw : O.head.pos w b) : t.price h ∈ O.L.tube := by
  have imz : im (Probe.pt (Plate.z h)) = (h : ℝ) • Euler.axis () := by
    funext i
    simp [Euler.axis_eq_single]
  rw [mem_tube, Beamlet.price, t.s.im_route, imz, map_smul, rx_axis, t.s.mat_axis, t.dir]
  exact O.L.smul (Rat.cast_pos.mpr pos) hw

include r

private theorem scale (w b) (q : ℚ) :
    O.head.label (q • w) (q • b) = q • O.head.label w b :=
  let L := AddMonoidHom.mk' (fun x : Qty × O.D => O.head.label x.1 x.2)
    (fun x y => r.head.label_add x.1 y.1 x.2 y.2)
  map_rat_smul L q (w,b)

variable [GridAPI]

include op

private theorem lay (i : σ.Eye) {v} (hv : O.L.Pos (qr v)) :
    ∃ (p : Plate d 1) (t : Beamlet O d) (h : t.SafeOn σ p) (z : O.ι → ℂ),
      z ∈ O.L.tube ∧ t.Eligible p (O.venue.P.price z) ∧
      ∀ x : p.Point, tag (Beamlet.tile h x) =
        tag i + (1 + (x.val () : ℚ)) • v := by
  obtain ⟨p, ready⟩ : ∃ p : Plate d 1, p.Ready (Plate.height d) := by
    obtain ⟨_, _, _, pad⟩ := Plate.here d 1 one_pos
    obtain ⟨_,h⟩ := pad 1
    exact ⟨_,h⟩
  obtain ⟨w,b,supp,vec⟩ := r.head.surj (p.step⁻¹ • v)
  have hw : O.head.pos w b := by
    unfold Heading.pos
    rw [vec, map_smul, ← Rat.cast_smul_eq_qsmul ℝ]
    exact O.L.smul (Rat.cast_pos.mpr (inv_pos.mpr p.pos)) hv
  have live := r.head.live_of_pos supp hw
  have ok (q : ℚ) (hq : 0 ≤ q) : σ.Allows (i.w + q • w) (i.fee + q • b) := by
    rcases hq.eq_or_lt with rfl|hq
    · simpa using i.ok
    · exact ⟨r.head.live_add i.ok.live (r.scale live q hq), op.add i.ok (r.scale live q hq)⟩
  obtain ⟨t⟩ := r.tracks (a := i.fee + p.step • b)
    (r.head.bright (ok _ p.pos.le).live).1.supports live
  have h : t.SafeOn σ p := by
    intro x
    rw [t.width, t.yaw, add_assoc, add_assoc i.fee, ← add_smul, ← add_smul]
    exact ok _ (by have := p.grade_lower x; push_cast at this; linarith)
  have pos := Plate.height_pos d
  have hz := tube t pos hw
  refine ⟨p, t.toBeamlet, h, _, hz, ⟨_, pos, ready, hz, (Price.Close.refl _).mono (by norm_num)⟩,
    fun x => ?_⟩
  change O.head.label (t.w _) (t.fee _) = _
  rw [t.width, t.yaw, add_assoc, add_assoc i.fee, ← add_smul, ← add_smul, r.head.label_add,
    scale r, vec, smul_smul, p.grade_eq, show (p.step + p.step * (x.val () : ℚ)) *
      p.step⁻¹ = 1 + (x.val () : ℚ) from ?_]
  · rfl
  · field_simp [p.pos.ne']

private theorem upper : ∀ x ∈ Set.range (tag (σ := σ)), ∀ v, O.L.Pos (qr v) →
    x + v ∈ Set.range (tag (σ := σ)) := by
  rintro _ ⟨i,rfl⟩ v hv
  obtain ⟨p,_,_,_,_,_,e⟩ := lay r op i hv
  have := e p.zero
  simp only [Plate.zero, Probe.pt, Int.cast_zero, add_zero, one_smul] at this
  exact ⟨_, this⟩

variable [Db.Law] {e : Spool f U} {g : Focus O} (see : Perspective g)
  (k : Mount e g) (l : Illum.Lens g)

include see

public theorem direct (h : ∀ z ∈ O.L.tube, (O.venue.P.price z).DirectComplete) :
    ∃ b : Booth (k.hall l op).batch, b.Good ∧ b.price.DirectComplete := by
  obtain ⟨i⟩ := see.eye op
  obtain ⟨_,hv⟩ := O.L.exists_qpos
  obtain ⟨_,t,s,_,hz,eligible,_⟩ := lay r op i hv
  exact ⟨_, (k.setup l op).good (see.fits t l s eligible), h _ hz⟩

private theorem polynomial (ζ : (k.hall l op).ix → ℝ) (hz : Marches ζ)
    (eq : ∀ i j : σ.Eye, tag i = tag j → ζ i = ζ j) :
    ∃ p : MvPolynomial O.ι ℝ, p.totalDegree ≤ d ∧ ∀ i, ζ i = eval (qr (tag i)) p := by
  have := r.head.finite
  have := see.eye op
  let j := Function.invFun (tag (σ := σ))
  let η := ζ ∘ j
  have e (i : σ.Eye) : ζ i = η (tag i) :=
    eq i _ (Function.invFun_eq ⟨i,rfl⟩).symm
  refine (poly O.L (Set.range_nonempty _) (upper r op) d η ?_).imp fun p ⟨hd,hp⟩ =>
    ⟨hd, fun i => (e i).trans (hp _ ⟨i,rfl⟩)⟩
  rintro _ ⟨i,rfl⟩ v hv
  obtain ⟨p,t,s,_,_,eligible,line⟩ := lay r op i hv
  let x : p.Point := ⟨Probe.pt (-1), by simp [Plate.panel]⟩
  let a : p.panel.Test := ⟨x, (), by
    change -1 + (d : ℤ) + 1 ≤ p.top
    linarith [p.fits]⟩
  refine Eq.trans ?_ (hz _ ((k.setup l op).good (see.fits t l s eligible)) a)
  refine Finset.sum_congr rfl fun n _ => congrArg (_ * ·) ?_
  change (∑ᶠ _ : {b : a.Cube // a.wt b = n}, η _) =
    ∑ᶠ b : {b : a.Cube // a.wt b = n}, ζ (Beamlet.tile s (a.point b))
  apply finsum_congr
  rintro ⟨b,hb⟩
  rw [e, line, a.point_val, hb]
  simp [a, x]

@[expose] public def Test (d : ℕ) (op : σ.Open)
    (k : Mount e g) (l : Illum.Lens g) (s : Set (Pair.Batch (k.hall l op))) : Prop :=
  ∀ p : MvPolynomial O.ι ℝ, p.totalDegree ≤ d →
    (∀ b ∈ s, (∑ᶠ j, eval (qr (O.label (b.term j).p)) p) = 0) → p = 0

public theorem small :
    ∃ s : Finset (k.hall l op).ix, Test d op k l (Pair.Batch.unit '' s) := by
  classical
  have := r.head.finite
  have := see.eye op
  obtain ⟨s,hs,h⟩ := samples O.L (Set.range_nonempty _) (upper r op) d
  let j := Function.invFun (tag (σ := σ))
  refine ⟨s.image j, fun p hd hz => h p hd (fun x hx => ?_)⟩
  have hj : tag (j x) = x := Function.invFun_eq (hs hx)
  have := hz _ ⟨_, Finset.mem_image_of_mem j hx, rfl⟩
  change (∑ᶠ _ : Unit, eval (qr (tag (j x))) p) = 0 at this
  rwa [finsum_unique, hj] at this

public theorem follow [ChainLaw.{0}]
    {G : Face} {P : Objective (f.years I) U G m} {g' : Focus P} {σ' : P.Scope}
    (op' : σ'.Open) (k' : Mount e g') (l' : Illum.Lens g')
    {M : Type} [GeneralizedBooleanAlgebra M] {bank : Pair.Bank (f.A U)}
    {D : Deal (k'.hall l' op') (k.hall l op) M}
    (hD : D.Plays bank)
    (dy : ∃ b : Booth (k'.hall l' op').batch, b.Good ∧ b.price.DirectComplete)
    {s} (test : Test d op k l s) :
    Continues D.batch s := by
  intro ψ hc Ω L covers b v hv
  obtain ⟨ζ,hz,dsc⟩ := ChainLaw.discrepancy (d := D) Ω L hD dy hc
  have eq (i j : σ.Eye) (h : tag i = tag j) : ζ i = ζ j :=
    peers e.shared.bank e.shared.bank e.shared.gen hD.good dsc
      (see.peer h (i.rank.trans j.rank.symm)).some
  obtain ⟨p,hd,hp⟩ := polynomial r op see k l ζ hz eq
  have zero : p = 0 := by
    refine test p hd (fun a ha => ?_)
    obtain ⟨w,hw⟩ := hD.batch.lifts a Ω
    refine (finsum_congr (fun j => (hp _).symm)).trans ?_
    exact (dsc _ hw).symm.trans (sub_eq_zero.mpr (covers a ha w hw).symm)
  refine (sub_eq_zero.mp ((dsc b hv).trans ?_)).symm
  have : ζ = fun _ => 0 := funext fun i => (hp i).trans (by rw [zero, map_zero])
  simp [this, total]

end OAI.NumberTheory.Langlands.LatticeModifications.Currency.Alpha
